import Separation.Sparse

/-!
# Scalar operation lists for the sparse evaluator

Enumerate the operations in the embedding, all blocks and the readout,
separately for every token. This identifies the work formula with the
length of the resulting list for every choice of token values.
-/

noncomputable section
namespace Separation.Stack

def rowSchedule {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) (post : List ScalarOp) :=
  affineSchedule a x b ++ (if terms a x b = [] then [] else post)

theorem rowSchedule_length {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) (post : List ScalarOp) :
    (rowSchedule a x b post).length =
      (rowSupport a b).cost + (rowSupport a b).active * post.length := by
  rw [rowSchedule, List.length_append, affineSchedule_length, RowSupport.active,
    ← terms_length a x b]
  by_cases h : terms a x b = [] <;> simp [h]

def rowsSchedule {d w : ℕ} (A : Fin w → Fin d → ℝ) (x : Fin d → ℝ)
    (b : Fin w → ℝ) (post : List ScalarOp) :=
  (List.ofFn (fun i => rowSchedule (A i) x (b i) post)).flatten

theorem rowsSchedule_length {d w : ℕ} (A : Fin w → Fin d → ℝ) (x : Fin d → ℝ)
    (b : Fin w → ℝ) (post : List ScalarOp) :
    (rowsSchedule A x b post).length =
      let rows := List.ofFn (fun i => rowSupport (A i) (b i))
      affineWork rows + activeRows rows * post.length := by
  simp only [rowsSchedule, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    rowSchedule_length, affineWork, activeRows, Finset.sum_add_distrib, Finset.sum_mul]

def Block.schedule {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) :=
  normSchedule ++ rowsSchedule M.A (sparseNorm η x) M.b swishSchedule ++
    rowsSchedule M.B (M.sparseHidden η x) M.c [.add]

theorem Block.schedule_length {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) :
    (M.schedule η x).length = M.rowWork := by
  simp only [Block.schedule, List.length_append, rowsSchedule_length, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.mul_one, Block.rowWork, Block.inRows, Block.outRows, Nat.add_assoc]

def streamSchedule (η C p : ℝ) : ℕ → List ScalarOp
  | 0 => rowsSchedule (fun i (_ : Fin 1) => embedding η C i) (fun _ => p) 0 []
  | k + 1 => streamSchedule η C p k ++ (stepBlock η C).schedule η (sparseStream η C p k)

theorem streamSchedule_length (η C p : ℝ) (k : ℕ) :
    (streamSchedule η C p k).length =
      affineWork (inputRows η C) + k * (stepBlock η C).rowWork := by
  induction k with
  | zero => simp [streamSchedule, rowsSchedule_length, inputRows]
  | succ k ih =>
    rw [streamSchedule, List.length_append, ih, Block.schedule_length, Nat.succ_mul, Nat.add_assoc]

def tokenSchedule (η : ℝ) (n : ℕ) (p : ℝ) :=
  let C := 100 * (n : ℝ)
  let x := sparseStream η C p (depth n)
  let y := (lastBlock η C n).sparseEval η x
  streamSchedule η C p (depth n) ++ (lastBlock η C n).schedule η x ++
    affineSchedule (readout η C) y 0

theorem tokenSchedule_length (η : ℝ) (n : ℕ) (p : ℝ) :
    (tokenSchedule η n p).length = work η n 1 := by
  simp only [tokenSchedule, List.length_append, streamSchedule_length, Block.schedule_length,
    affineSchedule_length, work, outputRow, Nat.one_mul]

def networkSchedule {H : ℕ} (η : ℝ) (n : ℕ) (p : Fin H → ℝ) :=
  (List.ofFn (fun i => tokenSchedule η n (p i))).flatten

theorem networkSchedule_length {H : ℕ} (η : ℝ) (n : ℕ) (p : Fin H → ℝ) :
    (networkSchedule η n p).length = work η n H := by
  simp [networkSchedule, List.length_flatten, List.map_ofFn, Function.comp_def,
    tokenSchedule_length, work]

theorem measured_work {η : ℝ} {n H : ℕ} (hη : 0 < η) (hn : 2 ≤ n) (p : Fin H → ℝ) :
    (∀ i, sparseNetwork η n (p i) = network η n (p i)) ∧
    (networkSchedule η n p).length = H * (84 * depth n + 55) ∧
    H * (depth n + 1) ≤ (networkSchedule η n p).length ∧
    (networkSchedule η n p).length ≤ 200 * H * (depth n + 1) := by
  rw [networkSchedule_length]
  exact ⟨fun _ => sparseNetwork_eq _ _ _, work_exact hη hn H, work_bounds hη hn H⟩

end Separation.Stack
