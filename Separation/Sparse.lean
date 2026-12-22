import Separation.Work

/-!
# Correctness of the sparse forward pass

Drop zero weights before forming products, reduce the resulting list of
terms without an initial addition to zero, and bypass the nonlinear or
residual operation on an empty row. The choice of terms depends only on
the coefficients. Thus it is independent of the token values.
-/

noncomputable section
namespace Separation.Stack

open Real

def selected {d : ℕ} (a : Fin d → ℝ) : List (Fin d) :=
  (List.finRange d).filter (fun j => decide (a j ≠ 0))

def terms {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) : List ℝ :=
  ((selected a).map (fun j => a j * x j)) ++ nonzeroEntries [b]

/-- A list with k entries needs k−1 binary additions when k is positive. -/
def reduceTerms : List ℝ → ℝ
  | [] => 0
  | y :: ys => ys.foldl (· + ·) y

theorem reduceTerms_eq (ys : List ℝ) : reduceTerms ys = ys.sum := by
  cases ys with
  | nil => rfl
  | cons y ys => rw [List.sum_eq_foldl, List.foldl_cons, zero_add]; rfl

private theorem select_sum {d : ℕ} (a x : Fin d → ℝ) (l : List (Fin d)) :
    ((l.filter (fun j => decide (a j ≠ 0))).map (fun j => a j * x j)).sum =
    (l.map (fun j => a j * x j)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : a j = 0 <;> simp [hj] <;> simpa using ih

theorem terms_sum {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) :
    reduceTerms (terms a x b) = (∑ j, a j * x j) + b := by
  unfold terms selected
  rw [reduceTerms_eq, List.sum_append, select_sum, ← List.ofFn_eq_map, List.sum_ofFn]
  by_cases hb : b = 0 <;> simp [nonzeroEntries, hb]

theorem selected_length {d : ℕ} (a : Fin d → ℝ) (b : ℝ) :
    (selected a).length = (rowSupport a b).weights := by
  simp [rowSupport, nonzeroEntries, List.ofFn_eq_map, List.filter_map, selected, Function.comp_def]

theorem terms_length {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) :
    (terms a x b).length = (rowSupport a b).weights + (rowSupport a b).bias := by
  rw [terms, List.length_append, List.length_map, selected_length a b]
  rfl

def affineSchedule {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) : List ScalarOp :=
  List.replicate (selected a).length .mul ++ List.replicate (terms a x b).tail.length .add

theorem affineSchedule_length {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) :
    (affineSchedule a x b).length = (rowSupport a b).cost := by
  simp only [affineSchedule, List.length_append, List.length_replicate, selected_length a b,
    List.length_tail, terms_length, RowSupport.cost]

/-- The hidden activation or output addition runs precisely on a nonempty list. -/
theorem active_iff {d : ℕ} (a x : Fin d → ℝ) (b : ℝ) :
    (rowSupport a b).active = 1 ↔ terms a x b ≠ [] := by
  rw [RowSupport.active, ← terms_length a x b]
  by_cases h : terms a x b = [] <;> simp [h]

def sparseNorm (η : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let r := (6 : ℝ)⁻¹
  let μ := reduceTerms (List.ofFn x) * r
  let y := fun i => x i - μ
  let v := reduceTerms (List.ofFn (fun i => y i * y i)) * r
  let t := (√(v + η))⁻¹
  fun i => y i * t

theorem sparseNorm_eq (η : ℝ) (x : Fin 6 → ℝ) : sparseNorm η x = layerNorm η x := by
  simp only [sparseNorm, layerNorm, reduceTerms_eq, List.sum_ofFn, pow_two, div_eq_mul_inv,
    add_comm _ η]

def hiddenValue (ts : List ℝ) : ℝ :=
  if ts = [] then 0 else
    let z := reduceTerms ts
    z * (1 + exp (0 - z))⁻¹

def residualValue (y : ℝ) (ts : List ℝ) : ℝ :=
  if ts = [] then y else y + reduceTerms ts

theorem hiddenValue_eq (ts : List ℝ) : hiddenValue ts = swish (reduceTerms ts) := by
  by_cases h : ts = [] <;> simp [hiddenValue, h, swish, reduceTerms, div_eq_mul_inv]

theorem residualValue_eq (y : ℝ) (ts : List ℝ) : residualValue y ts = y + reduceTerms ts := by
  by_cases h : ts = [] <;> simp [residualValue, h, reduceTerms]

def Block.sparseHidden {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) : Fin w → ℝ :=
  let z := sparseNorm η x
  fun i => hiddenValue (terms (M.A i) z (M.b i))

def Block.sparseEval {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let h := M.sparseHidden η x
  fun i => residualValue (x i) (terms (M.B i) h (M.c i))

theorem Block.sparseHidden_eq {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) :
    M.sparseHidden η x = M.hidden η x := by
  funext i
  simp only [Block.sparseHidden, Block.hidden, sparseNorm_eq, hiddenValue_eq, terms_sum]

theorem Block.sparseEval_eq {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) :
    M.sparseEval η x = M.eval η x := by
  funext i
  simp only [Block.sparseEval, Block.eval, Block.sparseHidden_eq, residualValue_eq, terms_sum,
    add_assoc]

def sparseStream (η C p : ℝ) : ℕ → Fin 6 → ℝ
  | 0 => fun i => reduceTerms (terms (fun _ : Fin 1 => embedding η C i) (fun _ => p) 0)
  | k + 1 => (stepBlock η C).sparseEval η (sparseStream η C p k)

theorem sparseStream_eq (η C p : ℝ) (k : ℕ) : sparseStream η C p k = stream η C p k := by
  induction k with
  | zero =>
    funext i
    simp [sparseStream, stream, terms_sum]
  | succ k ih => rw [sparseStream, stream, Block.sparseEval_eq, ih]

def sparseNetwork (η : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  let C := 100 * (n : ℝ)
  let y := (lastBlock η C n).sparseEval η (sparseStream η C p (depth n))
  reduceTerms (terms (readout η C) y 0)

theorem sparseNetwork_eq (η : ℝ) (n : ℕ) (p : ℝ) : sparseNetwork η n p = network η n p := by
  simp only [sparseNetwork, network, terms_sum, add_zero, sparseStream_eq, Block.sparseEval_eq]

end Separation.Stack
