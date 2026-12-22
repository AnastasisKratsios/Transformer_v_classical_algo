import Separation.Stack

/-!
# Scalar work of the row-wise Swish construction

The graph evaluated here skips zero coefficient positions, identically zero
attention branches and empty output rows. It shares the centered entries and
the reciprocal of the normalization denominator within each row. A nonzero
coefficient, including a sign, is applied by one multiplication. We never
prune a nonzero weight on the basis of a particular input. The matrices,
vectors and depth are those defined in `Separation.Stack`.
-/

noncomputable section
namespace Separation.Stack

open Real

/-- Number of nonzero weights and number of nonzero biases in an affine row. -/
structure RowSupport where
  weights : ℕ
  bias : ℕ
  deriving DecidableEq, Repr

def rowSupport {d : ℕ} (v : Fin d → ℝ) (b : ℝ) : RowSupport :=
  ⟨(nonzeroEntries (List.ofFn v)).length, (nonzeroEntries [b]).length⟩

/-- Nonzero products and a binary reduction of all active terms. -/
def RowSupport.cost (s : RowSupport) : ℕ := s.weights + (s.weights + s.bias - 1)

/-- A residual update has a single addition precisely where there is a write. -/
def RowSupport.active (s : RowSupport) : ℕ := if s.weights + s.bias = 0 then 0 else 1

def Block.inRows {w : ℕ} (M : Block w) :=
  List.ofFn (fun i => rowSupport (M.A i) (M.b i))

def Block.outRows {w : ℕ} (M : Block w) :=
  List.ofFn (fun i => rowSupport (M.B i) (M.c i))

def inputRows (η C : ℝ) :=
  List.ofFn (fun i => rowSupport (fun _ : Fin 1 => embedding η C i) 0)

def outputRow (η C : ℝ) := rowSupport (readout η C) 0

private lemma common_signs {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    0 < C ∧ 0 < amplitude η C ∧ 0 < gain η C ∧
    0 < stepSize C ∧ stepSize C ≤ 1 ∧ 1 ≤ log C ∧ 0 < log 2 := by
  have hC0 : 0 < C := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlog : 1 ≤ log C := (le_log_iff_exp_le hC0).mpr (by linarith [exp_one_lt_d9])
  have ht : 0 < stepSize C := by unfold stepSize; positivity
  have htu : stepSize C ≤ 1 := by
    unfold stepSize
    rw [div_le_iff₀ (by positivity : 0 < C ^ 2)]
    nlinarith
  refine ⟨hC0, ?_, ?_, ht, htu, hlog, h2⟩
  · unfold amplitude; positivity
  · unfold gain; positivity

theorem step_support {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    (stepBlock η C).inRows = [⟨2,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩] ∧
    (stepBlock η C).outRows = [⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩] := by
  obtain ⟨hp,hd,hg,_,ht,hl,h2⟩ := common_signs hη hC
  have h₁ : stepSize C - 6 * log C ≠ 0 := by linarith
  have h₂ : stepSize C - 6 * log C - log 2 ≠ 0 := by linarith
  have h₃ : -(6 * log C) - log 2 ≠ 0 := by linarith
  have h₄ : log C ≠ 0 := by linarith
  simp [Block.inRows, Block.outRows, rowSupport, nonzeroEntries, stepBlock,
    List.ofFn_succ, row4, row6, h₁, h₂, h₃, h₄, hd.ne', hg.ne', hp.ne']

theorem last_support {η C n : ℝ} (hη : 0 < η) (hC : 200 ≤ C) (hn : 0 < n) :
    (lastBlock η C n).inRows = [⟨1,1⟩,⟨1,1⟩] ∧
    (lastBlock η C n).outRows = [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨2,0⟩,⟨0,0⟩] := by
  obtain ⟨hp,hd,_,ht,_,hl,h2⟩ := common_signs hη hC
  have h₁ : -(6 * log C) - log 2 ≠ 0 := by linarith
  have h₂ : log C ≠ 0 := by linarith
  simp [Block.inRows, Block.outRows, rowSupport, nonzeroEntries, lastBlock,
    List.ofFn_succ, row2, row6, h₁, h₂, hd.ne', ht.ne', hp.ne', hn.ne']

theorem endpoints_support {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    inputRows η C = [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩] ∧
    outputRow η C = ⟨1,0⟩ := by
  have hg := (common_signs hη hC).2.2.1
  simp [inputRows, outputRow, embedding, readout, rowSupport, nonzeroEntries,
    List.ofFn_succ, row6, hg.ne']

/-- Unit-cost operations from the scalar graph. -/
inductive ScalarOp where
  | add | sub | mul | reciprocal | root | exponential

/-- Form the reciprocal of six once. Reuse the six centered coordinates and
the reciprocal of the square root. Each six-term sum has five additions. -/
def normSchedule : List ScalarOp :=
  [.reciprocal] ++ List.replicate 5 .add ++ [.mul] ++
  List.replicate 6 .sub ++ List.replicate 6 .mul ++
  List.replicate 5 .add ++ [.mul, .add, .root, .reciprocal] ++ List.replicate 6 .mul

def swishSchedule : List ScalarOp := [.sub, .exponential, .add, .reciprocal, .mul]

theorem fixed_costs : normSchedule.length = 34 ∧ swishSchedule.length = 5 := by decide

def affineWork (rows : List RowSupport) : ℕ := (rows.map RowSupport.cost).sum
def activeRows (rows : List RowSupport) : ℕ := (rows.map RowSupport.active).sum

/-- The attention branch vanishes. Each active hidden row is evaluated once,
even when several output coordinates use its value. -/
def Block.rowWork {w : ℕ} (M : Block w) : ℕ :=
  normSchedule.length + affineWork M.inRows + activeRows M.inRows * swishSchedule.length +
    affineWork M.outRows + activeRows M.outRows

theorem step_work {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    (stepBlock η C).rowWork = 84 := by
  obtain ⟨ha, hb⟩ := step_support hη hC
  unfold Block.rowWork
  rw [ha, hb]
  decide

theorem last_work {η C n : ℝ} (hη : 0 < η) (hC : 200 ≤ C) (hn : 0 < n) :
    (lastBlock η C n).rowWork = 52 := by
  obtain ⟨ha, hb⟩ := last_support hη hC hn
  unfold Block.rowWork
  rw [ha, hb]
  decide

theorem endpoints_work {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    affineWork (inputRows η C) = 2 ∧ (outputRow η C).cost = 1 := by
  obtain ⟨ha, hb⟩ := endpoints_support hη hC
  rw [ha, hb]
  decide

/-- Count each use across rows and blocks, even for shared coefficients. -/
def work (η : ℝ) (n H : ℕ) : ℕ :=
  let C := 100 * (n : ℝ)
  H * (affineWork (inputRows η C) + depth n * (stepBlock η C).rowWork +
    (lastBlock η C n).rowWork + (outputRow η C).cost)

theorem work_exact {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) (H : ℕ) :
    work η n H = H * (84 * depth n + 55) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hC : 200 ≤ 100 * (n : ℝ) := by linarith
  obtain ⟨hi, ho⟩ := endpoints_work hη hC
  dsimp only [work]
  rw [step_work hη hC, last_work hη hC hn₀, hi, ho]
  ring

theorem work_bounds {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) (H : ℕ) :
    H * (depth n + 1) ≤ work η n H ∧ work η n H ≤ 200 * H * (depth n + 1) := by
  rw [work_exact hη hn, Nat.mul_comm 200 H, Nat.mul_assoc H 200]
  exact ⟨Nat.mul_le_mul_left H (by omega), Nat.mul_le_mul_left H (by omega)⟩

/-- The same coefficients on all H rows. The work grows with H but the
length of the list of parameters is unchanged. -/
theorem network_certificate {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) (H : ℕ) :
    (∀ p : Fin H → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) →
      ∀ i, |network η n (p i) / (1 - p i) ^ n - 1| ≤ 1 / 20) ∧
    (parameters η n).length = 20 * depth n + 9 ∧
    (∀ x ∈ parameters η n, |x| ≤ (8 + 4 * √η + 1 / √η) * (100 * n) ^ 6) ∧
    H * (depth n + 1) ≤ work η n H ∧ work η n H ≤ 200 * H * (depth n + 1) := by
  obtain ⟨herr, hsize, hcoef⟩ := one_token_stack hη hn
  exact ⟨fun p hp i => herr _ (hp i).1 (hp i).2, hsize, hcoef, work_bounds hη hn H⟩

end Separation.Stack
