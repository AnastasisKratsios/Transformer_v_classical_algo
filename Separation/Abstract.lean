import Separation.Comparison
import Separation.Trace

/-!
Finite bounds in the parameter count. The expression exp(P log(2) / 20)
is the real power 2^(P/20), without natural-number division.
-/
noncomputable section
namespace Separation.Comparison
open Real Overview
variable {η : ℝ} {B κ H L : ℕ} {M : ℕ → ℕ → Set ℕ}

/-- Actual length of the common parameter array in the calibrated network. -/
def parameterCount (η : ℝ) (L : ℕ) := (Stack.parameters η (index L)).length

/-- The scalar operations are counted by tracing all H rows. -/
theorem schedule_bounds (hη : 0 < η) (hL : 9 ≤ L) (x : Fin H → ℝ) :
    let P := parameterCount η L
    let W := (Stack.networkSchedule η (index L) x).length
    P = 20 * L - 11 ∧ W = H * (84 * L - 29) ∧ H * (4 * P) ≤ W ∧ W ≤ H * (5 * P) := by
  dsimp only [parameterCount]
  rw [size_exact hη hL, Stack.networkSchedule_length, Stack.work_exact hη (index_ge_two L),
    depth_exact hL, show 84 * (L-1) + 55 = 84 * L - 29 by omega]
  exact ⟨rfl,rfl,Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩

/-- Passing from L to the count P costs a factor strictly smaller than two. -/
theorem parameter_scale (hη : 0 < η) (hL : 9 ≤ L) :
    let b := exp ((parameterCount η L : ℝ) * log 2 / 20)
    b ≤ (2:ℝ)^L ∧ (2:ℝ)^L ≤ 2 * b := by
  have he : (parameterCount η L : ℝ) = 20 * (L:ℝ) - 11 := by
    unfold parameterCount
    rw [size_exact hη hL, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ht : (0:ℝ) < log 2 := log_pos (by norm_num)
  dsimp only
  rw [he]
  constructor
  · rw [← exp_log (show (0:ℝ) < 2^L by positivity), log_pow, exp_le_exp]
    linarith
  · calc
      (2:ℝ)^L = exp ((L:ℝ) * log 2) := by rw [← log_pow, exp_log (by positivity)]
      _ ≤ exp (log 2 + (20 * (L:ℝ) - 11) * log 2 / 20) := by rw [exp_le_exp]; linarith
      _ = _ := by rw [exp_add, exp_log (by norm_num)]

/-- The minimum exists, and is bounded uniformly in the token count. -/
theorem abstract_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) (hH : 0 < H) :
    let P := parameterCount η L
    let b := exp ((P:ℝ) * log 2 / 20)
    let r := sInf (M H (index L))
    r ∈ M H (index L) ∧ coefficient B κ * b ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2 * H * b := by
  obtain ⟨hr,hlo,_,hhi⟩ := token_bounds hb hk hη h hL hH
  obtain ⟨hl,hu⟩ := parameter_scale hη hL
  refine ⟨hr,(mul_le_mul_of_nonneg_left hl (coefficient_pos hb κ).le).trans hlo,?_⟩
  calc
    _ ≤ (H:ℝ) * 2^L := by exact_mod_cast hhi
    _ ≤ H * (2 * exp ((parameterCount η L : ℝ) * log 2 / 20)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-- One token gives matching upper and lower constants, with linear work. -/
theorem one_token_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) :
    let P := parameterCount η L
    let b := exp ((P:ℝ) * log 2 / 20)
    let G : ℝ := (sInf (M 1 (index L)) : ℕ)
    let W := Stack.work η (index L) 1
    4 * P ≤ W ∧ W ≤ 5 * P ∧ coefficient B κ * b ≤ G ∧ G ≤ 2 * b := by
  have hw := schedule_bounds hη hL (fun _ : Fin 1 => (0:ℝ))
  obtain ⟨_,lo,hi⟩ := abstract_bounds hb hk hη h hL (by decide : 0 < 1)
  simp only [Stack.networkSchedule_length, one_mul] at hw
  exact ⟨hw.2.2.1, hw.2.2.2, lo, by simpa only [Nat.cast_one,mul_one] using hi⟩

end Separation.Comparison
