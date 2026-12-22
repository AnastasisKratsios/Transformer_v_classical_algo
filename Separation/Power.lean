import Separation.Graph
import Separation.Variation
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace Separation.Power

open Real Polynomial Graph

private theorem value_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (t : Set.Icc (0:ℝ) 1) :
    0 < 1 - a * t.val := by
  have ht := mul_le_mul_of_nonneg_left t.property.2 ha
  linarith

private theorem log_gap {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ 1) :
    x - y ≤ log x - log y := by
  have hx' := hy.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx')
  rw [log_div hy.ne' hx'.ne'] at h
  have h' : x - y ≤ 1 - y / x := by
    rw [le_sub_comm, div_le_iff₀ hx']
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)]
  linarith

private theorem log_change (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (t u : Set.Icc (0 : ℝ) 1) (htu : t.val ≤ u.val) :
    n * a * |t.val - u.val| ≤
      |log ((1 - a * t.val) ^ n) - log ((1 - a * u.val) ^ n)| := by
  have h := log_gap (value_pos ha ha' u)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htu ha) 1)
    (sub_le_self 1 (mul_nonneg ha t.property.1))
  rw [log_pow, log_pow, abs_of_nonpos (sub_nonpos.mpr htu)]
  apply le_trans _ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem binomial_secant (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (t u : Set.Icc (0 : ℝ) 1) :
    n * a * |t.val - u.val| ≤
      |log ((1 - a * t.val) ^ n) - log ((1 - a * u.val) ^ n)| := by
  rcases le_total t.val u.val with h | h
  · exact log_change n ha ha' t u h
  · rw [abs_sub_comm t.val u.val, abs_sub_comm (log _) (log _)]
    exact log_change n ha ha' u t h

end Separation.Power
