import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Separation.Mixed
import Separation.Stack

/-! Transfer to real gate counts and to the outputs of the actual networks. -/
noncomputable section
namespace Separation.Mixed
open Real
/-- Two relative errors of 1/20 compose to an error of at most 41/400. -/
theorem transfer {g y f : ℝ} (hy : |y/f-1| ≤ 1/20) (hg : |g/y-1| ≤ 1/20) :
    |g/f-1| ≤ 41/400 := by
  have hn : y ≠ 0 := by intro h; rw [h,zero_div] at hy; norm_num at hy
  have he : g/f = g/y * (y/f) := by rw [← mul_div_assoc,div_mul_cancel₀ _ hn]
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  obtain ⟨h3,h4⟩ := abs_le.mp hg
  have hl := mul_le_mul (show (19:ℝ)/20 ≤ g/y by linarith)
    (show (19:ℝ)/20 ≤ y/f by linarith) (by norm_num) (by linarith)
  have hu := mul_le_mul (show g/y ≤ (21:ℝ)/20 by linarith)
    (show y/f ≤ (21:ℝ)/20 by linarith) (by linarith) (by norm_num)
  rw [he,abs_le]
  constructor <;> linarith

theorem scaled_power {y f : ℝ} (hy : |y/f-1| ≤ 1/20) :
    |((399/400)*f)/y-1| ≤ 1/20 := by
  have he : (399/400)*f/y = (399/400)/(y/f) := by
    rw [div_div_eq_mul_div]
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hp : 0 < y/f := by linarith
  rw [he,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

end Separation.Mixed
