import Separation.Head
import Separation.Stack

/-! ## The Discussion's two-unit Swish multilayer perceptron -/

noncomputable section

namespace Separation.Swish

open Real

/-- A scalar network with two affine preactivations and a linear readout. -/
def twoUnit (n : ℕ) (p : ℝ) : ℝ :=
  let b := 6 * log (100 * (n : ℝ))
  let a := exp b / log 2
  a * Stack.swish (-(n : ℝ) * p - b) +
    (-(2 * a)) * Stack.swish (-(n : ℝ) * p - (b + log 2))

theorem twoUnit_eq (n : ℕ) (p : ℝ) :
    twoUnit n p = Stack.expApprox (100 * n) (-(n * p)) := by
  dsimp only [twoUnit, Stack.expApprox]
  rw [neg_mul, ← sub_sub]
  ring

theorem scaled_error {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) :
    |exp (n * p) * twoUnit n p - 1| ≤ 1 / (100 * (n : ℝ)) ^ 4 := by
  have h : 200 ≤ 100 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he := Stack.expApprox_relative h
    (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp] : -(n * p) ≤ 3)
  rw [exp_neg, div_inv_eq_mul, mul_comm, Stack.stepSize, div_pow, one_pow, ← pow_mul] at he
  rw [twoUnit_eq]
  exact he

private lemma scaled_error' {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) :
    |exp (n * p) * twoUnit n p - 1| ≤ 1 / (100 * (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (scaled_error hn hp).trans
  refine div_le_div_of_nonneg_left zero_le_one (by linarith) ?_
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 100 * (n : ℝ)) (by norm_num : 1 ≤ (4 : ℕ))

theorem relative_error {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / (4 * √(n : ℝ))) :
    |twoUnit n p / (1 - p) ^ n - 1| ≤ 1 / 20 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 / (100 * (n : ℝ)) ≤ 1 / 200 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  obtain ⟨hl, hu⟩ := abs_le.mp ((scaled_error' hn hp).trans hb)
  obtain ⟨hl', hu'⟩ := Head.poisson_rare n hn p hp hp'
  have hf : 0 < exp (n * p) * (1 - p) ^ n := by linarith only [hl']
  rw [← mul_div_mul_left (twoUnit n p) ((1 - p) ^ n) (exp_pos (n * p)).ne',
    abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hf, div_le_iff₀ hf]
  exact ⟨by linarith only [hl, hu'], by linarith only [hu, hl']⟩

theorem absolute_error {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |twoUnit n p - (1 - p) ^ n| ≤ 1 / n := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := one_le_exp (mul_nonneg hn₀.le hp)
  have h : |twoUnit n p - exp (-(n * p))| ≤ 1 / (100 * (n : ℝ)) := by
    refine (le_mul_of_one_le_left (abs_nonneg _) he).trans ?_
    rw [← abs_of_pos (exp_pos (n * p)), ← abs_mul, mul_sub, ← exp_add,
      add_neg_cancel, exp_zero]
    exact scaled_error' hn hp
  calc
    _ ≤ _ := abs_sub_le (twoUnit n p) (exp (-(n * p))) ((1 - p) ^ n)
    _ ≤ 1 / (100 * n) + (16 / 25) / n := add_le_add h (Head.poisson_absolute n hn p hp hp')
    _ ≤ _ := by field_simp; norm_num

/-- One choice of both units attains both tolerances. -/
theorem two_unit_power {n : ℕ} (hn : 2 ≤ n) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / (4 * √(n : ℝ)) →
      |twoUnit n p / (1 - p) ^ n - 1| ≤ 1 / 20) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → |twoUnit n p - (1 - p) ^ n| ≤ 1 / n :=
  ⟨fun _ hp hp' => relative_error hn hp hp', fun _ hp hp' => absolute_error hn hp hp'⟩

end Separation.Swish
