import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential rate after division by the work

Here `g L` is the cost of a classical approximation and `w L` is the
denominator in the separation theorem, both viewed as real numbers.
The hypotheses are quantitative inequalities for these two sequences.
No claims about circuits or Transformers are assumed by Lean outside
the explicit hypotheses.
-/

namespace Separation.Growth

open Filter Real Topology

private lemma log_L_div_L :
    Tendsto (fun L : ℕ => log (L : ℝ) / L) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

/-- Any fixed positive multiple of `2^L / L^d` has base-two log rate one. -/
theorem log_power_rate {b : ℝ} (hb : 0 < b) (d : ℕ) :
    Tendsto (fun L : ℕ => log (b * 2 ^ L / (L : ℝ) ^ d) / log 2 / L)
      atTop (𝓝 1) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h : Tendsto (fun L : ℕ =>
      1 + (log b / log 2) / L - ((d : ℝ) / log 2) * (log (L : ℝ) / L))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (log b / log 2))).sub
      (log_L_div_L.const_mul ((d : ℝ) / log 2))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hL' : 0 < (L : ℝ) := by positivity
  rw [log_div (by positivity) (by positivity), log_mul hb.ne' (by positivity),
    log_pow, log_pow]
  field_simp
  ring

variable {g w : ℕ → ℝ} {c C a A : ℝ}

/-- Bounds on the quotient for every positive depth at which the input
inequalities hold. -/
theorem ratio_bounds {L : ℕ} (hL : 0 < L)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A)
    (hg : c * 2 ^ L ≤ g L ∧ g L ≤ C * L * 2 ^ L)
    (hw : a * (L : ℝ) ^ 2 ≤ w L ∧ w L ≤ A * (L : ℝ) ^ 2) :
    (c / A) * 2 ^ L / (L : ℝ) ^ 2 ≤ g L / w L ∧
    g L / w L ≤ (C / a) * 2 ^ L / (L : ℝ) ^ 1 := by
  have hg' : 0 < g L := lt_of_lt_of_le (by positivity) hg.1
  have hw' : 0 < w L := lt_of_lt_of_le (by positivity) hw.1
  constructor
  · calc
      _ = c * 2 ^ L / (A * (L : ℝ) ^ 2) := by field_simp
      _ ≤ _ := div_le_div₀ hg'.le hg.1 hw' hw.2
  · calc
      _ ≤ C * L * 2 ^ L / (a * (L : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hg.2 (by positivity) hw.1
      _ = _ := by
        have hL' : 0 < (L : ℝ) := by positivity
        field_simp

/-- The normalized base-two logarithm of the ratio converges to one. -/
theorem log_ratio_tendsto (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A)
    (hg : ∀ᶠ (L : ℕ) in atTop, c * 2 ^ L ≤ g L ∧ g L ≤ C * L * 2 ^ L)
    (hw : ∀ᶠ (L : ℕ) in atTop, a * (L : ℝ) ^ 2 ≤ w L ∧ w L ≤ A * (L : ℝ) ^ 2) :
    Tendsto (fun L => log (g L / w L) / log 2 / L) atTop (𝓝 1) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_power_rate (div_pos hc hA) 2) (log_power_rate (div_pos hC ha) 1) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hg, hw] with L hL hgL hwL
    have h := (ratio_bounds hL hc hC ha hA hgL hwL).1
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (log_le_log (by positivity) h) h₂.le) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hg, hw] with L hL hgL hwL
    obtain ⟨h₁, h₂'⟩ := ratio_bounds hL hc hC ha hA hgL hwL
    have hp : 0 < g L / w L := lt_of_lt_of_le (by positivity) h₁
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (log_le_log hp h₂') h₂.le) (by positivity)

/-- An explicit eventual exponential sandwich, using integer exponents. -/
theorem exponential_bounds (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A)
    (hg : ∀ᶠ (L : ℕ) in atTop, c * 2 ^ L ≤ g L ∧ g L ≤ C * L * 2 ^ L)
    (hw : ∀ᶠ (L : ℕ) in atTop, a * (L : ℝ) ^ 2 ≤ w L ∧ w L ≤ A * (L : ℝ) ^ 2) :
    ∀ᶠ (L : ℕ) in atTop, 2 ^ (L / 2) ≤ g L / w L ∧ g L / w L ≤ 2 ^ (2 * L) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h := log_ratio_tendsto hc hC ha hA hg hw
  filter_upwards [eventually_gt_atTop (0 : ℕ), hg, hw,
    h.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    h.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with L hL hgL hwL hlo hhi
  have hL' : 0 < (L : ℝ) := by positivity
  have hp : 0 < g L / w L :=
    lt_of_lt_of_le (by positivity) (ratio_bounds hL hc hC ha hA hgL hwL).1
  constructor
  · apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow]
    have h₁ := (lt_div_iff₀ h₂).mp ((lt_div_iff₀ hL').mp hlo)
    have hfloor : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := L) (n := 2))
    exact (mul_le_mul_of_nonneg_right hfloor h₂.le).trans (by linarith)
  · apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact ((div_lt_iff₀ h₂).mp ((div_lt_iff₀ hL').mp hhi)).le

end Separation.Growth
