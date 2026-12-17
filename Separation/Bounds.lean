import Separation.Power
import Separation.Grid

/-! Quantifiers and explicit growth bounds.  The gate counts in the lower
bounds apply to the superclass Power.Computes.  The matching upper bound is
witnessed in the smaller binary addition and multiplication language. -/
noncomputable section
open Real

namespace Separation.Bounds

private theorem binary_count {n : ℕ} (hn : 2 ≤ n) :
    ((2 + 2 * Nat.log 2 n : ℕ) : ℝ) ≤ 8 * log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have hl : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hp : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hu := log_le_log (by positivity) hp
  rw [log_pow] at hu
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]

theorem power_upper (n : ℕ) (hn : 2 ≤ n) :
    ∃ s S, Arithmetic.Program s S ∧ (s:ℝ) ≤ 8 * log n ∧ (fun p : ℝ => (1-p)^n) ∈ S := by
  obtain ⟨s,S,hc,hs,hf⟩ := Arithmetic.binary_powering n (by omega)
  exact ⟨s,S,hc,(Nat.cast_le.mpr hs).trans (binary_count hn),hf⟩

/-- The common multiplicative lower constant works for the two relative
errors and the absolute error.  The threshold depends only on the target
regime, and the coefficient depends only on the elementary gate bounds. -/
theorem power_growth (B : ℕ) (hB : 2 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ,
      (∀ g : Set.Icc (0:ℝ) (1/(4*√(n:ℝ))) → ℝ,
        Power.Computes Subtype.val B s g →
        (∀ p, |g p / (1 - p.val)^n - 1| ≤ 1/20) → c * log n ≤ s) ∧
      (∀ g : Set.Icc (0:ℝ) (1/2) → ℝ,
        Power.Computes Subtype.val B s g →
        (∀ p, |g p / (1 - p.val)^n - 1| ≤ 1/20) → c * log n ≤ s) ∧
      (∀ g : Set.Icc (0:ℝ) 1 → ℝ,
        Power.Computes Subtype.val B s g →
        (∀ p, |g p - (1 - p.val)^n| ≤ 1/n) → c * log (log n) ≤ s) := by
  let L := log (3*(B:ℝ)^2)
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 < L := log_pos (by nlinarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (exp (4 * log 15360)))
  refine ⟨1/(16*L), by positivity, max 400 N, ?_⟩
  intro n hn s
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl : exp (4 * log 15360) < log n := (Real.lt_log_iff_exp_lt hn').mpr
    (hN.trans_le (Nat.cast_le.mpr hn₂))
  have hlog : 4 * log 15360 < log (log n) :=
    (Real.lt_log_iff_exp_lt ((exp_pos _).trans hl)).mpr hl
  have hpos := log_pos (show (1:ℝ) < 15360 by norm_num)
  have ha : 4 * log 15360 ≤ log n := by linarith [Real.add_one_le_exp (4 * log 15360)]
  have hb : log 7680 ≤ log 15360 := log_le_log (by norm_num) (by norm_num)
  have hs : 0 ≤ (s:ℝ)*L := by positivity
  refine ⟨?_,?_,?_⟩
  · intro g hc hr
    have h : (log n - 2*log 15360)/(8*L) ≤ s := Power.rare_lower hB n (by omega) g hc hr
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · intro g hc hr
    have h : (log n - log 7680)/(4*L) ≤ s := Power.fixed_lower hB n (by omega) g hc hr
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · intro g hc hr
    have h : (log (log n) - log 15360)/(4*L) ≤ s := Power.absolute_lower hB n hn₁ g hc hr
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

end Separation.Bounds
