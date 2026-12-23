import Separation.ProbabilityFloor
import Mathlib.Data.Nat.Log

/-!
# Explicit upper budget at every nonnegative probability floor

The numeric bound uses the manuscript's binary powering budget (one
projection and one product for a square when no square gate is available).
The scalar guarantee is lifted to arbitrary vectors without a measurability
assumption. This module bounds the operation budgets, independently of a
choice of graph encoding.
-/

noncomputable section
namespace Separation.UpperCost

open Real ProbabilityFloor

/-- Write the endpoint separately because the real logarithm is total in Lean. -/
def rate (n : ℕ) (τ : ℝ) : ℝ :=
  if τ = 0 then (n:ℝ) else min (n:ℝ) (log (1/τ))

/-- An upper budget per coordinate. For the reciprocal chain, two constants,
    a product, a sum, and a reciprocal cost five, in addition to one input.
    Each squaring takes at most a projection and a product. -/
def budget (n : ℕ) (τ : ℝ) : ℕ :=
  if τ = 0 ∨ n ≤ 2^rounds τ then 7 + 3 * Nat.log 2 n
  else 6 + 2 * rounds τ

def surrogate (n : ℕ) (τ p : ℝ) : ℝ :=
  if τ = 0 then (1-p)^n else approx n (2^rounds τ) p

theorem exact_branch {n : ℕ} {τ : ℝ} (h : τ = 0 ∨ n ≤ 2^rounds τ) (p : ℝ) :
    surrogate n τ p = (1-p)^n ∧ budget n τ = 7 + 3 * Nat.log 2 n := by
  refine ⟨?_, if_pos h⟩
  unfold surrogate
  split
  · rfl
  next ht => exact if_pos (h.resolve_left ht)

theorem reciprocal_branch {n : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (h : 2^rounds τ < n)
    (p : ℝ) :
    surrogate n τ p =
      (squares (1 + ((n:ℝ) / ((2^rounds τ : ℕ):ℝ)) * p) (rounds τ))⁻¹ ∧
    budget n τ = 6 + 2 * rounds τ := by
  have hn : ¬(τ = 0 ∨ n ≤ 2^rounds τ) := by
    rintro (hz | hle)
    · exact hτ hz
    · exact (not_le.mpr h) hle
  rw [surrogate, if_neg hτ, budget, if_neg hn]
  exact ⟨approx_chain h p, rfl⟩

private lemma round_bound {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (rounds τ : ℝ) ≤ 11 + 3 * log (2 + log (1 / τ)) := by
  let z := log (1 / τ)
  have hz : 0 ≤ z := log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hz' : 0 < 2+z := by linarith
  have ht := (cutoff_spec hτ hτ').1
  have ht' : cutoff τ ≤ 3 * (2+z) := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
    rw [log_pow] at hh
    push_cast at hh
    unfold cutoff
    rw [show (100:ℝ)/τ = 100*(1/τ) by ring, log_mul (by norm_num) (by positivity)]
    change log 100 + z ≤ 3 * (2+z)
    linarith [log_two_lt_d9]
  have hv : 1 ≤ 100 * (cutoff τ)^2 := by nlinarith
  have hm : 100 * (cutoff τ)^2 ≤ (2:ℝ)^10 * (2+z)^2 := by
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ cutoff τ) ht']
  have hl := log_le_log (by linarith : 0 < 100 * (cutoff τ)^2) hm
  rw [log_mul (by norm_num : (2:ℝ)^10 ≠ 0) (by positivity : (2+z)^2 ≠ 0), log_pow, log_pow] at hl
  push_cast at hl
  have h2 : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have h2' : 0 < log 2 := by linarith
  have h3 : 0 ≤ log (2+z) := log_nonneg (by linarith)
  have hd : log (100 * (cutoff τ)^2) / log 2 ≤ 10 + 3 * log (2+z) := by
    rw [div_le_iff₀ h2']
    linarith [mul_le_mul_of_nonneg_right h2 h3]
  have hceil := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hv) h2'.le)
  change ((⌈log (100 * (cutoff τ)^2) / log 2⌉₊ : ℕ) : ℝ) ≤ 11 + 3 * log (2+z)
  linarith

private lemma natural_bound {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 3 / 2 * log (2 + (n:ℝ)) := by
  have hh : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n))
    (hh.trans (by linarith : (n:ℝ) ≤ 2 + n))
  rw [log_pow] at h
  have h2 : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

private lemma budget_nat (n : ℕ) (τ : ℝ) :
    budget n τ ≤ 7 + 3 * Nat.log 2 n := by
  unfold budget
  split
  · exact le_rfl
  next h =>
    have hlt : 2^rounds τ < n := lt_of_not_ge (fun hle => h (Or.inr hle))
    have hlog := Nat.log_mono_right (b := 2) hlt.le
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    omega

private lemma budget_round (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    budget n τ ≤ 7 + 3 * rounds τ := by
  unfold budget
  split
  next h =>
    have hlog := Nat.log_mono_right (b := 2) (h.resolve_left hτ.ne')
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    omega
  · omega

/-- A single explicit constant covers every n, every floor in [0,1], and
    both binary powering and the truncated reciprocal-power branch. -/
theorem budget_bound {n : ℕ} {τ : ℝ} (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    (budget n τ : ℝ) ≤ 69 * log (2 + rate n τ) := by
  have h2 : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have hn' : (budget n τ : ℝ) ≤ 69 * log (2 + (n:ℝ)) := by
    have hh : (budget n τ : ℝ) ≤ 7 + 3 * (Nat.log 2 n : ℝ) := by
      exact_mod_cast budget_nat n τ
    have hl := log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2:ℝ) ≤ 2 + n)
    linarith [natural_bound hn]
  unfold rate
  split
  · exact hn'
  next hz =>
    have ht := lt_of_le_of_ne hτ (Ne.symm hz)
    rcases le_total (n:ℝ) (log (1/τ)) with h | h
    · rw [min_eq_left h]
      exact hn'
    · rw [min_eq_right h]
      have hh : (budget n τ : ℝ) ≤ 7 + 3 * (rounds τ : ℝ) := by
        exact_mod_cast budget_round n ht
      have hl := log_le_log (by norm_num : (0:ℝ) < 2)
        (le_add_of_nonneg_right (log_nonneg ((le_div_iff₀ ht).mpr (by linarith)) : 0 ≤ log (1/τ)))
      linarith [round_bound ht hτ']

/-- The same coordinatewise approximation meets both tests, with a total
    budget at most 69 H log(2 + min(n,log(1/τ))). -/
theorem uniform_cost {n H : ℕ} {τ : ℝ} (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (p : Fin H → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/2) :
    ((H * budget n τ : ℕ) : ℝ) ≤ 69 * H * log (2 + rate n τ) ∧
    ∀ i, Pass τ (surrogate n τ (p i)) ((1-p i)^n) ∧
      Pass τ (surrogate n τ (p i)) (Stack.stack n (p i)) := by
  constructor
  · rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left (budget_bound hn hτ hτ')
      (Nat.cast_nonneg (α := ℝ) H)]
  intro i
  rcases hτ.eq_or_lt with hz | ht
  · rw [(exact_branch (n := n) (Or.inl hz.symm) (p i)).1]
    have hf : 0 < (1-p i)^n := pow_pos (by linarith [hp' i]) _
    obtain ⟨hl, hu⟩ := stack_tight hn (hp i) (hp' i)
    constructor
    · unfold Pass
      rw [sub_self, abs_zero]
      linarith [le_max_left ((1-p i)^n) τ]
    · unfold Pass
      rw [abs_le]
      constructor <;> linarith [le_max_left (Stack.stack n (p i)) τ]
  · rw [surrogate, if_neg ht.ne']
    exact uniform_floor ht hτ' hn (hp i) (hp' i)

end Separation.UpperCost
