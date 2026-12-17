import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The scalar Swish stack for binomial powering

The residual stream is represented in its two nonzero independent coordinates
after division by the common factor γ. The definitions below include the
LayerNorm distortion, the finite difference and the shifted Swish evaluations.
-/

noncomputable section

namespace Separation.Stack

open Real

def swish (x : ℝ) : ℝ := x / (1 + exp (-x))

def expApprox (C z : ℝ) : ℝ :=
  exp (6 * log C) / log 2 *
    (swish (z - 6 * log C) - 2 * swish (z - 6 * log C - log 2))

def stepSize (C : ℝ) : ℝ := 1 / C ^ 2

def scale (τ p u : ℝ) : ℝ := √(1 + τ ^ 2 * (p ^ 2 + u ^ 2) / 3)

def update (C p u : ℝ) : ℝ :=
  let τ := stepSize C
  let r := scale τ p u
  u + 1 - (expApprox C (u / r + τ * (1 - p / r)) - expApprox C (u / r)) / τ

def state (C p : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => update C p (state C p j)

def depth (n : ℕ) : ℕ :=
  ⌈log (1 + log (100 * n) / log 2) / log 2⌉₊

def stack (n : ℕ) (p : ℝ) : ℝ :=
  let C := 100 * (n : ℝ)
  let u := state C p (depth n)
  expApprox C (-(n : ℝ) * (u / scale (stepSize C) p u))

def newton (p u : ℝ) : ℝ := u + 1 - (1 - p) * exp u

def exactState (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => newton p (exactState p j)

private lemma half_log_two : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
private lemma log_two_upper : log 2 ≤ 3 / 4 := by linarith [log_two_lt_d9]
private lemma exp_one_upper : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
private lemma exp_two_upper : exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [exp_one_upper, exp_pos 1]

private lemma swish_pair (w : ℝ) :
    (swish w - 2 * swish (w - log 2)) / (log 2 * exp w) - 1 =
      (-(w + log 2 + log 2 * exp w) * exp w) /
        (log 2 * (1 + exp w) * (2 + exp w)) := by
  have hl : 0 < log 2 := by linarith [half_log_two]
  have hw := exp_pos w
  unfold swish
  rw [exp_neg, exp_neg, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]
  field_simp
  ring

private lemma swish_pair_bound {w : ℝ} (hw : w ≤ -2) :
    |(swish w - 2 * swish (w - log 2)) / (log 2 * exp w) - 1| ≤ -w * exp w := by
  have h₀ := exp_pos w
  have h₁ : exp w ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hl : 0 < log 2 := by linarith [half_log_two]
  have hn : 0 ≤ -(w + log 2 + log 2 * exp w) := by
    nlinarith [log_two_upper]
  have hd : (1 : ℝ) ≤ log 2 * (1 + exp w) * (2 + exp w) := by
    calc
      _ = (1 / 2 : ℝ) * 1 * 2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [half_log_two]
  rw [swish_pair, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (-(w + log 2 + log 2 * exp w) * exp w) / 1 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_one hd
    _ ≤ _ := by rw [div_one]; gcongr; linarith [mul_pos hl h₀]

private lemma tail_bound {C w : ℝ} (hC : 200 ≤ C) (hw : w ≤ 3 - 6 * log C) :
    -w * exp w ≤ (stepSize C) ^ 2 := by
  have hC₀ : 0 < C := by linarith
  have hl : 1 ≤ log C := by
    apply (le_log_iff_exp_le hC₀).mpr
    linarith [exp_one_upper]
  have he₃ : exp 3 ≤ 27 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, exp_add]
    nlinarith [exp_two_upper, exp_one_upper, exp_pos 1]
  have h₁ : -w ≤ 6 * log C * exp (3 - 6 * log C - w) := by
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (3 - 6 * log C - w))
      (show 0 ≤ 6 * log C by linarith)
    nlinarith [mul_nonneg (show 0 ≤ 6 * log C - 1 by linarith)
      (show 0 ≤ 3 - 6 * log C - w by linarith)]
  calc
    _ ≤ 6 * log C * exp (3 - 6 * log C - w) * exp w :=
      mul_le_mul_of_nonneg_right h₁ (exp_pos w).le
    _ = 6 * log C * (exp 3 / C ^ 6) := by
      rw [mul_assoc, ← exp_add, sub_add_cancel, exp_sub,
        show (6 : ℝ) * log C = (↑(6 : ℕ) : ℝ) * log C by norm_num,
        exp_nat_mul, exp_log hC₀]
    _ ≤ 6 * C * (27 / C ^ 6) := by gcongr; exact log_le_self hC₀.le
    _ ≤ _ := by unfold stepSize; field_simp; nlinarith

/-- Relative error of the two shifted Swish units, uniformly on the entire left ray. -/
theorem expApprox_relative {C z : ℝ} (hC : 200 ≤ C) (hz : z ≤ 3) :
    |expApprox C z / exp z - 1| ≤ stepSize C ^ 2 := by
  have hC₀ : 0 < C := by linarith
  have hl : 1 ≤ log C := (le_log_iff_exp_le hC₀).mpr (by linarith [exp_one_upper])
  have h : expApprox C z / exp z =
      (swish (z - 6 * log C) - 2 * swish (z - 6 * log C - log 2)) /
        (log 2 * exp (z - 6 * log C)) := by
    unfold expApprox
    rw [exp_sub]
    have hp : 0 < log 2 := by linarith [half_log_two]
    field_simp
  rw [h]
  exact (swish_pair_bound (by linarith : z - 6 * log C ≤ -2)).trans
    (tail_bound hC (by linarith))

private lemma expApprox_absolute {C z : ℝ} (hC : 200 ≤ C) (hz : z ≤ 2) :
    |expApprox C z - exp z| ≤ 9 * stepSize C ^ 2 := by
  calc
    _ = |exp z * (expApprox C z / exp z - 1)| := by
      rw [mul_sub, mul_div_cancel₀ _ (exp_ne_zero z), mul_one]
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul ((exp_le_exp.mpr hz).trans exp_two_upper)
        (expApprox_relative hC (by linarith)) (abs_nonneg _) (by norm_num)

private lemma stepSize_range {C : ℝ} (hC : 200 ≤ C) :
    0 < stepSize C ∧ stepSize C ≤ 1 / 40000 := by
  have hh : (40000 : ℝ) ≤ C ^ 2 := by nlinarith
  unfold stepSize
  exact ⟨div_pos zero_lt_one (by linarith), div_le_div_of_nonneg_left
    zero_le_one (by norm_num) hh⟩

theorem scale_bounds {p u : ℝ} (τ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hu : |u| ≤ 1) : 1 ≤ scale τ p u ∧ scale τ p u ≤ 1 + τ ^ 2 := by
  have h0 : 0 ≤ τ ^ 2 * (p ^ 2 + u ^ 2) / 3 := by positivity
  have h1 : p ^ 2 + u ^ 2 ≤ 2 := by
    obtain ⟨h₂, h₃⟩ := abs_le.mp hu
    nlinarith
  unfold scale
  refine ⟨le_sqrt_of_sq_le (by linarith), (sqrt_le_left (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg τ), sq_nonneg (τ ^ 2)]

private lemma normalized_error {x r τ : ℝ} (hx : |x| ≤ 1)
    (hr : 1 ≤ r) (hr' : r ≤ 1 + τ ^ 2) : |x / r - x| ≤ τ ^ 2 := by
  have hr₀ : 0 < r := by linarith
  calc
    _ = |x * (1 - r) / r| := by congr 1; field_simp
    _ ≤ _ := by
      rw [abs_div, abs_mul, abs_of_pos hr₀, abs_of_nonpos (by linarith : 1 - r ≤ 0)]
      apply (div_le_iff₀ hr₀).mpr
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ -(1 - r) by linarith),
        mul_le_mul_of_nonneg_left hr (sq_nonneg τ)]

private lemma normalized_product {p u t v τ : ℝ}
    (hτ : τ ≤ 1 / 40000) (hτ₀ : 0 < τ)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hu : u ≤ 1)
    (htp : |t - p| ≤ τ ^ 2) (hvu : |v - u| ≤ τ ^ 2) :
    |(1 - t) * exp v - (1 - p) * exp u| ≤ 9 * τ ^ 2 := by
  have he : exp u ≤ 3 := (exp_le_exp.mpr hu).trans exp_one_upper
  have h₀ : |v - u| ≤ 1 := hvu.trans (by nlinarith)
  have h₁ : |exp v - exp u| ≤ 6 * τ ^ 2 := by
    calc
      _ = |exp u * (exp (v - u) - 1)| := by rw [mul_sub, ← exp_add, add_sub_cancel, mul_one]
      _ ≤ 3 * (2 * τ ^ 2) := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul he ((abs_exp_sub_one_le h₀).trans (by gcongr)) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ = |(1 - t) * (exp v - exp u) + (p - t) * exp u| := by congr 1; ring
    _ ≤ |(1 - t) * (exp v - exp u)| + |(p - t) * exp u| := abs_add_le _ _
    _ ≤ 1 * (6 * τ ^ 2) + τ ^ 2 * 3 := by
      rw [abs_mul, abs_mul, abs_sub_comm p, abs_of_pos (exp_pos u)]
      exact add_le_add (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) h₁
        (abs_nonneg _) zero_le_one) (mul_le_mul htp he (exp_pos u).le (sq_nonneg _))
    _ = _ := by ring

private lemma difference_bound {C t v : ℝ} (hC : 200 ≤ C)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hv : v ≤ 1) :
    |(expApprox C (v + stepSize C * (1 - t)) - expApprox C v) / stepSize C -
      (1 - t) * exp v| ≤ 21 * stepSize C := by
  let τ := stepSize C
  have hτ : 0 < τ := (stepSize_range hC).1
  have hτ' : τ ≤ 1 / 40000 := (stepSize_range hC).2
  let d := τ * (1 - t)
  have hd : 0 ≤ d := mul_nonneg hτ.le (by linarith)
  have hd' : d ≤ τ := by unfold d; nlinarith
  have hd₁ : |d| ≤ 1 := by rw [abs_of_nonneg hd]; linarith
  have hexp : |exp (v + d) - exp v - exp v * d| ≤ 3 * τ ^ 2 := by
    calc
      _ = |exp v * (exp d - 1 - d)| := by rw [exp_add]; congr 1; ring
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul ((exp_le_exp.mpr hv).trans exp_one_upper)
          ((abs_exp_sub_one_sub_id_le hd₁).trans (by gcongr)) (abs_nonneg _) (by norm_num)
  have h₁ : |expApprox C (v + d) - exp (v + d)| ≤ 9 * τ ^ 2 :=
    expApprox_absolute hC (by linarith)
  have h₂ : |expApprox C v - exp v| ≤ 9 * τ ^ 2 := expApprox_absolute hC (by linarith)
  change |(expApprox C (v + d) - expApprox C v) / τ - (1 - t) * exp v| ≤ 21 * τ
  rw [div_sub' hτ.ne', abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  have h₃ : exp v * d = τ * ((1 - t) * exp v) := by unfold d; ring
  rw [h₃] at hexp
  obtain ⟨h₄, h₅⟩ := abs_le.mp hexp
  obtain ⟨h₆, h₇⟩ := abs_le.mp h₁
  obtain ⟨h₈, h₉⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Error in one actual Swish update, including the normalization. -/
theorem update_error {C p u : ℝ} (hC : 200 ≤ C)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hu : |u| ≤ 1) :
    |update C p u - newton p u| ≤ 24 * stepSize C := by
  let τ := stepSize C
  let r := scale τ p u
  obtain ⟨hr, hr'⟩ : 1 ≤ r ∧ r ≤ 1 + τ ^ 2 := scale_bounds τ hp hp' hu
  have hτ : 0 < τ := (stepSize_range hC).1
  have hτ' : τ ≤ 1 / 40000 := (stepSize_range hC).2
  have hr₀ : 0 < r := by linarith
  have ht : 0 ≤ p / r := div_nonneg hp hr₀.le
  have ht' : p / r ≤ 1 / 2 := (div_le_iff₀ hr₀).mpr (by linarith)
  have hu' := (abs_le.mp hu).2
  have hv : u / r ≤ 1 := (div_le_iff₀ hr₀).mpr (by linarith)
  have h₁ := difference_bound hC ht ht' hv
  have h₂ := normalized_product hτ' hτ ht ht' hu'
    (normalized_error (by rw [abs_of_nonneg hp]; linarith : |p| ≤ 1) hr hr')
    (normalized_error hu hr hr')
  dsimp [update, newton]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_sub_le _ ((1 - p / r) * exp (u / r)) _).trans ?_
  apply (add_le_add h₁ h₂).trans
  change 21 * τ + 9 * τ ^ 2 ≤ 24 * τ
  nlinarith

private lemma log_two_iff {x : ℝ} (hx : 0 < x) (m : ℕ) :
    log x / log 2 ≤ m ↔ x ≤ 2 ^ m := by
  rw [div_le_iff₀ (show 0 < log 2 by linarith [half_log_two]),
    ← log_pow, log_le_log_iff hx (by positivity)]

private lemma depth_aux {n : ℕ} (hn : 2 ≤ n) : 8 + n ≤ 2 ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [Nat.mul_succ, pow_add]
    omega

/-- The ceiling in the statement gives both a sufficient approximation
accuracy and a linear upper bound on the accumulated perturbations. -/
theorem depth_bounds {n : ℕ} (hn : 2 ≤ n) :
    depth n ≤ 2 * n ∧ 2 * (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (2 ^ depth n : ℕ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < 100 * (n : ℝ) := by linarith
  have hl : 0 < log 2 := by linarith [half_log_two]
  have ha : 0 < 1 + log (100 * (n : ℝ)) / log 2 := by
    have := log_pos (show 1 < 100 * (n : ℝ) by linarith)
    positivity
  constructor
  · apply Nat.ceil_le.mpr
    apply (log_two_iff ha _).mpr
    have hx : log (100 * (n : ℝ)) / log 2 ≤ ↑(7 + n : ℕ) := by
      apply (log_two_iff hC _).mpr
      rw [pow_add]
      have hh : 100 * n ≤ 2 ^ 7 * 2 ^ n := by
        have : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      exact_mod_cast hh
    have hy : (↑(8 + n : ℕ) : ℝ) ≤ 2 ^ (2 * n) := by exact_mod_cast depth_aux hn
    push_cast at hx hy
    linarith
  · have hm : log (1 + log (100 * (n : ℝ)) / log 2) / log 2 ≤ ↑(depth n) := Nat.le_ceil _
    have hh := (log_two_iff ha _).mp hm
    apply (log_two_iff (by positivity : 0 < 2 * (100 * (n : ℝ))) _).mp
    rw [log_mul (by norm_num) hC.ne', add_div, div_self hl.ne', Nat.cast_pow, Nat.cast_ofNat]
    exact hh

/-- A log-log upper bound on the number of blocks, including the readout. -/
theorem block_count_bound {n : ℕ} (hn : 2 ≤ n) :
    (depth n : ℝ) + 1 ≤ 7 + log (log n) / log 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hl : 0 < log 2 := by linarith [half_log_two]
  have hnlog : 1 / 2 ≤ log n := half_log_two.trans (log_le_log (by norm_num) hn')
  have h₀ : 1 ≤ 1 + log (100 * (n : ℝ)) / log 2 :=
    le_add_of_nonneg_right (div_nonneg (log_nonneg (by linarith)) hl.le)
  have h₁ : log 100 / log 2 ≤ 7 := by
    have := (log_two_iff (by norm_num : (0 : ℝ) < 100) 7).mpr (by norm_num)
    norm_num at this
    exact this
  have h₂ : log n / log 2 ≤ 2 * log n := by
    rw [div_le_iff₀ hl]
    nlinarith [half_log_two]
  have h₃ : 1 + log (100 * (n : ℝ)) / log 2 ≤ 2 ^ 5 * log n := by
    rw [log_mul (by norm_num) hn₀.ne', add_div]
    linarith
  have h₄ := log_le_log (by linarith) h₃
  rw [log_mul (by norm_num) (by linarith : log n ≠ 0), log_pow] at h₄
  have h₅ := div_le_div_of_nonneg_right h₄ hl.le
  rw [add_div, mul_div_cancel_right₀ _ hl.ne'] at h₅
  have h₆ := Nat.ceil_lt_add_one (div_nonneg (log_nonneg h₀) hl.le)
  unfold depth
  push_cast at h₅
  linarith

private lemma target_range {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    0 ≤ -log (1 - p) ∧ -log (1 - p) ≤ 3 / 4 := by
  have h₀ : 0 < 1 - p := by linarith
  have h₁ := log_le_log (by norm_num : (0 : ℝ) < 2⁻¹)
    (show (2 : ℝ)⁻¹ ≤ 1 - p by linarith)
  rw [log_inv] at h₁
  exact ⟨neg_nonneg.mpr (log_nonpos h₀.le (by linarith)), by linarith [log_two_upper]⟩

private lemma newton_eq {p : ℝ} (hp' : p ≤ 1 / 2) (u : ℝ) :
    newton p u = u + 1 - exp (u - -log (1 - p)) := by
  unfold newton
  rw [sub_neg_eq_add, exp_add, exp_log (by linarith : 0 < 1 - p), mul_comm]

private lemma ordered_stability {p x y : ℝ} (hp' : p ≤ 1 / 2)
    (hxy : x ≤ y) (hy : y ≤ -log (1 - p) + 1 / 10) :
    |newton p x - newton p y| ≤ |x - y| := by
  let v := -log (1 - p)
  have h₀ : exp (x - v) ≤ exp (y - v) := exp_le_exp.mpr (by linarith)
  have h₁ : exp (y - v) ≤ 2 := by
    have h := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
    exact (exp_le_exp.mpr (show y - v ≤ 1 / 10 by unfold v; linarith)).trans (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos (y - v)).le
  rw [← exp_add, sub_add_sub_cancel] at h₂
  rw [newton_eq hp', newton_eq hp', abs_of_nonpos (by linarith : x - y ≤ 0)]
  change |x + 1 - exp (x - v) - (y + 1 - exp (y - v))| ≤ -(x - y)
  exact abs_le.mpr ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxy)]⟩

theorem newton_stability {p x y : ℝ} (hp' : p ≤ 1 / 2)
    (hx : x ≤ -log (1 - p) + 1 / 10) (hy : y ≤ -log (1 - p) + 1 / 10) :
    |newton p x - newton p y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · exact ordered_stability hp' h hy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact ordered_stability hp' h hx

/-- Quadratic error estimate for exact Newton iteration. -/
theorem newton_remainder {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ d - 1 + exp (-d) ∧ d - 1 + exp (-d) ≤ d ^ 2 / 2 := by
  let f := fun x : ℝ => 1 - x + x * x / 2 - exp (-x)
  have hf : ∀ x, HasDerivAt f (-1 + x + exp (-x)) x := by
    intro x
    have h := hasDerivAt_id' x
    convert ((h.const_sub 1).add ((h.fun_mul h).div_const 2)).sub h.neg.exp using 1
    simp
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hf
    (by intro x; change 0 ≤ -1 + x + exp (-x); linarith [add_one_le_exp (-x)])
  have h := hm hd
  simp [f] at h
  exact ⟨by linarith [add_one_le_exp (-d)], by linarith⟩

/-- The exact iterations stay between zero and the logarithm, with doubly
exponential error decay. -/
theorem exact_state_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (j : ℕ) :
    0 ≤ exactState p j ∧ 0 ≤ -log (1 - p) - exactState p j ∧
    -log (1 - p) - exactState p j ≤ 2 / (2 : ℝ) ^ (2 ^ j : ℕ) := by
  induction j with
  | zero =>
    obtain ⟨h₀, h₁⟩ := target_range hp hp'
    norm_num [exactState]
    exact ⟨by linarith, by linarith⟩
  | succ j ih =>
    obtain ⟨hu, hd, h⟩ := ih
    let d := -log (1 - p) - exactState p j
    have h₀ : 0 ≤ d := hd
    have h₁ := newton_remainder h₀
    have h₂ : exactState p (j + 1) = exactState p j + 1 - exp (-d) := by
      rw [exactState, newton_eq hp']
      unfold d
      rw [neg_sub]
    have h₃ : -log (1 - p) - exactState p (j + 1) = d - 1 + exp (-d) := by
      rw [h₂]
      unfold d
      ring
    rw [h₃]
    refine ⟨by rw [h₂]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h₀)], h₁.1, h₁.2.trans ?_⟩
    calc
      _ ≤ (2 / (2 : ℝ) ^ (2 ^ j : ℕ)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ h 2) (by norm_num)
      _ = _ := by rw [pow_succ 2 j, pow_mul]; ring

private lemma accumulated_bound {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ 2 * n) :
    n * (24 * (j : ℝ) * stepSize (100 * n)) ≤ 48 / 10000 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj
  have hn₀ : (0 : ℝ) < n := by linarith
  calc
    _ ≤ n * (24 * (2 * (n : ℝ)) * stepSize (100 * n)) := by unfold stepSize; gcongr
    _ = _ := by unfold stepSize; field_simp; ring

private lemma small_perturbation {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ 2 * n) :
    24 * (j : ℝ) * stepSize (100 * n) ≤ 1 / 10 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [accumulated_bound hn hj, show 0 ≤ 24 * (j : ℝ) * stepSize (100 * n) by
    unfold stepSize; positivity]

private lemma state_interval {p u : ℝ} {j : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h : |u - exactState p j| ≤ 1 / 10) :
    |u| ≤ 1 ∧ u ≤ -log (1 - p) + 1 / 10 ∧ exactState p j ≤ -log (1 - p) + 1 / 10 := by
  obtain ⟨h₀, h₁, _⟩ := exact_state_bounds hp hp' j
  obtain ⟨h₂, h₃⟩ := abs_le.mp h
  exact ⟨abs_le.mpr ⟨by linarith, by linarith [(target_range hp hp').2]⟩,
    by linarith, by linarith⟩

/-- Each residual update contributes at most 24 τ to the absolute error. -/
theorem state_stability {n j : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hj : j ≤ 2 * n) :
    |state (100 * n) p j - exactState p j| ≤ 24 * (j : ℝ) * stepSize (100 * n) := by
  induction j with
  | zero => simp [state, exactState]
  | succ j ih =>
    have hj₀ : j ≤ 2 * n := by omega
    have h := ih hj₀
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hC : 200 ≤ 100 * (n : ℝ) := by linarith
    obtain ⟨hu, hx, hy⟩ := state_interval hp hp' (h.trans (small_perturbation hn hj₀))
    rw [state, exactState]
    refine (abs_sub_le _ (newton p (state (100 * n) p j)) _).trans ?_
    refine (add_le_add (update_error hC hp hp' hu) ((newton_stability hp' hx hy).trans h)).trans ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

private lemma exact_final_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    n * |exactState p (depth n) - -log (1 - p)| ≤ 1 / 100 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  obtain ⟨_, h₁, h₂⟩ := exact_state_bounds hp hp' (depth n)
  rw [abs_sub_comm, abs_of_nonneg h₁]
  calc
    _ ≤ n * (2 / (2 : ℝ) ^ (2 ^ depth n : ℕ)) := mul_le_mul_of_nonneg_left h₂ hn₀.le
    _ ≤ n * (2 / (2 * (100 * (n : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hn₀.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (depth_bounds hn).2
    _ = _ := by field_simp

private lemma scaled_norm_error {n : ℕ} (hn : 2 ≤ n) :
    n * (stepSize (100 * n)) ^ 2 ≤ 1 / 100000 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  unfold stepSize
  field_simp
  nlinarith [show (8 : ℝ) ≤ (n : ℝ) ^ 3 by
    exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hn' _)]

/-- Error of the exponent used by the final block after the last normalization. -/
theorem readout_error {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    let u := state (100 * n) p (depth n)
    n * |u / scale (stepSize (100 * n)) p u - -log (1 - p)| < 15 / 1000 := by
  let u := state (100 * n) p (depth n)
  let r := scale (stepSize (100 * n)) p u
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hj := (depth_bounds hn).1
  have hu := state_stability hn hp hp' hj
  have hx : |u| ≤ 1 := (state_interval hp hp' (hu.trans (small_perturbation hn hj))).1
  obtain ⟨hr, hr'⟩ := scale_bounds (stepSize (100 * n)) hp hp' hx
  have h₀ : (n : ℝ) * |u / r - u| ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_left (normalized_error hx hr hr') hn₀.le).trans (scaled_norm_error hn)
  have h₁ : (n : ℝ) * |u - exactState p (depth n)| ≤ 48 / 10000 :=
    (mul_le_mul_of_nonneg_left hu hn₀.le).trans (accumulated_bound hn hj)
  have h₂ := exact_final_bound hn hp hp'
  change (n : ℝ) * |u / r - -log (1 - p)| < 15 / 1000
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ u _).trans (add_le_add (le_refl _) (abs_sub_le _ (exactState p (depth n)) _)))
    hn₀.le) ?_
  linarith

private lemma ratio_bound {a b : ℝ} (ha : |a - 1| ≤ 1 / 40000)
    (hb : |b| ≤ 15 / 1000) : |a * exp b - 1| ≤ 1 / 20 := by
  have he : |exp b - 1| ≤ 3 / 100 := by
    exact (abs_exp_sub_one_le (hb.trans (by norm_num))).trans (by linarith)
  have he' : |exp b| ≤ 2 := by
    rw [abs_of_pos (exp_pos _)]
    linarith [(abs_le.mp he).2]
  calc
    _ = |(a - 1) * exp b + (exp b - 1)| := by congr 1; ring
    _ ≤ |(a - 1) * exp b| + |exp b - 1| := abs_add_le _ _
    _ ≤ 1 / 40000 * 2 + 3 / 100 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul ha he' (abs_nonneg _) (by norm_num)) he
    _ ≤ _ := by norm_num

/-- Theorem on binomial zero probability, part 2. The explicit scalar formula
for the prescribed stack satisfies the uniform relative tolerance. -/
theorem stack_relative {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    |stack n p / (1 - p) ^ n - 1| ≤ 1 / 20 := by
  let C := 100 * (n : ℝ)
  let u := state C p (depth n)
  let w := u / scale (stepSize C) p u
  let z := -(n : ℝ) * w
  let b := z - n * log (1 - p)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hC : 200 ≤ C := by unfold C; linarith
  have hb : |b| ≤ 15 / 1000 := by
    rw [show b = -(n : ℝ) * (w - -log (1 - p)) by unfold b z; ring,
      abs_mul, abs_neg, abs_of_pos hn₀]
    exact (readout_error hn hp hp').le
  have hz : z ≤ 3 := by
    have h₀ := (abs_le.mp hb).2
    unfold b at h₀
    linarith [mul_nonpos_of_nonneg_of_nonpos hn₀.le
      (log_nonpos (by linarith : 0 ≤ 1 - p) (by linarith))]
  have ha : |expApprox C z / exp z - 1| ≤ 1 / 40000 := by
    obtain ⟨h₀, h₁⟩ := stepSize_range hC
    exact (expApprox_relative hC hz).trans (by nlinarith)
  have h := ratio_bound ha hb
  unfold b at h
  rw [exp_sub, exp_nat_mul, exp_log (by linarith : 0 < 1 - p),
    ← mul_div_assoc, div_mul_cancel₀ _ (exp_ne_zero _)] at h
  exact h


/-! ## Sparse matrices and the actual pre-normalized residual stream

The attention branches are zero. Indices in the definitions start at zero.
Each block has a model width of six. There are four hidden coordinates for
each Newton step and two for the last exponential. -/

def row6 {α : Type} (a b c d e f : α) : Fin 6 → α :=
  fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def row4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | _ => d

def row2 {α : Type} (a b : α) : Fin 2 → α :=
  fun i => match i.val with
    | 0 => a | _ => b

def layerNorm (η : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let μ := (∑ i, x i) / 6
  let σ := √(η + (∑ i, (x i - μ) ^ 2) / 6)
  fun i => (x i - μ) / σ

structure Block (w : ℕ) where
  A : Fin w → Fin 6 → ℝ
  b : Fin w → ℝ
  B : Fin 6 → Fin w → ℝ
  c : Fin 6 → ℝ

def Block.hidden {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) (i : Fin w) : ℝ :=
  swish ((∑ j, M.A i j * layerNorm η x j) + M.b i)

def Block.eval {w : ℕ} (M : Block w) (η : ℝ) (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  x i + (∑ j, M.B i j * M.hidden η x j) + M.c i

def gain (η C : ℝ) : ℝ := √η * stepSize C

def amplitude (η C : ℝ) : ℝ := √η * C ^ 6 / log 2

def stepBlock (η C : ℝ) : Block 4 :=
  let τ := stepSize C
  let b := 6 * log C
  let D := amplitude η C
  let γ := gain η C
  let x := row6 (-1) 0 (C ^ 2) 0 0 0
  let y := row6 0 0 (C ^ 2) 0 0 0
  ⟨row4 x x y y, row4 (τ - b) (τ - b - log 2) (-b) (-b - log 2),
   row6 0 0 (row4 (-D) (2 * D) D (-(2 * D))) (row4 D (-(2 * D)) (-D) (2 * D)) 0 0,
   row6 0 0 γ (-γ) 0 0⟩

def lastBlock (η C n : ℝ) : Block 2 :=
  let b := 6 * log C
  let D := stepSize C * amplitude η C
  let y := row6 0 0 (-(n * C ^ 2)) 0 0 0
  ⟨row2 y y, row2 (-b) (-b - log 2), row6 0 0 0 0 (row2 D (-(2 * D))) 0, 0⟩

def embedding (η C : ℝ) : Fin 6 → ℝ := row6 (gain η C) (-(gain η C)) 0 0 0 0

def readout (η C : ℝ) : Fin 6 → ℝ := row6 0 0 0 0 (1 / gain η C) 0

def stream (η C p : ℝ) : ℕ → Fin 6 → ℝ
  | 0 => fun i => embedding η C i * p
  | j + 1 => (stepBlock η C).eval η (stream η C p j)

def network (η : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  let C := 100 * (n : ℝ)
  let y := (lastBlock η C n).eval η (stream η C p (depth n))
  ∑ i, readout η C i * y i

def token (η C p u : ℝ) : Fin 6 → ℝ :=
  let γ := gain η C
  row6 (γ * p) (-(γ * p)) (γ * u) (-(γ * u)) 0 0

private lemma gain_pos {η C : ℝ} (hη : 0 < η) (hC : 0 < C) : 0 < gain η C := by
  unfold gain stepSize
  positivity

theorem token_normalization {η : ℝ} (hη : 0 < η) (C p u : ℝ) :
    layerNorm η (token η C p u) =
      let τ := stepSize C
      let r := scale τ p u
      row6 (τ * (p / r)) (-(τ * (p / r))) (τ * (u / r)) (-(τ * (u / r))) 0 0 := by
  have hμ : (∑ i, token η C p u i) / 6 = 0 := by
    simp [token, row6, Fin.sum_univ_succ]
  have hσ : √(η + (∑ i, (token η C p u i - 0) ^ 2) / 6) =
      √η * scale (stepSize C) p u := by
    unfold scale
    rw [← sqrt_mul hη.le]
    congr 1
    simp [token, row6, Fin.sum_univ_succ, gain, mul_pow, sq_sqrt hη.le]
    ring
  unfold layerNorm
  dsimp only
  rw [hμ, hσ]
  have he (x : ℝ) : gain η C * x / (√η * scale (stepSize C) p u) =
      stepSize C * (x / scale (stepSize C) p u) := by
    have h : 0 < √η := sqrt_pos.mpr hη
    unfold gain
    rw [mul_assoc, mul_div_mul_left _ _ h.ne', mul_div_assoc]
  funext i
  fin_cases i <;> simp [token, row6, he, neg_div]

private lemma step_hidden {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (p u : ℝ) :
    (stepBlock η C).hidden η (token η C p u) =
      let τ := stepSize C
      let r := scale τ p u
      let a := u / r + τ * (1 - p / r) - 6 * log C
      let b := u / r - 6 * log C
      row4 (swish a) (swish (a - log 2)) (swish b) (swish (b - log 2)) := by
  have ht : C ^ 2 * stepSize C = 1 := by unfold stepSize; field_simp
  funext i
  unfold Block.hidden
  rw [token_normalization hη]
  fin_cases i <;>
    simp [stepBlock, row4, row6, Fin.sum_univ_succ, ← mul_assoc, ht] <;>
    congr 1 <;> ring

private lemma amplitude_eq {C : ℝ} (hC : 0 < C) (η : ℝ) :
    amplitude η C = √η * (exp (6 * log C) / log 2) := by
  rw [show (6 : ℝ) * log C = (↑(6 : ℕ) : ℝ) * log C by norm_num,
    exp_nat_mul, exp_log hC, ← mul_div_assoc]
  rfl

theorem step_realization {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (p u : ℝ) :
    (stepBlock η C).eval η (token η C p u) = token η C p (update C p u) := by
  have ht : 0 < stepSize C := by unfold stepSize; positivity
  have he : gain η C * update C p u =
      gain η C * u + gain η C -
        √η * (expApprox C (u / scale (stepSize C) p u +
          stepSize C * (1 - p / scale (stepSize C) p u)) -
          expApprox C (u / scale (stepSize C) p u)) := by
    dsimp only [update, gain]
    rw [mul_sub, mul_add, mul_one, mul_assoc (√η) (stepSize C) (_ / _),
      mul_div_cancel₀ _ ht.ne']
  funext i
  unfold Block.eval
  rw [step_hidden hη hC]
  fin_cases i <;>
    simp [token, stepBlock, row4, row6, Fin.sum_univ_succ, he, amplitude_eq hC, expApprox] <;>
    ring

theorem stream_realization {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (p : ℝ) (j : ℕ) :
    stream η C p j = token η C p (state C p j) := by
  induction j with
  | zero =>
    funext i
    fin_cases i <;> simp [stream, embedding, state, token, row6]
  | succ j ih => rw [stream, ih, step_realization hη hC, state]

private lemma last_hidden {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (p u n : ℝ) :
    (lastBlock η C n).hidden η (token η C p u) =
      let z := -n * (u / scale (stepSize C) p u) - 6 * log C
      row2 (swish z) (swish (z - log 2)) := by
  have ht : C ^ 2 * stepSize C = 1 := by unfold stepSize; field_simp
  funext i
  unfold Block.hidden
  rw [token_normalization hη]
  fin_cases i <;>
    simp [lastBlock, row2, row6, Fin.sum_univ_succ, mul_assoc, ← mul_assoc (C ^ 2), ht] <;>
    congr 1
  ring

theorem last_realization {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (p u n : ℝ) :
    (∑ i, readout η C i * (lastBlock η C n).eval η (token η C p u) i) =
      expApprox C (-n * (u / scale (stepSize C) p u)) := by
  have he : stepSize C * amplitude η C =
      gain η C * (exp (6 * log C) / log 2) := by
    rw [amplitude_eq hC]
    unfold gain
    ring
  have hg := gain_pos hη hC
  unfold Block.eval
  simp only [last_hidden hη hC]
  simp [readout, lastBlock, token, row6, row2, Fin.sum_univ_succ, he, expApprox]
  field_simp
  ring

theorem network_eq_stack {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) (p : ℝ) :
    network η n p = stack n p := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC : 0 < 100 * (n : ℝ) := by positivity
  dsimp only [network]
  rw [stream_realization hη hC, last_realization hη hC]
  rfl

/-- Each nonzero position is counted with its multiplicity in the matrices. -/
def nonzeroEntries (xs : List ℝ) : List ℝ := xs.filter (fun x => decide (x ≠ 0))

def Block.parameters {w : ℕ} (M : Block w) : List ℝ :=
  nonzeroEntries ((List.ofFn M.A).flatMap List.ofFn ++ List.ofFn M.b ++
    (List.ofFn M.B).flatMap List.ofFn ++ List.ofFn M.c)

def embeddedParameters (η C : ℝ) : List ℝ :=
  nonzeroEntries (List.ofFn (embedding η C))

def readoutParameters (η C : ℝ) : List ℝ :=
  nonzeroEntries (List.ofFn (readout η C))

def parameters (η : ℝ) (n : ℕ) : List ℝ :=
  let C := 100 * (n : ℝ)
  embeddedParameters η C ++
    (List.replicate (depth n) (stepBlock η C).parameters).flatten ++
    (lastBlock η C n).parameters ++ readoutParameters η C

private lemma amplitude_pos {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    0 < amplitude η C := by
  have hl : 0 < log 2 := by linarith [half_log_two]
  unfold amplitude
  positivity

private lemma step_params {η C : ℝ} (hη : 0 < η) (hC : 200 ≤ C) :
    (stepBlock η C).parameters =
      let D := amplitude η C
      let t := stepSize C
      let b := 6 * log C
      let γ := gain η C
      [-1, C ^ 2, -1, C ^ 2, C ^ 2, C ^ 2, t - b, t - b - log 2, -b, -b - log 2,
       -D, 2 * D, D, -(2 * D), D, -(2 * D), -D, 2 * D, γ, -γ] := by
  have hC₀ : 0 < C := by linarith
  have hl : 1 ≤ log C := (le_log_iff_exp_le hC₀).mpr (by linarith [exp_one_upper])
  have ht := (stepSize_range hC).2
  have h₁ : stepSize C - 6 * log C ≠ 0 := by linarith
  have h₂ : stepSize C - 6 * log C - log 2 ≠ 0 := by linarith [half_log_two]
  have h₃ : -(6 * log C) - log 2 ≠ 0 := by linarith [half_log_two]
  have h₄ : log C ≠ 0 := by linarith
  have hd := (amplitude_pos hη hC₀).ne'
  have hg := (gain_pos hη hC₀).ne'
  simp [Block.parameters, nonzeroEntries, stepBlock, List.ofFn_succ, row4, row6, h₁, h₂, h₃,
    h₄, hd, hg, hC₀.ne']

private lemma last_params {η C n : ℝ} (hη : 0 < η) (hC : 200 ≤ C) (hn : 0 < n) :
    (lastBlock η C n).parameters =
      let D := stepSize C * amplitude η C
      [-(n * C ^ 2), -(n * C ^ 2), -(6 * log C), -(6 * log C) - log 2, D, -(2 * D)] := by
  have hC₀ : 0 < C := by linarith
  have hl : 1 ≤ log C := (le_log_iff_exp_le hC₀).mpr (by linarith [exp_one_upper])
  have ht := (stepSize_range hC).1.ne'
  have h₁ : -(6 * log C) - log 2 ≠ 0 := by linarith [half_log_two]
  have h₂ : log C ≠ 0 := by linarith
  have hd := (amplitude_pos hη hC₀).ne'
  simp [Block.parameters, nonzeroEntries, lastBlock, List.ofFn_succ, row2, row6, h₁, h₂, ht,
    hd, hC₀.ne', hn.ne']

private lemma embedding_params {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    embeddedParameters η C = [gain η C, -(gain η C)] := by
  simp [embeddedParameters, embedding, nonzeroEntries, List.ofFn_succ, row6,
    (gain_pos hη hC).ne']

private lemma readout_params {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    readoutParameters η C = [1 / gain η C] := by
  simp [readoutParameters, readout, nonzeroEntries, List.ofFn_succ, row6,
    (gain_pos hη hC).ne']

private lemma length_repeated (m : ℕ) (xs : List ℝ) :
    (List.replicate m xs).flatten.length = m * xs.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm]

/-- All nonzero coefficients, including input, biases, writes and readout,
counted by matrix position separately in each block. -/
theorem parameter_count {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    (parameters η n).length = 20 * depth n + 9 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hC : 200 ≤ 100 * (n : ℝ) := by linarith
  have hC₀ : 0 < 100 * (n : ℝ) := by linarith
  dsimp only [parameters]
  rw [embedding_params hη hC₀, step_params hη hC, last_params hη hC hn₀, readout_params hη hC₀]
  simp only [List.length_append, List.length_cons, List.length_nil, length_repeated]
  ring

private lemma coefficient_bounds {η C n : ℝ} (hη : 0 < η) (hC : 200 ≤ C)
    (hn : 0 < n) (hn' : n ≤ C) :
    let B := (8 + 4 * √η + 1 / √η) * C ^ 6
    (∀ x ∈ embeddedParameters η C, |x| ≤ B) ∧
    (∀ x ∈ (stepBlock η C).parameters, |x| ≤ B) ∧
    (∀ x ∈ (lastBlock η C n).parameters, |x| ≤ B) ∧
    (∀ x ∈ readoutParameters η C, |x| ≤ B) := by
  let B := (8 + 4 * √η + 1 / √η) * C ^ 6
  have h₀ : 0 < C := by linarith
  have h₁ : 1 ≤ C := by linarith
  have h₂ : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ h₁ (by norm_num)
  have h₃ : n * C ^ 2 ≤ C ^ 6 := by
    calc
      _ ≤ C * C ^ 2 := by gcongr
      _ = C ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by norm_num)
  have h₄ : C ≤ C ^ 6 := by simpa using pow_le_pow_right₀ h₁ (by norm_num : 1 ≤ (6 : ℕ))
  have h₅ : 0 < √η := sqrt_pos.mpr hη
  have h₆ : 0 < 1 / √η := by positivity
  have hB : 8 * C ^ 6 ≤ B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hD : 4 * √η * C ^ 6 ≤ B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hR : 1 / √η * C ^ 6 ≤ B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hl : 1 ≤ log C := (le_log_iff_exp_le h₀).mpr (by linarith [exp_one_upper])
  have hl' := log_le_self h₀.le
  have hs := half_log_two
  have hs' := log_two_upper
  obtain ⟨ht, ht'⟩ := stepSize_range hC
  have hd := amplitude_pos hη h₀
  have hg := gain_pos hη h₀
  have hd' : 2 * amplitude η C ≤ B := by
    calc
      _ ≤ 2 * (√η * C ^ 6 / (1 / 2)) := by unfold amplitude; gcongr
      _ = 4 * √η * C ^ 6 := by ring
      _ ≤ _ := hD
  have hg' : gain η C ≤ B := by
    calc
      _ ≤ √η * C ^ 6 := mul_le_mul_of_nonneg_left (by linarith) h₅.le
      _ ≤ _ := by linarith [show 0 < √η * C ^ 6 by positivity]
  have hr : 1 / gain η C ≤ B := by
    calc
      _ = 1 / √η * C ^ 2 := by unfold gain stepSize; field_simp
      _ ≤ 1 / √η * C ^ 6 := mul_le_mul_of_nonneg_left h₂ h₆.le
      _ ≤ _ := hR
  have htd : 0 < stepSize C * amplitude η C := by positivity
  have htd' : stepSize C * amplitude η C ≤ amplitude η C :=
    mul_le_of_le_one_left hd.le (by linarith)
  have h1 : |(-1 : ℝ)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |C ^ 2| ≤ B := by rw [abs_of_nonneg (sq_nonneg _)]; linarith
  have h3 : |-(n * C ^ 2)| ≤ B := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
  have h4 : |stepSize C - 6 * log C| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h5 : |stepSize C - 6 * log C - log 2| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h6 : |-(6 * log C)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h7 : |-(6 * log C) - log 2| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h8 : |amplitude η C| ≤ B := by rw [abs_of_pos hd]; linarith
  have h9 : |2 * amplitude η C| ≤ B := by rw [abs_of_pos (by positivity)]; exact hd'
  have h10 : |stepSize C * amplitude η C| ≤ B := by rw [abs_of_pos htd]; linarith
  have h11 : |2 * (stepSize C * amplitude η C)| ≤ B := by rw [abs_of_pos (by positivity)]; linarith
  have h12 : |gain η C| ≤ B := by rw [abs_of_pos hg]; exact hg'
  have h13 : |1 / gain η C| ≤ B := by rw [abs_of_pos (by positivity)]; exact hr
  dsimp only
  rw [embedding_params hη h₀, step_params hη hC, last_params hη hC hn, readout_params hη h₀]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  have hn8 : |-amplitude η C| ≤ B := by rw [abs_neg]; exact h8
  have hn9 : |-(2 * amplitude η C)| ≤ B := by rw [abs_neg]; exact h9
  have hn11 : |-(2 * (stepSize C * amplitude η C))| ≤ B := by rw [abs_neg]; exact h11
  have hn12 : |-gain η C| ≤ B := by rw [abs_neg]; exact h12
  exact ⟨⟨h12, hn12⟩,
    ⟨h1, h2, h1, h2, h2, h2, h4, h5, h6, h7, hn8, h9, h8, hn9, h8, hn9, hn8, h9, h12, hn12⟩,
    ⟨h3, h3, h6, h7, h10, hn11⟩, h13⟩

/-- A polynomial bound whose leading constant depends only on the stabilizer. -/
theorem parameter_bound {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    ∀ x ∈ parameters η n, |x| ≤ (8 + 4 * √η + 1 / √η) * (100 * n) ^ 6 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 200 ≤ 100 * (n : ℝ) := by linarith
  obtain ⟨ha, hb, hc, hd⟩ := coefficient_bounds hη hC
    (by linarith : (0 : ℝ) < n) (by linarith)
  dsimp only [parameters]
  simp only [List.forall_mem_append, List.forall_mem_flatten, List.forall_mem_replicate]
  exact ⟨⟨⟨ha, Or.inr hb⟩, hc⟩, hd⟩

/-- Full estimate for the width-six, one-token, zero-attention construction.
The number of blocks is depth n + 1, including the last two-unit block. -/
theorem one_token_stack {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → |network η n p / (1 - p) ^ n - 1| ≤ 1 / 20) ∧
    (parameters η n).length = 20 * depth n + 9 ∧
    ∀ x ∈ parameters η n, |x| ≤ (8 + 4 * √η + 1 / √η) * (100 * n) ^ 6 := by
  refine ⟨?_, parameter_count hη hn, parameter_bound hη hn⟩
  intro p hp hp'
  rw [network_eq_stack hη hn]
  exact stack_relative hn hp hp'

end Separation.Stack
