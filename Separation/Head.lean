import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
The two-token representation of the zero-count probability.
The estimates hold pointwise on the closed intervals, including their endpoints.
-/

noncomputable section

namespace Separation.Head

open Real

/-- The logarithm of the ratio between the output scale and the Poisson probability. -/
def logit (n p : ℝ) : ℝ := n * p + log (32 * n)

/-- The attenuation of a scalar logit by pre-normalization. -/
def attenuate (n L : ℝ) : ℝ := L / √(1 + L ^ 2 / (128 ^ 2 * n ^ 4))

/-- The closed formula for the attention readout. -/
def head (n p : ℝ) : ℝ := 32 * n / (1 + exp (attenuate n (logit n p)))

/-- Bernoulli's inequality and the quadratic Taylor lower bound for exp. -/
theorem binomial_envelope (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - n * p ^ 2 * (1 + p) / 2 ≤ exp (n * p) * (1 - p) ^ n ∧
    exp (n * p) * (1 - p) ^ n ≤ 1 := by
  have h : 0 ≤ exp p * (1 - p) := mul_nonneg (exp_pos p).le (sub_nonneg.mpr hp')
  have hu : exp p * (1 - p) ≤ 1 := by
    have hh : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
    calc
      _ ≤ exp p * exp (-p) := mul_le_mul_of_nonneg_left hh (exp_pos p).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hl : 1 - p ^ 2 * (1 + p) / 2 ≤ exp p * (1 - p) := by
    calc
      _ = (1 + p + p ^ 2 / 2) * (1 - p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hp) (sub_nonneg.mpr hp')
  rw [exp_nat_mul, ← mul_pow]
  refine ⟨?_, pow_le_one₀ h hu⟩
  calc
    _ ≤ 1 + n * (exp p * (1 - p) - 1) := by
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ _ := one_add_mul_sub_le_pow (by linarith only [h]) n

/-- A uniform bound for the quadratic factor in the Poisson error. -/
theorem quadratic_exp_bound (z : ℝ) (hz : 0 ≤ z) : z ^ 2 ≤ (16 / 25) * exp z := by
  have h : z / 2 ≤ exp (z / 2 - 1) := by linarith [add_one_le_exp (z / 2 - 1)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos 1).le
  rw [← exp_add, sub_add_cancel] at h'
  have h'' : z / 2 * (5 / 2) ≤ exp (z / 2) := by
    apply le_trans _ h'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
  have hs := pow_le_pow_left₀ (by positivity) h'' 2
  rw [sq (exp _), ← exp_add, add_halves] at hs
  linarith only [hs]

theorem poisson_absolute (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |exp (-(n * p)) - (1 - p) ^ n| ≤ (16 / 25) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := exp_pos (n * p)
  obtain ⟨hl, hu⟩ := binomial_envelope n p hp hp'
  have h : (1 - p) ^ n ≤ exp (-(n * p)) := by
    rw [exp_neg, ← one_div, le_div_iff₀ he, mul_comm]
    exact hu
  rw [abs_of_nonneg (sub_nonneg.mpr h), exp_neg, ← one_div, le_div_iff₀ hn']
  apply (mul_le_mul_iff_right₀ he).mp
  have h₁ : 1 - exp (n * p) * (1 - p) ^ n ≤ n * p ^ 2 := by
    linarith only [hl, mul_le_mul_of_nonneg_left hp' (show 0 ≤ (n : ℝ) * p ^ 2 by positivity)]
  calc
    _ = (1 - exp (n * p) * (1 - p) ^ n) * n := by field_simp
    _ ≤ n * p ^ 2 * n := mul_le_mul_of_nonneg_right h₁ hn'.le
    _ = (n * p) ^ 2 := by ring
    _ ≤ _ := by rw [mul_comm (exp _)]; exact quadratic_exp_bound _ (by positivity)

/-- The rare-failure interval gives simultaneous control of p and n p². -/
theorem rare_bounds (n p : ℝ) (hn : 2 ≤ n) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / (4 * √n)) : p ≤ 1 / 4 ∧ n * p ^ 2 ≤ 1 / 16 := by
  have hn' : 0 < n := by linarith
  have hs : 1 ≤ √n := one_le_sqrt.mpr (by linarith)
  have h : p * (4 * √n) ≤ 1 := (le_div_iff₀ (by positivity)).mp hp'
  constructor
  · nlinarith only [h, mul_le_mul_of_nonneg_left hs hp]
  · have hsq := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, mul_pow, sq_sqrt hn'.le] at hsq
    linarith only [hsq]

theorem poisson_rare (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / (4 * √(n : ℝ))) :
    123 / 128 ≤ exp (n * p) * (1 - p) ^ n ∧ exp (n * p) * (1 - p) ^ n ≤ 1 := by
  obtain ⟨ha, hb⟩ := rare_bounds (n : ℝ) p (by exact_mod_cast hn) hp hp'
  obtain ⟨hl, hu⟩ := binomial_envelope n p hp (by linarith)
  refine ⟨?_, hu⟩
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + p by positivity)
  linarith only [ha, hl, hh]

theorem logit_bounds (n p : ℝ) (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ logit n p ∧ logit n p ≤ 5 * n := by
  have hn' : 0 < n := by linarith
  refine ⟨add_nonneg (mul_nonneg hn'.le hp) (log_nonneg (by linarith)), ?_⟩
  have hh : log 32 = 5 * log 2 := by
    have ht := log_pow 2 5
    norm_num at ht
    exact ht
  unfold logit
  rw [log_mul (by norm_num) hn'.ne', hh]
  linarith only [mul_le_mul_of_nonneg_left hp' hn'.le, hn,
    log_le_sub_one_of_pos hn', log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The LayerNorm attenuation is uniform in the stabilizer after cancellation. -/
theorem attenuation_error (n L : ℝ) (hn : 2 ≤ n) (hl : 0 ≤ L) (hu : L ≤ 5 * n) :
    0 ≤ L - attenuate n L ∧ L - attenuate n L ≤ 1 / (200 * n) := by
  have hn' : 0 < n := by linarith
  let u := L ^ 2 / (128 ^ 2 * n ^ 4)
  have hu' : 0 ≤ u := by unfold u; positivity
  have hs : 1 ≤ √(1 + u) := one_le_sqrt.mpr (by linarith)
  have hs' : 0 < √(1 + u) := by linarith
  have h : √(1 + u) - 1 ≤ u / 2 := by
    nlinarith only [sq_sqrt (show 0 ≤ 1 + u by positivity), sq_nonneg (√(1 + u) - 1)]
  change 0 ≤ L - L / √(1 + u) ∧ L - L / √(1 + u) ≤ _
  refine ⟨sub_nonneg.mpr (div_le_self hl hs), ?_⟩
  calc
    _ = L * (√(1 + u) - 1) / √(1 + u) := by field_simp
    _ ≤ L * (√(1 + u) - 1) := div_le_self (mul_nonneg hl (sub_nonneg.mpr hs)) hs
    _ ≤ L * (u / 2) := mul_le_mul_of_nonneg_left h hl
    _ = L ^ 3 / (2 * 128 ^ 2 * n ^ 4) := by unfold u; ring
    _ ≤ (5 * n) ^ 3 / (2 * 128 ^ 2 * n ^ 4) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hu 3) (by positivity)
    _ ≤ _ := by field_simp; norm_num

/-- An identity for the denominator after rescaling by exp(-L). -/
theorem scaled_denominator (n p : ℝ) (hn : 0 < n) :
    exp (n * p) * head n p =
    1 / (exp (-(n * p)) / (32 * n) +
      exp (attenuate n (logit n p) - logit n p)) := by
  have ha : 0 < 32 * n := by positivity
  have he := exp_pos (n * p)
  have hw := exp_pos (attenuate n (logit n p))
  have hl : exp (logit n p) = exp (n * p) * (32 * n) := by
    rw [logit, exp_add, exp_log ha]
  rw [head, exp_neg, exp_sub, hl]
  field_simp

theorem denominator_bounds (n p : ℝ) (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - 1 / (200 * n) ≤ exp (-(n * p)) / (32 * n) +
      exp (attenuate n (logit n p) - logit n p) ∧
    exp (-(n * p)) / (32 * n) + exp (attenuate n (logit n p) - logit n p) ≤
      1 + 1 / (32 * n) := by
  have hn' : 0 < n := by linarith
  obtain ⟨hl, hu⟩ := logit_bounds n p hn hp hp'
  obtain ⟨ha, hb⟩ := attenuation_error n (logit n p) hn hl hu
  constructor
  · have h : 0 ≤ exp (-(n * p)) / (32 * n) := by positivity
    linarith only [hb, h, add_one_le_exp (attenuate n (logit n p) - logit n p)]
  · have h₁ : exp (-(n * p)) ≤ 1 := exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity)
    have h₂ : exp (attenuate n (logit n p) - logit n p) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith)
    linarith only [h₂, div_le_div_of_nonneg_right h₁ (show 0 ≤ 32 * n by positivity)]

/-- Common multiplicative bound for the two requested intervals. -/
theorem scaled_head_bounds (n p : ℝ) (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - 1 / (32 * n) ≤ exp (n * p) * head n p ∧
    exp (n * p) * head n p ≤ 1 + 1 / (100 * n) := by
  have hn' : 0 < n := by linarith
  let d := exp (-(n * p)) / (32 * n) + exp (attenuate n (logit n p) - logit n p)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hl, hu⟩ := denominator_bounds n p hn hp hp'
  rw [scaled_denominator n p hn']
  change 1 - 1 / (32 * n) ≤ 1 / d ∧ 1 / d ≤ 1 + 1 / (100 * n)
  constructor
  · apply (le_div_iff₀ hd).mpr
    have ha : 0 ≤ 1 - 1 / (32 * n) := by field_simp; linarith
    calc
      _ ≤ (1 - 1 / (32 * n)) * (1 + 1 / (32 * n)) := mul_le_mul_of_nonneg_left hu ha
      _ ≤ _ := by nlinarith only [sq_nonneg (1 / (32 * n))]
  · apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ (1 + 1 / (100 * n)) * (1 - 1 / (200 * n)) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem head_poisson (n p : ℝ) (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |head n p - exp (-(n * p))| ≤ 1 / (32 * n) := by
  have hn' : 0 < n := by linarith
  have he : 1 ≤ exp (n * p) := one_le_exp (by positivity)
  obtain ⟨hl, hu⟩ := scaled_head_bounds n p hn hp hp'
  calc
    _ ≤ exp (n * p) * |head n p - exp (-(n * p))| := le_mul_of_one_le_left (abs_nonneg _) he
    _ = |exp (n * p) * head n p - 1| := by
      rw [← abs_of_pos (exp_pos (n * p)), ← abs_mul, mul_sub, ← exp_add, add_neg_cancel, exp_zero,
        abs_of_pos (exp_pos (n * p))]
    _ ≤ _ := by
      have h : 1 / (100 * n) ≤ 1 / (32 * n) := by field_simp; norm_num
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu, h]⟩

/-- One head attains the global absolute tolerance. -/
theorem absolute_error (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |head n p - (1 - p) ^ n| ≤ 1 / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ |head n p - exp (-(n * p))| + |exp (-(n * p)) - (1 - p) ^ n| := abs_sub_le _ _ _
    _ ≤ 1 / (32 * n) + (16 / 25) / n :=
      add_le_add (head_poisson n p (by exact_mod_cast hn) hp hp') (poisson_absolute n hn p hp hp')
    _ ≤ _ := by field_simp; norm_num

/-- The same head attains the rare-event relative tolerance. -/
theorem relative_error (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / (4 * √(n : ℝ))) : |head n p / (1 - p) ^ n - 1| ≤ 1 / 20 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn'' : 0 < (n : ℝ) := by linarith
  have ha := (rare_bounds n p hn' hp hp').1
  obtain ⟨hl, hu⟩ := scaled_head_bounds n p hn' hp (by linarith)
  obtain ⟨hl', hu'⟩ := poisson_rare n hn p hp hp'
  have hf : 0 < exp (n * p) * (1 - p) ^ n := by linarith only [hl']
  have hh : |head n p / (1 - p) ^ n - 1| =
      |(exp (n * p) * head n p) / (exp (n * p) * (1 - p) ^ n) - 1| := by
    rw [mul_div_mul_left _ _ (exp_pos _).ne']
  rw [hh, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hf, div_le_iff₀ hf]
  have hs : 1 / (32 * (n : ℝ)) ≤ 1 / 64 := by field_simp; linarith
  constructor
  · linarith only [hl, hu', hs]
  · have ht : 1 / (100 * (n : ℝ)) ≤ 1 / 200 := by field_simp; linarith
    linarith only [hu, hl', ht]

/-! ## A width-four pre-normalized two-token block with scalar head

The feedforward branch is zero. The first row is read after the residual update.
All projections below are real scalar products. Coordinates are indexed from zero.
-/

abbrev Token := Fin 4 → ℝ

def dot (x y : Token) : ℝ := ∑ i, x i * y i

def mean (x : Token) : ℝ := (∑ i, x i) / 4

def variance (x : Token) : ℝ := (∑ i, (x i - mean x) ^ 2) / 4

def normalize (η : ℝ) (x : Token) : Token := fun i =>
  (x i - mean x) / √(η + variance x)

structure Weights where
  slope : Token
  offset : Token
  anchor : Token
  query : Token
  key : Token
  value : Token
  write : Token
  read : Token

def nnz (x : Token) : ℕ := ∑ i, if x i = 0 then 0 else 1

def parameterCount (w : Weights) : ℕ :=
  nnz w.slope + nnz w.offset + nnz w.anchor + nnz w.query +
  nnz w.key + nnz w.value + nnz w.write + nnz w.read

def firstToken (w : Weights) (p : ℝ) : Token := fun i =>
  w.slope i * p + w.offset i

def attention (η : ℝ) (w : Weights) (p : ℝ) : ℝ :=
  let x := normalize η (firstToken w p)
  let y := normalize η w.anchor
  let u := exp (dot w.query x * dot w.key x)
  let v := exp (dot w.query x * dot w.key y)
  (u * dot w.value x + v * dot w.value y) / (u + v)

def block (η : ℝ) (w : Weights) (p : ℝ) : ℝ :=
  dot w.read (fun i => firstToken w p i + w.write i * attention η w p)

def weights (η δ a b q c : ℝ) : Weights where
  slope := ![δ * a, -(δ * a), 0, 0]
  offset := ![δ * b, -(δ * b), 0, 0]
  anchor := ![0, 0, 1, -1]
  query := ![q * √η / δ, 0, 0, 0]
  key := ![0, 0, √(η + 1 / 2), 0]
  value := ![0, 0, √(η + 1 / 2), 0]
  write := ![0, 0, 1, 0]
  read := ![0, 0, c, 0]

theorem count_weights (η δ a b q c : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0) :
    parameterCount (weights η δ a b q c) = if b = 0 then 9 else 11 := by
  have hs := (sqrt_pos_of_pos hη).ne'
  have hs' := (sqrt_pos_of_pos (show 0 < η + (2:ℝ)⁻¹ by positivity)).ne'
  by_cases hb : b = 0 <;>
    simp [weights, parameterCount, nnz, Fin.sum_univ_four, hδ.ne', ha, hb, hc, hq, hs, hs']

theorem token_mean (η δ a b q c p : ℝ) :
    mean (firstToken (weights η δ a b q c) p) = 0 := by
  simp [mean, firstToken, weights, Fin.sum_univ_four]
  ring

theorem token_variance (η δ a b q c p : ℝ) :
    variance (firstToken (weights η δ a b q c) p) = δ ^ 2 * (a * p + b) ^ 2 / 2 := by
  simp only [variance, token_mean, sub_zero, Fin.sum_univ_four]
  simp [firstToken, weights]
  ring

theorem anchor_variance (η δ a b q c : ℝ) :
    variance (weights η δ a b q c).anchor = 1 / 2 := by
  simp [variance, mean, Fin.sum_univ_four, weights]
  norm_num

theorem token_query (η δ a b q c p : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    dot (weights η δ a b q c).query (normalize η (firstToken (weights η δ a b q c) p)) =
      q * ((a * p + b) / √(1 + δ ^ 2 * (a * p + b) ^ 2 / (2 * η))) := by
  have h : η + δ ^ 2 * (a * p + b) ^ 2 / 2 =
      η * (1 + δ ^ 2 * (a * p + b) ^ 2 / (2 * η)) := by field_simp
  simp only [dot, Fin.sum_univ_four, normalize, token_mean, sub_zero, token_variance,
    h, sqrt_mul hη.le]
  simp [firstToken, weights]
  field_simp

theorem token_key (η δ a b q c p : ℝ) :
    dot (weights η δ a b q c).key (normalize η (firstToken (weights η δ a b q c) p)) = 0 := by
  simp only [dot, Fin.sum_univ_four, normalize, token_mean, sub_zero]
  simp [firstToken, weights]

theorem anchor_key (η δ a b q c : ℝ) (hη : 0 < η) :
    dot (weights η δ a b q c).key (normalize η (weights η δ a b q c).anchor) = 1 := by
  simp only [dot, Fin.sum_univ_four, normalize, anchor_variance]
  have hs := (sqrt_pos_of_pos (show 0 < η + (2:ℝ)⁻¹ by positivity)).ne'
  simp [mean, Fin.sum_univ_four, weights, hs]

theorem attention_eq (η δ a b q c p : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    attention η (weights η δ a b q c) p =
      (1 + exp (-(q * ((a * p + b) / √(1 + δ ^ 2 * (a * p + b) ^ 2 / (2 * η))))))⁻¹ := by
  have hv : (weights η δ a b q c).value = (weights η δ a b q c).key := rfl
  simp only [attention, hv, token_key, anchor_key η δ a b q c hη, token_query η δ a b q c p hη hδ,
    mul_zero, mul_one, exp_zero, zero_add]
  rw [exp_neg]
  field_simp
  ring

theorem block_eq (η δ a b q c p : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    block η (weights η δ a b q c) p =
      c * (1 + exp (-(q * ((a * p + b) / √(1 + δ ^ 2 * (a * p + b) ^ 2 / (2 * η))))))⁻¹ := by
  simp only [block, dot, Fin.sum_univ_four, attention_eq η δ a b q c p hη hδ]
  simp [firstToken, weights]

def powerWeights (η n : ℝ) : Weights :=
  weights η (√(2 * η) / (128 * n ^ 2)) n (log (32 * n)) (-1) (32 * n)

theorem power_parameters (η n : ℝ) (hη : 0 < η) (hn : 2 ≤ n) :
    parameterCount (powerWeights η n) = 11 := by
  have hn' : 0 < n := by linarith
  have hb := (log_pos (show 1 < 32 * n by linarith)).ne'
  rw [powerWeights, count_weights _ _ _ _ _ _ hη (by positivity) hn'.ne'
    (by norm_num) (by positivity), if_neg hb]

theorem power_formula (η n p : ℝ) (hη : 0 < η) (hn : 2 ≤ n) :
    block η (powerWeights η n) p = head n p := by
  have hn' : 0 < n := by linarith
  have h :
      (√(2 * η) / (128 * n ^ 2)) ^ 2 * (n * p + log (32 * n)) ^ 2 / (2 * η) =
        (n * p + log (32 * n)) ^ 2 / (128 ^ 2 * n ^ 4) := by
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  rw [powerWeights, block_eq _ _ _ _ _ _ _ hη (by positivity), h,
      neg_one_mul, neg_neg, head, attenuate, logit, div_eq_mul_inv (32 * n)]

/-- Theorem on binomial zero probability, part 1. The same eleven entries
work on both intervals, for every fixed positive stabilizer. -/
theorem two_token_power (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) :
    parameterCount (powerWeights η n) = 11 ∧
    (∀ p : ℝ, block η (powerWeights η n) p = head n p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / (4 * √(n : ℝ))),
      |block η (powerWeights η n) p / (1 - p) ^ n - 1| ≤ 1 / 20) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      |block η (powerWeights η n) p - (1 - p) ^ n| ≤ 1 / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨power_parameters η n hη hn', fun p => power_formula η n p hη hn', ?_, ?_⟩
  · intro p hp
    rw [power_formula η n p hη hn']
    exact relative_error n hn p hp.1 hp.2
  · intro p hp
    rw [power_formula η n p hη hn']
    exact absolute_error n hn p hp.1 hp.2

def posteriorWeights (η ε : ℝ) : Weights :=
  weights η (4 * √(η * ε)) 1 0 1 1

theorem posterior_parameters (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    parameterCount (posteriorWeights η ε) = 9 := by
  rw [posteriorWeights, count_weights _ _ _ _ _ _ hη (by positivity)
    one_ne_zero one_ne_zero one_ne_zero, if_pos rfl]

theorem posterior_formula (η ε t : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    block η (posteriorWeights η ε) t =
      (1 + exp (-(t / √(1 + (4 * √(η * ε)) ^ 2 * t ^ 2 / (2 * η)))))⁻¹ := by
  rw [posteriorWeights, block_eq _ _ _ _ _ _ _ hη (by positivity)]
  simp only [one_mul, add_zero]

end Separation.Head
