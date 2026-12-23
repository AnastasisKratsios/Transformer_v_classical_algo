import Separation.Stack

/-!
# A probability floor for the original stack

This module proves the accuracy of the arithmetic construction on page 13.
The approximation target is either the exact binomial power or the actual
fixed-weight Swish stack. We allow a real-valued positive floor. The proof
uses a slightly looser log bound of 1/40, sufficient for the same 5% test.
-/

noncomputable section
namespace Separation.ProbabilityFloor

open Real Separation.Stack

/-- Absolute error below the floor and relative error above it. -/
def Pass (τ g y : ℝ) : Prop := |g - y| ≤ 1 / 20 * max y τ

/-- Reciprocal power, evaluable by repeated squaring when
    `M = 2 ^ k`. -/
def R (M : ℕ) (x : ℝ) : ℝ := ((1 + x / (M : ℝ)) ^ M)⁻¹

/-- Decide which circuit to use once, based only on its size parameters. -/
def approx (n M : ℕ) (p : ℝ) : ℝ :=
  if n ≤ M then (1 - p) ^ n else R M (n * p)

/-- The actual stack has some slack in its 5% approximation guarantee. -/
theorem stack_tight {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    98 / 100 * (1 - p)^n ≤ stack n p ∧ stack n p ≤ 102 / 100 * (1 - p)^n := by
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
  have hs : 0 < stepSize C ∧ stepSize C ≤ 1 / 40000 := by
    have hh : (40000 : ℝ) ≤ C ^ 2 := by nlinarith
    unfold stepSize
    exact ⟨div_pos zero_lt_one (by linarith), div_le_div_of_nonneg_left
      zero_le_one (by norm_num) hh⟩
  have ha : |expApprox C z / exp z - 1| ≤ 1 / 40000 := by
    obtain ⟨h₀, h₁⟩ := hs
    exact (expApprox_relative hC hz).trans (by nlinarith)
  have heu : exp b ≤ 127 / 125 := by
    have h := exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 15 / 1000) (by norm_num)
    exact (exp_le_exp.mpr (abs_le.mp hb).2).trans (by norm_num at h ⊢; linarith)
  have hel : 985 / 1000 ≤ exp b := by linarith [(abs_le.mp hb).1, add_one_le_exp b]
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  have h : 98 / 100 ≤ expApprox C z / exp z * exp b ∧
      expApprox C z / exp z * exp b ≤ 102 / 100 := by
    constructor
    · exact le_trans (by norm_num : (98:ℝ)/100 ≤ 39999/40000 * (985/1000))
        (mul_le_mul (by linarith) hel (by norm_num) (by linarith))
    · exact le_trans (mul_le_mul (by linarith : expApprox C z / exp z ≤ 40001/40000)
        heu (exp_pos _).le (by norm_num)) (by norm_num)
  unfold b at h
  simp only [exp_sub, exp_nat_mul, exp_log (by linarith : 0 < 1 - p),
    ← mul_div_assoc, div_mul_cancel₀ _ (exp_ne_zero _)] at h
  have hpos : 0 < (1 - p)^n := pow_pos (by linarith) _
  exact ⟨(le_div_iff₀ hpos).mp h.1, (div_le_iff₀ hpos).mp h.2⟩

private lemma small_exp {t : ℝ} (ht : t ≤ 1/40) : exp t ≤ 1027/1000 := by
  refine (exp_le_exp.mpr ht).trans ?_
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/40) (by norm_num)
  norm_num at h ⊢
  linarith

private lemma log_tangent {z : ℝ} (hz : 0 < z) :
    1 - z⁻¹ ≤ log z := by
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at hh
  linarith

theorem rational_log {M : ℕ} (hM : 0 < (M : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    -x ≤ log (R M x) ∧ log (R M x) ≤ -x + x^2 / M := by
  let t := x / (M : ℝ)
  have ht : 0 ≤ t := div_nonneg hx hM.le
  have ht' : 0 < 1 + t := by linarith
  have hle : log (1 + t) ≤ t := by linarith [log_le_sub_one_of_pos ht']
  have hge : t - t^2 ≤ log (1 + t) := by
    refine le_trans ?_ (log_tangent ht')
    have h : (1 + t)⁻¹ ≤ 1 - t + t^2 := by
      rw [← one_div, div_le_iff₀ ht']
      nlinarith [pow_nonneg ht 3]
    linarith
  have he : (M:ℝ) * t = x := by unfold t; field_simp
  have he' : (M:ℝ) * t^2 = x^2 / M := by unfold t; field_simp
  unfold R
  rw [log_inv, log_pow]
  change -x ≤ -((M:ℝ)*log (1+t)) ∧ -((M:ℝ)*log (1+t)) ≤ -x + x^2 / M
  constructor
  · linarith [mul_le_mul_of_nonneg_left hle hM.le]
  · linarith [mul_le_mul_of_nonneg_left hge hM.le]

private lemma power_log_lower {n : ℕ} {p : ℝ} (_hp : 0 ≤ p) (hp' : p ≤ 1/10) :
    -(n:ℝ)*p - 3/2 * n * p^2 ≤ log ((1-p)^n) := by
  have hp₀ : 0 < 1-p := by linarith
  have hv : (1-p)⁻¹ ≤ 1+p+3/2*p^2 := by
    rw [← one_div, div_le_iff₀ hp₀]
    nlinarith [mul_le_mul_of_nonneg_right hp' (sq_nonneg p)]
  have hl : -p - 3/2*p^2 ≤ log (1-p) := by linarith [log_tangent hp₀]
  rw [log_pow]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

private lemma power_log_upper {n : ℕ} {p : ℝ} (hp' : p ≤ 1/2) :
    log ((1-p)^n) ≤ -(n:ℝ)*p := by
  have hl : log (1-p) ≤ -p := by
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 1-p)]
  rw [log_pow]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

private lemma pass_near {τ g f y : ℝ} (hf : 0 < f)
    (hl : 98/100*f ≤ y) (hu : y ≤ 102/100*f)
    (hg : f ≤ g) (hg' : g ≤ 1027/1000*f) : Pass τ g y := by
  unfold Pass
  rw [abs_le]
  constructor <;> linarith [le_max_left y τ]

private lemma pass_far {τ g y : ℝ} (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hg' : g ≤ τ/20) (hy' : y ≤ τ/20) : Pass τ g y := by
  unfold Pass
  rw [abs_le]
  constructor <;> linarith [le_max_right y τ]

private lemma rational_pos {M : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 < R M x := by
  unfold R
  positivity

theorem R_antitone {M : ℕ} {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    R M z ≤ R M x := by
  have hz : 0 ≤ z := hx.trans hxz
  unfold R
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity : 0 < (1+x/(M:ℝ))^M)
  gcongr

private lemma near_log {M n : ℕ} {p T : ℝ}
    (hT : 1 ≤ T) (hM : 100*T^2 ≤ M) (hn : (M:ℝ) ≤ n)
    (hp : 0 ≤ p) (hx : (n:ℝ)*p ≤ T) :
    0 ≤ log (R M (n*p)) - log ((1-p)^n) ∧
    log (R M (n*p)) - log ((1-p)^n) ≤ 1/40 := by
  have hm₀ : 0 < (M:ℝ) := by nlinarith
  have hn₀ : 0 < (n:ℝ) := hm₀.trans_le hn
  have hps : p ≤ 1/10 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    nlinarith
  have hxx : ((n:ℝ)*p)^2 ≤ T^2 := by
    gcongr
  have hb : ((n:ℝ)*p)^2 / M ≤ 1/100 := by
    rw [div_le_iff₀ hm₀]
    linarith
  have hc : (n:ℝ)*p^2 ≤ 1/100 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    nlinarith
  have hh := rational_log hm₀ (mul_nonneg hn₀.le hp)
  have hu := power_log_upper (n := n) (by linarith : p ≤ 1/2)
  have hl := power_log_lower (n := n) hp hps
  constructor <;> linarith [hh.1, hh.2]

private lemma pass_of_log {τ f y g : ℝ} (hf : 0 < f) (hg : 0 < g)
    (h : 98/100*f ≤ y ∧ y ≤ 102/100*f)
    (he : 0 ≤ log g - log f ∧ log g - log f ≤ 1/40) : Pass τ g y := by
  have hlo := exp_le_exp.mpr (by linarith [he.1] : log f ≤ log g)
  rw [exp_log hf, exp_log hg] at hlo
  have hhi := small_exp he.2
  rw [exp_sub, exp_log hg, exp_log hf] at hhi
  exact pass_near hf h.1 h.2 hlo ((div_le_iff₀ hf).mp hhi)

private lemma tail_bound {M : ℕ} {T τ : ℝ} (hT : 1 ≤ T) (hM : 100*T^2 ≤ M)
    (ht : exp (-T) ≤ τ/100) : R M T ≤ τ/20 := by
  have hm₀ : 0 < (M:ℝ) := by nlinarith
  have ht₀ : 0 ≤ T := by linarith
  have hl := (rational_log hm₀ ht₀).2
  have hx : T^2 / (M:ℝ) ≤ 1/100 := by
    rw [div_le_iff₀ hm₀]
    linarith
  have h := small_exp (by linarith : log (R M T) - (-T) ≤ 1/40)
  rw [exp_sub, exp_log (rational_pos ht₀)] at h
  linarith [(div_le_iff₀ (exp_pos (-T))).mp h, exp_pos (-T)]

/-- Main two-regime bound. The proof works for any target within 2% of
    the binomial power, even if that target is not monotone. -/
theorem approx_pass {M n : ℕ} {p T τ y : ℝ}
    (hT : 1 ≤ T) (hM : 100*T^2 ≤ M) (ht : exp (-T) ≤ τ/100)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hy : 98/100*(1-p)^n ≤ y ∧ y ≤ 102/100*(1-p)^n) :
    Pass τ (approx n M p) y := by
  have hf : 0 < (1-p)^n := pow_pos (by linarith) _
  unfold approx
  split
  · exact pass_near hf hy.1 hy.2 le_rfl (by linarith)
  next hn =>
    have hmn : (M:ℝ) ≤ n := by exact_mod_cast (le_of_not_ge hn)
    have hx₀ : 0 ≤ (n:ℝ)*p := by positivity
    rcases le_total ((n:ℝ)*p) T with hx | hx
    · exact pass_of_log hf (rational_pos hx₀) hy (near_log hT hM hmn hp hx)
    · have hr : R M (n*p) ≤ τ/20 :=
        (R_antitone (by linarith : 0 ≤ T) hx).trans (tail_bound hT hM ht)
      have hf' := exp_le_exp.mpr (by linarith [power_log_upper (n := n) hp'] :
        log ((1-p)^n) ≤ -T)
      rw [exp_log hf] at hf'
      exact pass_far (rational_pos hx₀).le (by linarith [hy.1]) hr
        (by linarith [hy.2])

/-- Depth parameter for the repeated squarings is chosen off-line. -/
def cutoff (τ : ℝ) : ℝ := log (100 / τ)
def rounds (τ : ℝ) : ℕ := ⌈log (100 * (cutoff τ)^2) / log 2⌉₊

theorem cutoff_spec {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    1 ≤ cutoff τ ∧ exp (-cutoff τ) ≤ τ/100 ∧
    100 * (cutoff τ)^2 ≤ ((2 ^ rounds τ : ℕ) : ℝ) := by
  have hx : (100:ℝ) ≤ 100/τ := (le_div_iff₀ hτ).mpr (by linarith)
  have ht : 1 ≤ cutoff τ := by
    unfold cutoff
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_d9])
  have hc : 0 < 100 * (cutoff τ)^2 := by nlinarith
  refine ⟨ht, ?_, ?_⟩
  · unfold cutoff
    rw [exp_neg, exp_log (by positivity : 0 < 100/τ), inv_div]
  · have h : log (100 * (cutoff τ)^2) / log 2 ≤ (rounds τ : ℝ) :=
      Nat.le_ceil _
    have hh := exp_le_exp.mpr ((div_le_iff₀ (by linarith [log_two_gt_d9] :
      0 < log 2)).mp h)
    rw [exp_log hc, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at hh
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

/-- A logarithmic-length chain of unary squarings. -/
def squares (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => (squares x j)^2

theorem squares_spec (x : ℝ) (j : ℕ) : squares x j = x ^ (2^j : ℕ) := by
  induction j with
  | zero => simp [squares]
  | succ j ih => rw [squares, ih, pow_succ (2:ℕ) j, pow_mul]

/-- A product by a fixed slope, addition of one, squarings and one reciprocal. -/
theorem approx_chain {n j : ℕ} (hn : 2^j < n) (p : ℝ) :
    approx n (2^j) p =
      (squares (1 + ((n:ℝ) / ((2^j : ℕ):ℝ)) * p) j)⁻¹ := by
  rw [approx, if_neg (not_le.mpr hn), R, squares_spec, div_mul_eq_mul_div]

/-- The same circuit works for both the exact target and the concrete Swish stack. -/
theorem uniform_floor {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    Pass τ (approx n (2^rounds τ) p) ((1-p)^n) ∧
    Pass τ (approx n (2^rounds τ) p) (stack n p) := by
  obtain ⟨hT, ht, hM⟩ := cutoff_spec hτ hτ'
  have hf : 0 < (1-p)^n := pow_pos (by linarith) _
  exact ⟨approx_pass hT hM ht hp hp' (by constructor <;> linarith),
    approx_pass hT hM ht hp hp' (stack_tight hn hp hp')⟩


/-! ## Quadratic correction for the binary64 floor -/

private lemma mono_interval {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) t, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f 0 ≤ f t := by
  have hd : ∀ x ∈ Set.Icc (0:ℝ) t, HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    intro x hx
    obtain ⟨d, h₀, h₁⟩ := hf x hx
    rw [h₀.deriv]
    exact ⟨h₀, h₁⟩
  have hm : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).2)
  exact hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private lemma cube_bound {f : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) t, ∃ d, HasDerivAt f d x ∧ 0 ≤ d ∧ d ≤ 3*c*x^2)
    (h0 : f 0 = 0) : 0 ≤ f t ∧ f t ≤ c*t^3 := by
  have hm : f 0 ≤ f t := mono_interval ht (fun x hx => by
    obtain ⟨d, h, hl, _⟩ := hf x hx
    exact ⟨d, h, hl⟩)
  have hu : (fun x => c*x^3 - f x) 0 ≤ (fun x => c*x^3 - f x) t := by
    apply mono_interval (f := fun x => c*x^3 - f x) ht
    intro x hx
    obtain ⟨d, h, _, hu⟩ := hf x hx
    have hd : HasDerivAt (fun x : ℝ => c*x^3) (3*c*x^2) x := by
      convert ((hasDerivAt_id' x).pow 3).const_mul c using 1 ; norm_num ; ring
    exact ⟨_, hd.sub h, sub_nonneg.mpr hu⟩
  simp only [h0, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, sub_self] at hu
  exact ⟨h0 ▸ hm, sub_nonneg.mp hu⟩

private theorem power_cubic {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    0 ≤ -p - p^2/2 - log (1-p) ∧ -p - p^2/2 - log (1-p) ≤ 1*p^3 := by
  apply cube_bound (f := fun x => -x - x^2/2 - log (1-x)) hp
  · intro x hx
    have hx' := hx.2.trans hp'
    have h₀ : 0 < 1-x := by linarith
    have h := hasDerivAt_id' x
    have hd : HasDerivAt (fun x : ℝ => -x - x^2/2 - log (1-x))
        (x^2/(1-x)) x := by
      convert (h.neg.sub ((h.pow 2).div_const 2)).sub ((h.const_sub 1).log h₀.ne') using 1
      norm_num
      field_simp
      ring
    refine ⟨_, hd, by positivity, ?_⟩
    rw [div_le_iff₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  · simp

private theorem quadratic_cubic {t a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (ha : 1/2 ≤ a) (ha' : a ≤ 51/100) :
    0 ≤ t+(a-1/2)*t^2-log (1+t+a*t^2) ∧
    t+(a-1/2)*t^2-log (1+t+a*t^2) ≤ (1/5)*t^3 := by
  apply cube_bound (f := fun x => x+(a-1/2)*x^2-log (1+x+a*x^2)) ht
  · intro x hx
    have hx₀ := hx.1
    have hx' := hx.2.trans ht'
    have ha₀ : 0 ≤ a := by linarith
    have h₀ : 0 < 1+x+a*x^2 := by positivity
    have h := hasDerivAt_id' x
    have hd : HasDerivAt (fun x : ℝ => x+(a-1/2)*x^2-log (1+x+a*x^2))
        ((3*a-1+a*(2*a-1)*x)*x^2 / (1+x+a*x^2)) x := by
      convert (h.add ((h.pow 2).const_mul (a-1/2))).sub
        (((h.const_add 1).add ((h.pow 2).const_mul a)).log h₀.ne') using 1
      norm_num
      field_simp
      ring
    have hpos : 0 ≤ 2*a-1 := by linarith
    have hu : a*(2*a-1)*x ≤ (51/100)*(2*(51/100)-1)*(1/32) := by gcongr
    have hl : 0 ≤ 3*a-1 := by linarith
    refine ⟨_, hd, by positivity, ?_⟩
    rw [div_le_iff₀ h₀]
    have h1 : 3*a-1+a*(2*a-1)*x ≤ 3*(1/5)*(1+x+a*x^2) := by
      nlinarith [mul_nonneg ha₀ (sq_nonneg x)]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]
  · simp

/-- Degree-two Horner denominator evaluated with three constant, two product,
    and two sum gates. -/
def base (n : ℕ) (p : ℝ) : ℝ :=
  let c := (n : ℝ)/65536
  let a := (1:ℝ)/2
  1+p*(c+a*c^2*p)

/-- Sixteen unary squares and a reciprocal after the Horner stage. -/
def quad (n : ℕ) (p : ℝ) : ℝ := (squares (base n p) 16)⁻¹

private lemma base_eq (n : ℕ) (p : ℝ) :
    base n p = 1+(n*p/65536) + ((1:ℝ)/2)*(n*p/65536)^2 := by
  unfold base
  ring

private theorem quad_pos (n : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 < quad n p := by
  rw [quad, squares_spec, base_eq]
  positivity

private lemma quad_antitone {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    quad n q ≤ quad n p := by
  rw [quad, quad, squares_spec, squares_spec, base_eq, base_eq]
  have hq := hp.trans hpq
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- Log error for the Horner circuit up to the fixed output cutoff. -/
theorem quad_log {n : ℕ} {p : ℝ} (hn : (268435456:ℝ) ≤ n)
    (hp : 0 ≤ p) (hx : (n:ℝ)*p ≤ 750) :
    0 ≤ log (quad n p) - log ((1-p)^n) ∧
    log (quad n p) - log ((1-p)^n) ≤ 1/40 := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  let t := (n:ℝ)*p/65536
  let a := (1:ℝ)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have htle : t ≤ 750/65536 := by unfold t; linarith
  have ha : 1/2 ≤ a := le_rfl
  have ha' : a ≤ 51/100 := by unfold a; norm_num
  have hp' : p ≤ 1/5000 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    linarith
  obtain ⟨h1, h2⟩ := power_cubic hp (by linarith)
  obtain ⟨h3, h4⟩ := quadratic_cubic ht (by linarith) ha ha'
  have h5 : (n:ℝ)*p^3 ≤ 750*(1/5000:ℝ)^2 := by
    rw [show (n:ℝ)*p^3 = n*p*p^2 by ring]
    gcongr
  have h6 : t^3 ≤ (750/65536:ℝ)^3 := by gcongr
  have h7 : 65536*(t+(a-1/2)*t^2) = (n:ℝ)*p := by
    unfold a t
    ring
  have h8 : (n:ℝ)*p^2 ≤ 1/400 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (n:ℝ)*p) hx]
  have h9 := mul_nonneg hn₀.le (sq_nonneg p)
  rw [quad, squares_spec, log_inv, log_pow, log_pow, base_eq]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^16 = 65536 by norm_num]
  change 0 ≤ -(65536 * log (1+t+a*t^2)) - (n:ℝ)*log (1-p) ∧
    -(65536 * log (1+t+a*t^2)) - (n:ℝ)*log (1-p) ≤ 1/40
  constructor
  · linarith only [h7, h9, h3, mul_nonneg hn₀.le h1]
  · linarith only [h7, h4, h5, h6, h8, mul_le_mul_of_nonneg_left h2 hn₀.le]


/-- The smallest positive subnormal in binary64, used as an exact real.
Nothing here assumes the gates themselves run in floating point. -/
def tau64 : ℝ := ((2:ℝ)^1074)⁻¹

theorem cutoff64 : exp (-750) ≤ tau64 / 100 := by
  have h : 0 < (100:ℝ)*2^1074 := by positivity
  have hh : log (100:ℝ) ≤ 7*log 2 := by
    have hx := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
    rw [log_pow] at hx
    norm_num at hx
    exact hx
  have hb : log ((100:ℝ)*2^1074) ≤ 750 := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have hv := exp_le_exp.mpr hb
  rw [exp_log h] at hv
  rw [exp_neg, tau64, ← one_div, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) (by simpa only [mul_comm] using hv)

/-- Accuracy throughout the interval of the reciprocal Horner circuit. -/
theorem quad_floor {n : ℕ} (hn : (268435456:ℝ) ≤ n)
    {p y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hy : 98/100*(1-p)^n ≤ y ∧ y ≤ 102/100*(1-p)^n) :
    Pass tau64 (quad n p) y := by
  have hf : 0 < (1-p)^n := pow_pos (by linarith) _
  have hn₀ : 0 < (n:ℝ) := by linarith
  rcases le_total ((n:ℝ)*p) 750 with hx | hx
  · exact pass_of_log hf (quad_pos n hp) hy (quad_log hn hp hx)
  · let z := (750:ℝ)/n
    have hz : 0 ≤ z := by unfold z; positivity
    have he : (n:ℝ)*z = 750 := by unfold z; field_simp
    have hzp : z ≤ p := (mul_le_mul_iff_right₀ hn₀).mp (by linarith)
    have h0 := (quad_log hn hz he.le).2
    have h1 := power_log_upper (n := n) (hzp.trans hp')
    have h2 := small_exp (by linarith : log (quad n z) - (-750) ≤ 1/40)
    rw [exp_sub, exp_log (quad_pos n hz)] at h2
    have h3 := exp_le_exp.mpr (by linarith [power_log_upper (n := n) hp'] :
        log ((1-p)^n) ≤ -750)
    rw [exp_log hf] at h3
    apply pass_far (quad_pos n hp).le (by linarith [hy.1])
    · exact (quad_antitone hz hzp).trans
        (by linarith [(div_le_iff₀ (exp_pos (-750))).mp h2, cutoff64])
    · linarith [hy.2, cutoff64]

/-! ## The concrete 25-operation scalar circuit

The syntax gives a formula with one shared scalar input. No computed
subexpression needs to be shared, and every square is a unary gate.
A real constant is the value of a unary constant gate with the input as
its parent. Count this gate once per occurrence.
-/

inductive Formula where
  | input
  | const (x : ℝ)
  | add (a b : Formula)
  | mul (a b : Formula)
  | sq (a : Formula)
  | inv (a : Formula)

def Formula.eval (p : ℝ) : Formula → ℝ
  | .input => p
  | .const c => c
  | .add a b => a.eval p + b.eval p
  | .mul a b => a.eval p * b.eval p
  | .sq a => (a.eval p)^2
  | .inv a => (a.eval p)⁻¹

def Formula.paid : Formula → ℕ
  | .input => 0
  | .const _ => 1
  | .add a b => a.paid + b.paid + 1
  | .mul a b => a.paid + b.paid + 1
  | .sq a => a.paid + 1
  | .inv a => a.paid + 1

def Formula.chain (a : Formula) : ℕ → Formula
  | 0 => a
  | j+1 => .sq (a.chain j)

theorem Formula.chain_cost (a : Formula) (j : ℕ) :
    (a.chain j).paid = a.paid + j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [chain, paid, ih, Nat.add_assoc]

theorem Formula.chain_value (a : Formula) (j : ℕ) (p : ℝ) :
    (a.chain j).eval p = squares (a.eval p) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chain, eval, ih, squares]

open Formula

def horner (n : ℕ) : Formula :=
  let c := (n:ℝ)/65536
  let a := (1:ℝ)/2
  .add (.const 1) (.mul .input (.add (.const c) (.mul (.const (a*c^2)) .input)))

def audit64 (q : ℕ) : Formula :=
  .inv ((horner (2^q)).chain 16)

theorem audit64_cost (q : ℕ) : 1 + (audit64 q).paid = 25 := by
  rw [audit64, paid, chain_cost]
  rfl

theorem horner_denominator_pos (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 < ((horner n).chain 16).eval p := by
  rw [chain_value, squares_spec]
  change 0 < (base n p) ^ (2^16:ℕ)
  rw [base_eq]
  positivity

theorem audit64_pass {q : ℕ} (hq : 28 ≤ q) {p y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hy : 98/100*(1-p)^(2^q:ℕ) ≤ y ∧ y ≤ 102/100*(1-p)^(2^q:ℕ)) :
    Pass tau64 ((audit64 q).eval p) y := by
  have hn : 268435456 ≤ (2^q:ℕ) := by
    exact (show (268435456:ℕ) = 2^28 by norm_num).le.trans (by gcongr; norm_num)
  rw [audit64, eval, chain_value]
  exact quad_floor (by exact_mod_cast hn) hp hp' hy

/-- One explicit formula simultaneously meets both scalar tolerances. -/
theorem audit64_both {q : ℕ} (hq : 28 ≤ q) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    1 + (audit64 q).paid ≤ 25 ∧
    Pass tau64 ((audit64 q).eval p) ((1-p)^(2^q:ℕ)) ∧
    Pass tau64 ((audit64 q).eval p) (stack (2^q) p) := by
  have hf : 0 < (1-p)^(2^q:ℕ) := pow_pos (by linarith) _
  have hn : 2 ≤ (2^q:ℕ) := by
    exact (show (2:ℕ) = 2^1 by norm_num).le.trans (by gcongr <;> omega)
  exact ⟨(audit64_cost q).le, audit64_pass hq hp hp' (by constructor <;> linarith),
    audit64_pass hq hp hp' (stack_tight hn hp hp')⟩


/-- Applying the same formula to each coordinate gives a simultaneous
    coordinatewise guarantee. This counts a separate input wire for each row. -/
theorem audit64_rows {q H : ℕ} (hq : 28 ≤ q) (p : Fin H → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/2) :
    H * (1 + (audit64 q).paid) ≤ 25*H ∧
    ∀ i, Pass tau64 ((audit64 q).eval (p i)) ((1-p i)^(2^q:ℕ)) ∧
      Pass tau64 ((audit64 q).eval (p i)) (stack (2^q) (p i)) := by
  constructor
  · exact (Nat.mul_le_mul_left H (audit64_cost q).le).trans (Nat.mul_comm H 25).le
  · exact fun i => (audit64_both hq (hp i) (hp' i)).2

/-- Original index of Theorem 3.1. -/
theorem audit64_original {L H : ℕ} (hL : 9 ≤ L) (p : Fin H → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/2) :
    let q := 2^(L-2)
    H * (1 + (audit64 q).paid) ≤ 25*H ∧
    ∀ i, Pass tau64 ((audit64 q).eval (p i)) ((1-p i)^(2^q:ℕ)) ∧
      Pass tau64 ((audit64 q).eval (p i)) (stack (2^q) (p i)) := by
  have hq : 28 ≤ (2^(L-2):ℕ) := by
    exact (show (28:ℕ) ≤ 2^7 by norm_num).trans (by gcongr <;> omega)
  exact audit64_rows hq p hp hp'

end Separation.ProbabilityFloor
