import Mathlib.Tactic.GCongr
import Separation.Head
import Separation.Graph
import Separation.Power
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The scalar Gaussian posterior and the two-token block. The determinant
proof uses finite differences and falling factorials to triangularize the
original sample matrix in the basis of ordinary powers of the sample index.
-/

noncomputable section
namespace Separation.Posterior

open Real Finset

def posterior (t : ℝ) : ℝ :=
  exp (-(t - 1/2)^2 / 2) / (exp (-(t - 1/2)^2 / 2) + exp (-(t + 1/2)^2 / 2))

def logistic (t : ℝ) : ℝ := (1 + exp (-t))⁻¹

theorem posterior_eq_logistic (t : ℝ) : posterior t = logistic t := by
  have he : exp (-(t + 1/2)^2 / 2) = exp (-(t - 1/2)^2 / 2) * exp (-t) := by
    rw [← exp_add]; congr 1; ring
  unfold posterior logistic
  rw [he]
  field_simp

theorem logistic_lipschitz (x y : ℝ) :
    |logistic y - logistic x| ≤ (1 / 4 : ℝ) * |y - x| := by
  let D (u : ℝ) := exp (-u) / (1 + exp (-u))^2
  have hd (u : ℝ) : HasDerivAt logistic (D u) u := by
    have h := (((hasDerivAt_id' u).neg.exp.const_add 1).inv
      (by change (1 : ℝ) + exp (-u) ≠ 0; positivity))
    change HasDerivAt logistic (-(exp (-u) * -1) / (1 + exp (-u)) ^ 2) u at h
    simpa only [mul_neg, mul_one, neg_neg] using h
  have hb (u : ℝ) (_ : u ∈ Set.univ) : ‖D u‖ ≤ (1/4:ℝ) := by
    unfold D
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (exp (-u) - 1)]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt) hb (convex_univ) (Set.mem_univ x) (Set.mem_univ y)

/-- Readout for input tokens (δt,−δt,0,0) and (0,0,1,−1), with δ=4√(ηε). -/
def readout (η ε t : ℝ) : ℝ :=
  logistic (t / √(1 + (4 * √(η * ε))^2 * t^2 / (2 * η)))

theorem readout_error {η ε t : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |readout η ε t - posterior t| ≤ ε := by
  have hsq : (4 * √(η * ε))^2 * t^2 / (2 * η) = 8 * ε * t^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rcases ht with ⟨h0,h1⟩
  rw [posterior_eq_logistic, readout, hsq]
  apply (logistic_lipschitz _ _).trans
  let r := √(1 + 8 * ε * t ^ 2)
  have hr : r ^ 2 = 1 + 8 * ε * t ^ 2 := Real.sq_sqrt (by positivity)
  have h1r : 1 ≤ r := by
    have : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [show 0 ≤ 8 * ε * t ^ 2 by positivity]
  have h2r : r ≤ 1 + 4 * ε := by
    have hh := mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) hε.le
    nlinarith [sq_nonneg ε]
  have hr0 : 0 < r := by linarith
  have hrt : t / r ≤ t := by rw [div_le_iff₀ hr0]; nlinarith
  have hh : t - t/r ≤ 4 * ε := by
    rw [sub_le_comm, le_div_iff₀ hr0]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1r) (sub_nonneg.mpr h1)]
  change 1/4 * |t / r - t| ≤ ε
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrt)]
  linarith

private theorem exp_one_bound : exp 1 ≤ 11/4 := by
  have h := exp_bound_div_one_sub_of_interval (x := 1/64) (by norm_num) (by norm_num)
  have hp := pow_le_pow_left₀ (exp_pos _).le h 64
  have hmul : (1 : ℝ) = (↑(64:ℕ) : ℝ) * (1/64) := by norm_num
  calc
    _ = exp (1 / 64) ^ 64 := by rw [← exp_nat_mul, ← hmul]
    _ ≤ _ := hp.trans (by norm_num)

theorem odds_error {ε t g : ℝ} (ht : t ≤ 1) (hε : ε ≤ 1/10)
    (hg : |g - posterior t| ≤ ε) : 0 < 1 - g ∧ |g / (1 - g) - exp t| ≤ 24 * ε := by
  have he : exp t ≤ 11/4 := (exp_le_exp.mpr ht).trans exp_one_bound
  have he0 := exp_pos t
  have hL : posterior t = exp t / (1 + exp t) := by
    rw [posterior_eq_logistic, logistic, exp_neg]
    field_simp
    ring
  rw [hL] at hg
  have hε0 := (abs_nonneg _).trans hg
  have htop : exp t / (1 + exp t) ≤ 11 / 15 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hden : 1/6 ≤ 1 - g := by linarith [(abs_le.mp hg).2]
  have hpos : 0 < 1 - g := by linarith
  refine ⟨hpos, ?_⟩
  have hid : g / (1-g) - exp t = (g - exp t / (1 + exp t)) * (1 + exp t) / (1 - g) := by
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + exp t),
    abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ ≤ ε * (1 + exp t) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ _ := by nlinarith

/- The row with index k applies the first k shift polynomials
   (E - z_j) to a sequence, followed by evaluation at zero. -/
private def transform (z : ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | k+1, f, i => transform z k (fun j => f (j+1) - z k * f j) i

private theorem transform_comm (z : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    transform z k (fun j => f (j+1) - c * f j) i =
      transform z k f (i+1) - c * transform z k f i := by
  induction k generalizing f with
  | zero => rfl
  | succ l hl =>
    rw [transform, transform, transform]
    convert hl (fun j => f (j+1) - z l * f j) using 2
    funext j
    ring

private theorem transform_succ (z : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    transform z (k+1) f i = transform z k f (i+1) - z k * transform z k f i :=
  transform_comm z k f (z k) i

private theorem transform_linear {M : ℕ} (z : ℕ → ℝ) (k : ℕ)
    (f : Fin M → ℕ → ℝ) (c : Fin M → ℝ) (i : ℕ) :
    transform z k (fun j => ∑ l, f l j * c l) i = ∑ l, transform z k (f l) i * c l := by
  induction k generalizing i with
  | zero => simp [transform]
  | succ k h =>
    rw [transform_succ, h, h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [transform_succ]
    ring

private theorem transform_scale (z : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    transform z k (fun j => c * f j) i = c * transform z k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k h =>
    rw [transform_succ, h, h, transform_succ]
    ring

private theorem transform_leading (z : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) (i : ℕ)
    (hf : ∀ j, i ≤ j → j < i+k → f j = 0) : transform z k f i = f (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [transform_succ, ih (i+1) (by intro j a b; exact hf j (by omega) (by omega)),
      ih i (by intro j a b; exact hf j a (by omega)), hf (i+k) (by omega) (by omega)]
    rw [show i+1+k = i+k.succ by omega, mul_zero, sub_zero]

private theorem transform_congr (z : ℕ → ℝ) (k : ℕ) (f g : ℕ → ℝ) (i : ℕ)
    (hf : ∀ j, j ≤ i+k → f j = g j) : transform z k f i = transform z k g i := by
  induction k generalizing i with
  | zero => exact hf _ (by omega)
  | succ k ih =>
    rw [transform_succ, transform_succ, ih (i+1) (by intro j a; exact hf _ (by omega)),
      ih i (by intro j a; exact hf _ (by omega))]

private def triangular (M : ℕ) (z : ℕ → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of (fun k j => transform z k (fun i => if j.val = i then 1 else 0) 0)

private theorem triangular_mul {M : ℕ} (z : ℕ → ℝ) (f : ℕ → ℝ) (k : Fin M) :
    ∑ j : Fin M, triangular M z k j * f j.val = transform z k f 0 := by
  unfold triangular
  simp only [Matrix.of_apply]
  rw [← transform_linear z k (fun (l : Fin M) (i : ℕ) => if l.val = i then 1 else 0)
    (fun j => f j.val)]
  apply transform_congr
  intro j hj
  let i : Fin M := ⟨j, by omega⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro b _ hbi
    rw [if_neg (show b.val ≠ j from fun he => hbi (Fin.ext he)), zero_mul])]
  simp [i]

private theorem triangular_det {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (hA : ∀ i j, j < i → A i j = 0) : A.det = ∏ i, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  intro σ _ hσ
  have h : ∃ i, i < σ i := by
    by_contra! hle
    have hlt : ∃ i, σ i < i := by
      by_contra! hge
      apply hσ
      ext i
      exact le_antisymm (hle i) (hge i)
    have hsum := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => (σ i).val)
      (g := fun i => i.val) (by intro i _; exact hle i)
      (by obtain ⟨i, hi⟩ := hlt; exact ⟨i, Finset.mem_univ _, hi⟩)
    exact (ne_of_lt hsum) (Equiv.sum_comp σ Fin.val)
  obtain ⟨i, hi⟩ := h
  rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) (hA (σ i) i hi), smul_zero]

private theorem triangular_det_one (M : ℕ) (z : ℕ → ℝ) :
    (triangular M z).det = 1 := by
  rw [← Matrix.det_transpose, triangular_det]
  · apply Finset.prod_eq_one
    intro k _
    change transform z k (fun i => if k.val = i then 1 else 0) 0 = 1
    rw [transform_leading z k _ 0 (by
      intro j hj hk; exact if_neg (by omega))]
    simp
  · intro i j hji
    change transform z j (fun l => if i.val = l then 1 else 0) 0 = 0
    rw [transform_leading z j _ 0 (by
      intro k hk hj; exact if_neg (by omega))]
    exact if_neg (by omega)

private def col (x : ℝ) (a i : ℕ) : ℝ := ↑(i.choose a) * x^i

private theorem col_diff (x : ℝ) (a : ℕ) :
    (fun i => col x (a+1) (i+1) - x * col x (a+1) i) =
      fun i => x * col x a i := by
  funext i
  simp only [col, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

private theorem transform_geom (z : ℕ → ℝ) (x : ℝ) (k i : ℕ) :
    transform z k (col x 0) i = (∏ j ∈ range k, (x - z j)) * x ^ i := by
  induction k generalizing i with
  | zero => simp [transform,col]
  | succ k ih =>
    rw [transform_succ, ih, ih, prod_range_succ, pow_succ]
    ring

private theorem transform_diag (m : ℕ) (hm : 0 < m) (w : ℕ → ℝ) (b a i : ℕ)
    (ha : a < m) :
    transform (fun j => w (j/m)) (m*b + a) (col (w b) a) i =
      (w b)^a * (∏ j ∈ range (m*b), (w b - w (j/m))) * (w b)^i := by
  induction a with
  | zero => simp [transform_geom]
  | succ a ih =>
    rw [Nat.add_succ, transform, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : a < m),
      Nat.add_zero b, col_diff, transform_scale _ _ (col (w b) a), ih (by omega), pow_succ]
    ring

private theorem transform_below (m : ℕ) (hm : 0 < m) (w : ℕ → ℝ) (b a k i : ℕ)
    (ha : a < m) (hk : m*b + a < k) :
    transform (fun j => w (j/m)) k (col (w b) a) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [transform_succ]
    by_cases h : m*b + a < k
    · rw [ih (i+1) h, ih i h]
      ring
    · have heq : k = m*b + a := by omega
      subst k
      rw [transform_diag m hm w b a (i+1) ha, transform_diag m hm w b a i ha,
        Nat.mul_add_div hm, Nat.div_eq_of_lt ha, Nat.add_zero b, pow_succ (w b) i]
      exact sub_eq_zero.mpr (by ac_rfl)

def sample (M i : ℕ) : ℝ := (i:ℝ)/M

theorem sample_mem {M : ℕ} (i : Fin M) : sample M i ∈ Set.Icc (0:ℝ) 1 := by
  have h : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  constructor
  · unfold sample; positivity
  · rw [sample, div_le_iff₀ h, one_mul]
    exact_mod_cast i.isLt.le

private theorem exp_spacing {M a b : ℕ} (hM : 0 < M) (hab : a < b) :
    (1:ℝ)/M ≤ exp (sample M b) - exp (sample M a) := by
  have h : sample M a + 1/M ≤ sample M b := by
    rw [sample, sample, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  have hs : 1 ≤ exp (sample M a) := Real.one_le_exp (by unfold sample; positivity)
  have ht := Real.add_one_le_exp (1/M)
  have hw := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at hw
  have hp := mul_le_mul_of_nonneg_left ht (Real.exp_pos (sample M a)).le
  have hq := mul_le_mul_of_nonneg_right hs (show 0 ≤ (1:ℝ)/M by positivity)
  linarith

/- Recover the original monomial determinant in the manuscript. -/
private theorem transform_add (z : ℕ → ℝ) (k : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    transform z k (fun j => f j + g j) i = transform z k f i + transform z k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k h =>
    rw [transform_succ, h, h, transform_succ, transform_succ]
    ring

private def weighted (M : ℕ) (x : ℝ) (p a i : ℕ) : ℝ := sample M i ^ p * col x a i

private theorem choose_weight (i a : ℕ) :
    (i:ℝ) * (i.choose a:ℝ) = ((a:ℝ)+1) * ↑(i.choose (a+1)) + a * ↑(i.choose a) := by
  by_cases ha : a ≤ i
  · have hh : (i.choose (a+1):ℝ) * (↑a + 1) = (i.choose a:ℝ) * (↑i - ↑a) := by
      rw [← Nat.cast_sub ha]
      exact_mod_cast Nat.choose_succ_right_eq i a
    linarith
  · simp only [Nat.choose_eq_zero_of_lt (show i < a by omega),
      Nat.choose_eq_zero_of_lt (show i < a+1 by omega), Nat.cast_zero, mul_zero, add_zero]

private theorem weighted_rec (M : ℕ) (x : ℝ) (p a : ℕ) :
    weighted M x (p+1) a = fun i =>
      ((a:ℝ)+1)/M * weighted M x p (a+1) i + (a:ℝ)/M * weighted M x p a i := by
  funext i
  unfold weighted col
  rw [pow_succ]
  unfold sample
  linear_combination ((↑i / ↑M : ℝ) ^ p * x ^ i / (M:ℝ)) * choose_weight i a

private theorem power_to_binomial {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (w : ℕ → ℝ) (b p a k : ℕ) (ha : a + p < m) (hk : m*b+(a+p) ≤ k) :
    transform (fun j => w (j/m)) k (weighted M (w b) p a) 0 =
    ((a+p).factorial:ℝ) / ((a.factorial:ℝ) * M^p) *
    transform (fun j => w (j/m)) k (col (w b) (a+p)) 0 := by
  induction p generalizing a with
  | zero =>
    have h : (a.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    rw [Nat.add_zero, pow_zero, mul_one, div_self h, one_mul]
    have hw : weighted M (w b) 0 a = col (w b) a := by funext i; simp [weighted]
    rw [hw]
  | succ p ih =>
    rw [weighted_rec, transform_add, transform_scale _ _ (weighted M (w b) p (a+1)),
      transform_scale _ _ (weighted M (w b) p a), ih (a+1) (by omega) (by omega),
      ih a (by omega) (by omega), transform_below m hm w b (a+p) k 0 (by omega) (by omega),
      show a+1+p = a+p.succ by omega, Nat.factorial_succ a]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h : (a.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    have hM' : (0:ℝ) < M := by positivity
    simp only [mul_zero, add_zero, pow_succ]
    field_simp

private theorem monomial_transform {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (w : ℕ → ℝ) (b a k : ℕ) (ha : a < m) (hk : m*b+a ≤ k) :
    transform (fun j => w (j/m)) k (fun i => (sample M i)^a * (w b)^i) 0 =
    (a.factorial:ℝ) / M^a *
      transform (fun j => w (j/m)) k (col (w b) a) 0 := by
  have h := power_to_binomial hM hm w b a 0 k (by omega) (by omega)
  have hw : weighted M (w b) a 0 = fun i => (sample M i)^a * (w b)^i := by
    funext i
    simp [weighted,col]
  simpa only [hw, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] using h

/-- The original power-basis sample matrix, indexed by j = mb+a. -/
def sampleMatrix (m : ℕ) (u : Fin (m*m) → ℝ) : Matrix (Fin (m*m)) (Fin (m*m)) ℝ :=
  Matrix.of fun i j => (sample (m*m) i)^(j.val%m) * (u i)^(j.val/m)

/-- Entry j of the diagonal resulting from the shift polynomial transform. -/
def diagonalEntry (m : ℕ) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j%m).factorial:ℝ) / (↑(m*m):ℝ)^(j%m) *
    (z (j/m)^(j%m) * ∏ i ∈ range (m*(j/m)), (z (j/m) - z (i/m)))

theorem monomial_det {m : ℕ} (hm : 0 < m) :
    (sampleMatrix m (fun i => exp (sample (m*m) i))).det =
      ∏ k : Fin (m*m), diagonalEntry m (fun b => exp (sample (m*m) b)) k := by
  let w := fun j => exp (sample (m*m) j)
  let z := fun j => w (j/m)
  let A := triangular (m*m) z * sampleMatrix m (fun i => exp (sample (m*m) i))
  have hM := Nat.mul_pos hm hm
  have HA (i j : Fin (m*m)) (hji : j ≤ i) : A i j =
      ((j.val%m).factorial:ℝ) / (↑(m*m):ℝ)^(j.val%m) *
        transform z i (col (w (j.val/m)) (j.val%m)) 0 := by
    unfold A
    rw [Matrix.mul_apply, ← monomial_transform hM hm w (j.val/m) (j.val%m) i.val
      (Nat.mod_lt _ hm) (by rw [Nat.div_add_mod]; exact hji),
      ← triangular_mul (M:=m*m) _ _ i]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sampleMatrix, Matrix.of_apply, w, sample]
    rw [← exp_nat_mul, ← exp_nat_mul]
    have he : (↑(j.val/m):ℝ) * (↑k.val / ↑(m*m)) = ↑k.val * (↑(j.val/m) / ↑(m*m)) := by ring
    rw [he]
    rfl
  have hA : ∀ i j, j < i → A i j = 0 := by
    intro i j hij
    rw [HA _ _ hij.le, transform_below m hm w (j.val/m) (j.val%m) i 0 (Nat.mod_lt _ hm)
      (by rw [Nat.div_add_mod]; exact hij), mul_zero]
  have hd : A.det = (sampleMatrix m (fun i => exp (sample (m*m) i))).det := by
    unfold A
    rw [Matrix.det_mul, triangular_det_one, one_mul]
  rw [← hd, triangular_det A hA]
  apply Finset.prod_congr rfl
  intro k _
  rw [HA _ _ le_rfl]
  have h := transform_diag m hm w (k.val/m) (k.val%m) 0 (Nat.mod_lt _ hm)
  rw [Nat.div_add_mod, pow_zero, mul_one] at h
  unfold z
  rw [h]
  rfl

/-- The lower bound with exactly the exponent binom(M,2), M=m². -/
theorem sample_det_lower {m : ℕ} (hm : 0 < m) :
    ((1:ℝ)/↑(m*m))^((m*m).choose 2) ≤ (sampleMatrix m (fun i => exp (sample (m*m) i))).det := by
  let M := m*m
  let d : ℝ := 1/M
  let w := fun j => exp (sample M j)
  have hM : 0 < M := Nat.mul_pos hm hm
  have hd : 0 < d := by unfold d; positivity
  have ha : d^(M.choose 2) = ∏ k : Fin (m*m), d^k.val := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id,
      Nat.choose_two_right]
  rw [monomial_det hm, ha]
  apply prod_le_prod (by intros; positivity)
  intro k _
  have hp : 1 ≤ (w (k.val/m))^(k.val%m) :=
    one_le_pow₀ (Real.one_le_exp (by unfold sample; positivity))
  have hw : d^(m*(k.val/m)) ≤ ∏ j ∈ range (m*(k.val/m)), (w (k.val/m) - w (j/m)) := by
    calc
      _ = ∏ _ ∈ range (m*(k.val/m)), d := by rw [prod_const, card_range]
      _ ≤ _ := by
        apply prod_le_prod (by intros; exact hd.le)
        intro j hj
        exact exp_spacing hM (Nat.div_lt_of_lt_mul (mem_range.mp hj))
  have hu : d^(k.val%m) ≤ ((k.val%m).factorial:ℝ) / (↑M:ℝ)^(k.val%m) := by
    unfold d
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.factorial_pos (k.val%m)) (by positivity)
  calc
    d^k.val = d^(k.val%m) * d^(m*(k.val/m)) := by
      rw [← pow_add, Nat.mod_add_div]
    _ ≤ _ := mul_le_mul hu (hw.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ d^(m*(k.val/m))).trans hw) hp))
      (by positivity) (by positivity)

private theorem prod_perturb {M : ℕ} (s : Finset (Fin M)) (f g : Fin M → ℝ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hf : ∀ i, |f i| ≤ R) (hg : ∀ i, |g i| ≤ R) (hd : ∀ i, |f i - g i| ≤ δ * R) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ (s.card:ℝ) * δ * R^s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has, card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
    have hp : |∏ i ∈ s, g i| ≤ R^s.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hg i)
    calc
      _ ≤ _ := abs_sub_le _ (f a * ∏ i ∈ s, g i) _
      _ = |f a| * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| +
          |f a - g a| * |∏ i ∈ s, g i| := by
          rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
      _ ≤ R * ((s.card:ℝ) * δ * R^s.card) + δ * R * R^s.card :=
        add_le_add (mul_le_mul (hf a) ih (abs_nonneg _) hR)
          (mul_le_mul (hd a) hp (abs_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ]; ring

private theorem det_perturb {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (hd : ∀ i j, |A i j - B i j| ≤ δ * R) :
    |A.det - B.det| ≤ (M.factorial:ℝ) * (M * δ * R^M) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin M), ((M:ℝ) * δ * R^M) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← mul_sub, abs_mul]
      have hsign : |((Equiv.Perm.sign σ : ℤ):ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> norm_num
      rw [hsign, one_mul]
      simpa only [card_univ, Fintype.card_fin] using
        prod_perturb Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          hR hδ (fun i => hA _ _) (fun i => hB _ _) (fun i => hd _ _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem entry_bound {m : ℕ} (i j : Fin (m*m))
    (u : Fin (m*m) → ℝ) (hu : |u i| ≤ 4) :
    |sampleMatrix m u i j| ≤ 4^(m-1) := by
  have hj : j.val/m ≤ m-1 := Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul j.isLt)
  rw [sampleMatrix, Matrix.of_apply, abs_mul, abs_pow, abs_pow, abs_of_nonneg (sample_mem i).1]
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (sample_mem i).1 (sample_mem i).2)).trans
  exact (pow_le_pow_left₀ (abs_nonneg _) hu _).trans (pow_le_pow_right₀ (by norm_num) hj)

private theorem entry_error {m : ℕ} (i j : Fin (m*m))
    (u v : Fin (m*m) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hu : |u i| ≤ 4) (hv : |v i| ≤ 4)
    (hd : |u i - v i| ≤ 24 * ε) :
    |sampleMatrix m u i j - sampleMatrix m v i j| ≤ 24 * ε * ↑(m-1) * 4^(m-1) := by
  have hj : j.val/m ≤ m-1 := Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul j.isLt)
  have hh := abs_pow_sub_pow_le (u i) (v i) (j.val/m)
  have hm : 0 ≤ max |u i| |v i| := (abs_nonneg _).trans (le_max_left _ _)
  have hp := (pow_le_pow_left₀ hm (max_le hu hv) (j.val/m - 1)).trans
    (pow_le_pow_right₀ (by norm_num) (le_trans (Nat.sub_le _ _) hj))
  rw [sampleMatrix, sampleMatrix, Matrix.of_apply, Matrix.of_apply,
    ← mul_sub, abs_mul, abs_pow, abs_of_nonneg (sample_mem i).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (sample_mem i).1 (sample_mem i).2)).trans
  apply hh.trans
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul hd (Nat.cast_le.mpr hj) (by positivity) (by positivity)

/-- Perturbation of the determinant after passing to the odds. -/
theorem posterior_det_upper {m : ℕ} (g : Fin (m*m) → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/24)
    (hg : ∀ i, |g i - posterior (sample (m*m) i)| ≤ ε) :
    |(sampleMatrix m (fun i => exp (sample (m*m) i))).det -
      (sampleMatrix m (fun i => g i / (1 - g i))).det| ≤
    (↑(m*m).factorial:ℝ) * (↑(m*m) * (24 * ε * ↑(m-1)) * (4^(m-1))^(m*m)) := by
  have he (i : Fin (m*m)) : |exp (sample (m*m) i)| ≤ 11/4 := by
    rw [abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (sample_mem i).2).trans exp_one_bound
  have hd (i : Fin (m*m)) : |g i / (1 - g i) - exp (sample (m*m) i)| ≤ 24 * ε :=
    (odds_error (sample_mem i).2 (by linarith) (hg i)).2
  have hA (i : Fin (m*m)) : |exp (sample (m*m) i)| ≤ 4 := by linarith [he i]
  have hB (i : Fin (m*m)) : |g i / (1 - g i)| ≤ 4 := by
    have h := abs_sub_le (g i / (1 - g i)) (exp (sample (m*m) i)) 0
    rw [sub_zero, sub_zero] at h
    linarith [he i, hd i]
  apply det_perturb _ _ (by positivity) (by positivity)
  · exact fun i j => entry_bound i j _ (hA i)
  · exact fun i j => entry_bound i j _ (hB i)
  · exact fun i j => entry_error i j _ _ hε (hA i) (hB i) ((abs_sub_comm _ _).le.trans (hd i))

/- Connecting sample singularity to the gate model. -/
open Separation.Graph

private theorem det_zero_of_relation {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    {c : Fin M → ℝ} (hc : c ≠ 0) (hr : ∀ i, ∑ j, c j * A i j = 0) :
    A.det = 0 := by
  have hex : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  obtain ⟨j,hj⟩ := hex
  have h := Matrix.det_updateCol_sum A j c
  have hz : (A.updateCol j (fun k => ∑ i, c i • A k i)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.updateCol_self]
    exact hr i
  rw [hz, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hj

abbrev Domain := Set.Icc (0:ℝ) 1

def node {M : ℕ} (i : Fin M) : Domain := ⟨sample M i, sample_mem i⟩

private theorem det_zero_of_basis {m : ℕ} (g : Domain → ℝ)
    (c : Fin m × Fin m → ℝ) (hc : c ≠ 0)
    (h : ∀ x : Domain, ∑ ij, c ij * (x.val ^ ij.1.val * g x ^ ij.2.val) = 0) :
    (sampleMatrix m (fun i => g (node i))).det = 0 := by
  let e : Fin (m*m) ≃ Fin m × Fin m := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  apply det_zero_of_relation _ (c := fun j => c (e j))
  · intro hce
    apply hc
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hce j
  · intro i
    rw [← h (node i)]
    apply Fintype.sum_equiv e
    intro j
    rfl

private theorem append_odds {α : Type} {t g : α → ℝ} {B s : ℕ} {S : Set (α → ℝ)}
    (hc : Circuit t B s S) (hg : Degree S 1 g) (hden : ∀ x, 0 < 1 - g x) :
    ∃ S', Circuit t B (s+1) S' ∧ Degree S' 1 (fun x => g x / (1 - g x)) := by
  let r := fun x => (1 - g x)⁻¹
  have hm : (1-g)*r = 1 := by
    funext x
    exact mul_inv_cancel₀ (hden x).ne'
  have hgate := Gate.reciprocal (B:=B) ((Degree.one 1).sub hg) hm
  refine ⟨insert r S, hc.append hgate, ?_⟩
  have hr : Degree (insert r S) 1 r := Degree.wire (Set.mem_insert _ _)
  have he : (fun x => g x / (1 - g x)) = r - 1 := by
    funext x
    change g x / (1 - g x) = (1 - g x)⁻¹ - 1
    have hh := hden x
    field_simp
    ring
  rw [he]
  exact hr.sub (Degree.one 1)

private theorem circuit_singular {B s D : ℕ} {S : Set (Domain → ℝ)} {g : Domain → ℝ}
    (hB : 2 ≤ B) (hc : Circuit (fun x : Domain => x.val) B s S) (hg : Degree S 1 g)
    (hD : D = 2 * B^(2*(s+1))) (hden : ∀ x, 0 < 1 - g x) :
    (sampleMatrix (D+1) (fun i => g (node i) / (1 - g (node i)))).det = 0 := by
  obtain ⟨S', hc', hg'⟩ := append_odds hc hg hden
  obtain ⟨c,hc0,h⟩ := graph_basis hB hc' hg' hD
    (fun i x => x.val ^ i.val)
    (fun i => (hc'.input_degree.pow i.val).mono (by omega))
  exact det_zero_of_basis (m:=D+1) (fun x => g x / (1 - g x)) c hc0 h

theorem singular_obstruction {m : ℕ} (hm : 0 < m) {g : Domain → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/24)
    (happrox : ∀ t, |g t - posterior t| ≤ ε)
    (hsing : (sampleMatrix m (fun i => g (node i) / (1 - g (node i)))).det = 0) :
    (1/↑(m*m):ℝ)^((m*m).choose 2) ≤
      (↑(m*m).factorial:ℝ) * (↑(m*m) * (24 * ε * ↑(m-1)) * (4^(m-1))^(m*m)) := by
  have h := posterior_det_upper (m:=m) (fun i => g (node i)) hε hsmall
    (fun i => happrox (node i))
  rw [hsing, sub_zero] at h
  exact (sample_det_lower hm).trans ((le_abs_self _).trans h)

/-- An explicit upper bound on the log reciprocal of the tolerance, and strict positivity. -/
private theorem singular_log_bound {M D : ℕ} (hM : 0 < M) (hD : D ≤ M) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h0 : (1/↑M:ℝ)^(M.choose 2) ≤ (↑M.factorial:ℝ) * (↑M * (24 * ε * ↑D) * (4^D)^M)) :
    0 < ε ∧ log (1/ε) ≤ 6 * (M:ℝ)^2 * log (24 * M) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M:ℝ) := by positivity
  have h : (1/↑M:ℝ)^(M*M) ≤ (↑M.factorial:ℝ) * (↑M * (24 * ε * ↑M) * (4^M)^M) := by
    have hc : M.choose 2 ≤ M*M := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    apply (pow_le_pow_of_le_one (by positivity) (div_le_self (by norm_num) hM') hc).trans
    apply h0.trans
    gcongr
    norm_num
  have hpp : 0 < ε := by
    by_contra! he
    rw [le_antisymm he hε] at h
    have hn : 0 < (1/(M:ℝ))^(M*M) := by positivity
    simp only [mul_zero, zero_mul] at h
    exact (not_le.mpr hn) h
  refine ⟨hpp, ?_⟩
  let p : ℝ := 24*M
  have h24 : 24 ≤ p := by unfold p; linarith
  have hp1 : 1 ≤ p := by linarith
  have hmp : (M:ℝ) ≤ p := by unfold p; linarith
  have hf : (M.factorial:ℝ) ≤ p^M := by
    apply le_trans _ (pow_le_pow_left₀ hp.le hmp M)
    exact_mod_cast Nat.factorial_le_pow M
  have h1 : (1:ℝ)/ε ≤ p^(6*(M*M)) := by
    rw [div_le_iff₀ hpp]
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at h
    calc
      _ ≤ _ := h
      _ = (M.factorial:ℝ) * (M * (24 * (M:ℝ)) * 4^(M*M)) * (M:ℝ)^(M*M) * ε := by
        rw [pow_mul]
        ring
      _ ≤ p^M * (p * p * p^(M*M)) * p^(M*M) * ε := by
        apply mul_le_mul_of_nonneg_right _ hpp.le
        apply mul_le_mul _ (pow_le_pow_left₀ hp.le hmp _) (by positivity) (by positivity)
        apply mul_le_mul hf _ (by positivity) (by positivity)
        apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (show 4 ≤ p by linarith) _)
          (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hmp (by positivity)
      _ = p^(M+(2+M*M)+M*M) * ε := by rw [pow_add, pow_add, pow_add p 2, sq]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hpp.le
        exact pow_le_pow_right₀ hp1 (by nlinarith)
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hl
  push_cast at hl
  simpa only [p, sq] using hl

private theorem loglog_bound {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1/24)
    (h : log (1/ε) ≤ 6 * (↑(m*m):ℝ)^2 * log (24 * ↑(m*m))) :
    log (log (1/ε)) ≤ 30 + 6 * log m := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (1:ℝ) < 24 * ↑(m*m) := by
    rw [Nat.cast_mul]; nlinarith
  have hpos := Real.log_pos ((one_lt_div hε).mpr (by linarith : ε < (1:ℝ)))
  have hx := Real.log_pos hm2
  have hl := Real.log_le_log hpos h
  rw [Real.log_mul (by positivity) hx.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hl
  have hb := Real.log_le_self hx.le
  have hh := hl.trans (add_le_add le_rfl hb)
  rw [Real.log_mul (by norm_num) (by positivity), Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at hh
  rw [Nat.cast_ofNat] at hh
  linarith [Real.log_le_self (by norm_num : 0 ≤ (6:ℝ)), Real.log_le_self (by norm_num : 0 ≤ (24:ℝ))]

private theorem size_of_singular {s A : ℕ} (hA : 1 ≤ A) {g : Domain → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/24)
    (happrox : ∀ t, |g t - posterior t| ≤ ε)
    (hsing : (sampleMatrix (2*A^(s+1)+1) (fun i => g (node i) / (1 - g (node i)))).det = 0) :
    0 < ε ∧ log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * log A := by
  have h := singular_obstruction (Nat.succ_pos _) hε hsmall happrox hsing
  have hD : (2*A^(s+1)+1)-1 ≤ (2*A^(s+1)+1)*(2*A^(s+1)+1) := by rw [Nat.add_sub_cancel]; nlinarith
  obtain ⟨hp,hlog⟩ := singular_log_bound (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hD hε h
  have hu := loglog_bound (Nat.succ_pos _) hp hsmall hlog
  have hAp : 0 < A := hA
  have hb : (↑(2*A^(s+1)+1):ℝ) ≤ 3 * (A:ℝ)^(s+1) := by
    exact_mod_cast (show 2*A^(s+1)+1 ≤ 3*A^(s+1) by
      linarith [Nat.one_le_pow (s+1) A hAp])
  have hll := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hll
  push_cast at hll hu
  exact ⟨hp, by linarith [Real.log_le_self (by norm_num : 0 ≤ (3:ℝ))]⟩

/-- For the whole graph, the lower bound includes non-computability at error zero.
The input and output affine maps of the gate model are free. -/
theorem posterior_circuit_lower {B s : ℕ} {S : Set (Domain → ℝ)} {g : Domain → ℝ} {ε : ℝ}
    (hB : 2 ≤ B) (hc : Circuit (fun x : Domain => x.val) B s S) (hg : Degree S 1 g)
    (hsmall : ε ≤ 1/24) (happrox : ∀ t, |g t - posterior t| ≤ ε) :
    0 < ε ∧ log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * log ((B:ℝ)^2) := by
  have hden (t : Domain) := (odds_error t.property.2 (by linarith) (happrox t)).1
  have hz := circuit_singular hB hc hg
    (show 2*(B^2)^(s+1) = 2*B^(2*(s+1)) by rw [pow_mul]) hden
  have hε := (abs_nonneg _).trans (happrox ⟨0, by simp⟩)
  rw [← Nat.cast_pow]
  exact size_of_singular (Nat.one_le_pow _ _ (by omega)) hε hsmall happrox hz

theorem posterior_not_exact {B s : ℕ} {S : Set (Domain → ℝ)}
    (hB : 2 ≤ B) (hc : Circuit (fun x : Domain => x.val) B s S) :
    ¬ Degree S 1 (fun t : Domain => posterior t) := by
  intro hg
  exact lt_irrefl (0:ℝ) (posterior_circuit_lower hB hc hg (by norm_num : (0:ℝ) ≤ 1/24)
    (by simp)).1

/-- A cover by at most 3^s paths, each evaluating at most s gates, also suffices.
The domains of the paths may overlap. -/
theorem posterior_cover_lower {B s : ℕ} {ι : Type} [Fintype ι]
    {g : Domain → ℝ} {ε : ℝ} (hB : 2 ≤ B)
    (U : ι → Set Domain) (hcov : ∀ x, ∃ i, x ∈ U i) (hcard : Fintype.card ι ≤ 3^s)
    (hc : ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => x.val.val) B k S ∧
      Degree S 1 (fun x : U i => g x))
    (hsmall : ε ≤ 1/24) (happrox : ∀ t, |g t - posterior t| ≤ ε) :
    0 < ε ∧ log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * log (3*(B:ℝ)^2) := by
  have hden (t : Domain) := (odds_error t.property.2 (by linarith) (happrox t)).1
  have hc' (i : ι) : ∃ k ≤ s+1, ∃ S, Circuit (fun x : U i => x.val.val) B k S ∧
      Degree S 1 (fun x : U i => g x / (1 - g x)) := by
    obtain ⟨k,hk,S,hi,hg⟩ := hc i
    exact ⟨k+1,by omega,append_odds hi hg (fun x => hden x)⟩
  let D := 2*(3*B^2)^(s+1)
  let t := fun x : Domain => x.val
  have ht : Degree {t} 1 t := Degree.wire (Set.mem_singleton _)
  obtain ⟨c,hc0,h⟩ := graph_basis_paths (s:=s+1) (t:=t)
    (g:=fun x => g x / (1 - g x)) hB (show D = 2*(3*B^2)^(s+1) from rfl)
    U hcov (hcard.trans (Nat.pow_le_pow_right (by decide) (by omega))) hc'
    (fun i x => x.val ^ i.val)
    (fun i => (ht.pow i.val).mono (by omega))
  have hz := det_zero_of_basis (m:=D+1) (fun x => g x / (1 - g x)) c hc0 h
  have hε := (abs_nonneg _).trans (happrox ⟨0, by simp⟩)
  rw [show 3*(B:ℝ)^2 = ↑(3*B^2:ℕ) by norm_cast]
  have hA : 1 ≤ 3*B^2 := by nlinarith
  exact size_of_singular (s:=s) hA hε hsmall happrox hz


/-- The quantitative obstruction for charged ternary tests. -/
theorem posterior_tree_lower {B s : ℕ} {g : Domain → ℝ} {ε : ℝ}
    (hB : 2 ≤ B) (ht : Tree B s {fun x : Domain => x.val} g)
    (hsmall : ε ≤ 1/24) (happrox : ∀ t, |g t - posterior t| ≤ ε) :
    0 < ε ∧ log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * log (3*(B:ℝ)^2) := by
  obtain ⟨U,hcov,hc⟩ := ht.cover
  exact posterior_cover_lower hB U hcov (by simp) hc hsmall happrox

theorem posterior_tree_not_exact {B s : ℕ} (hB : 2 ≤ B) :
    ¬ Tree B s {fun x : Domain => x.val} (fun t : Domain => posterior t) := by
  intro ht
  exact lt_irrefl (0:ℝ) (posterior_tree_lower hB ht (by norm_num : (0:ℝ) ≤ 1/24)
    (by simp)).1

/-- The Gaussian posterior upper bound, including the explicit block and all
nonzero entries of the input map, projections, residual write and readout. -/
theorem two_token_posterior {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    Head.parameterCount (Head.posteriorWeights η ε) = 9 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |Head.block η (Head.posteriorWeights η ε) t - posterior t| ≤ ε := by
  refine ⟨Head.posterior_parameters η ε hη hε, ?_⟩
  intro t ht
  rw [Head.posterior_formula η ε t hη hε]
  exact readout_error hη hε ht

/-- One lower estimate for both the circuit and the covering-set models. -/
theorem posterior_lower {B s : ℕ} {g : Domain → ℝ} {ε : ℝ}
    (hB : 2 ≤ B) (hc : Power.Computes Subtype.val B s g) (hsmall : ε ≤ 1/24)
    (happrox : ∀ t, |g t - posterior t| ≤ ε) :
    0 < ε ∧ log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * log (3*(B:ℝ)^2) := by
  rcases hc with ⟨S,hc,hg⟩|⟨m,hm,U,hcov,hpaths⟩
  · obtain ⟨hε,hcost⟩ := posterior_circuit_lower hB hc hg hsmall happrox
    refine ⟨hε,hcost.trans ?_⟩
    have hb : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by nlinarith)
  · exact posterior_cover_lower hB U hcov (by simpa only [Fintype.card_fin]) hpaths hsmall happrox

/-- The asymptotic lower bound with uniform quantifiers and a positive tolerance
threshold depending only on the gate parameter B. -/
theorem posterior_omega {B : ℕ} (hB : 2 ≤ B) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε ∈ Set.Ioc 0 δ, ∀ (s : ℕ) (g : Domain → ℝ),
      Power.Computes Subtype.val B s g → (∀ t, |g t - posterior t| ≤ ε) →
      c * log (log (1/ε)) ≤ (s:ℝ) := by
  let L := log (3*(B:ℝ)^2)
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 < L := Real.log_pos (by nlinarith)
  refine ⟨1 / (12*L), by positivity, min (1/24) (exp (-exp (96 + 12*L))), by positivity, ?_⟩
  intro ε hε s g hc ha
  obtain ⟨h0,hδ⟩ := hε
  obtain ⟨hsmall,he⟩ := le_min_iff.mp hδ
  obtain ⟨_,hcost⟩ := posterior_lower hB hc hsmall ha
  change log (log (1/ε)) ≤ 48 + 6 * ((s:ℝ)+1) * L at hcost
  have hl := Real.log_le_log h0 he
  rw [Real.log_exp] at hl
  have hu : exp (96 + 12*L) ≤ log (1/ε) := by
    rw [one_div,Real.log_inv]
    linarith only [hl]
  have hv := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp] at hv
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hcost,hv]

end Separation.Posterior
