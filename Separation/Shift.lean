import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Gaussian mean shift.  The scalar output is written as a quotient of sums.
The variable j always indexes a centre. In a tied row the query is centre i.
-/

noncomputable section
namespace Separation.Shift
open Finset Real

variable {n : ℕ}

def kernel (x z : ℝ) : ℝ := exp (-((x - z)^2) / 2)

def total (x : ℝ) (y : Fin n → ℝ) : ℝ := ∑ k, kernel x (y k)

def numerator (x : ℝ) (y : Fin n → ℝ) : ℝ := ∑ k, kernel x (y k) * y k

def row (x : ℝ) (y : Fin n → ℝ) : ℝ := numerator x y / total x y

def prob (x : ℝ) (y : Fin n → ℝ) (j : Fin n) : ℝ := kernel x (y j) / total x y

theorem kernel_pos (x z : ℝ) : 0 < kernel x z := exp_pos _

theorem total_pos [NeZero n] (x : ℝ) (y : Fin n → ℝ) : 0 < total x y :=
  sum_pos (fun _ _ => kernel_pos _ _) univ_nonempty

theorem prob_pos [NeZero n] (x : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    0 < prob x y j := div_pos (kernel_pos _ _) (total_pos _ _)

theorem sum_prob [NeZero n] (x : ℝ) (y : Fin n → ℝ) : ∑ j, prob x y j = 1 := by
  simp only [prob, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (total_pos x y).ne'

theorem row_eq_sum (x : ℝ) (y : Fin n → ℝ) :
    row x y = ∑ k, prob x y k * y k := by
  unfold row numerator prob
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro k _
  ring

theorem row_bounds [NeZero n] (x : ℝ) (y : Fin n → ℝ) (hy : ∀ k, |y k| < 1/2) :
    |row x y| < 1/2 := by
  rw [row_eq_sum]
  calc
    _ ≤ ∑ k, |prob x y k * y k| := abs_sum_le_sum_abs _ _
    _ < ∑ k, prob x y k * (1/2) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro k _
      rw [abs_mul, abs_of_pos (prob_pos _ _ k)]
      exact mul_lt_mul_of_pos_left (hy k) (prob_pos _ _ k)
    _ = 1/2 := by rw [← sum_mul, sum_prob, one_mul]

theorem factor_pos [NeZero n] {x : ℝ} {y : Fin n → ℝ} (hx : |x| < 1/2)
    (hy : ∀ k, |y k| < 1/2) (j : Fin n) : 0 < 1 + (x-y j) * (y j-row x y) := by
  have a : |x-y j| < 1 := by linarith [abs_sub x (y j), hy j]
  have b : |y j-row x y| < 1 := by
    linarith [abs_sub (y j) (row x y), hy j, row_bounds x y hy]
  have c : |(x-y j)*(y j-row x y)| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left b.le (abs_nonneg _)).trans_lt (by simpa using a)
  linarith [(abs_lt.mp c).1]

def vary {δ : Type} [DecidableEq δ] (y : δ → ℝ) (j : δ) (t : ℝ) (k : δ) : ℝ :=
  if k = j then t else y k

@[simp] theorem vary_self {δ : Type} [DecidableEq δ] (y : δ → ℝ) (j : δ) : vary y j (y j) = y := by
  funext k
  by_cases h : k = j <;> simp [vary, h]

theorem kernel_deriv (x z : ℝ) :
    HasDerivAt (kernel x) (kernel x z * (x-z)) z := by
  have h := (((((hasDerivAt_id' z).const_sub x).fun_pow 2).neg).div_const 2).exp
  convert h using 1
  unfold kernel
  simp only [Pi.neg_apply]
  ring

theorem sum_deriv (f : ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n)
    {d : ℝ} (h : HasDerivAt f d (y j)) :
    HasDerivAt (fun t => ∑ k, f (vary y j t k)) d (y j) := by
  have h' : ∀ k ∈ (univ : Finset (Fin n)), HasDerivAt
      (fun t => f (vary y j t k)) (if k = j then d else 0) (y j) := by
    intro k _
    by_cases e : k = j
    · simpa [vary, e] using h
    · simpa [vary, e] using (hasDerivAt_const (y j) (f (y k)))
  simpa using (HasDerivAt.fun_sum h')

theorem row_deriv [NeZero n] (x : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t => row x (vary y j t))
      (prob x y j * (1+(x-y j)*(y j-row x y))) (y j) := by
  have htot : HasDerivAt (fun t => total x (vary y j t)) (kernel x (y j) * (x-y j))
      (y j) := sum_deriv _ y j (kernel_deriv x (y j))
  have hnum : HasDerivAt (fun t => numerator x (vary y j t))
      (kernel x (y j) * (x-y j) * y j + kernel x (y j) * 1)
      (y j) := sum_deriv (fun z => kernel x z * z) y j
        ((kernel_deriv x (y j)).fun_mul (hasDerivAt_id' (y j)))
  have hdiv := hnum.div htot (by simpa using (total_pos x y).ne')
  convert hdiv using 1
  simp only [vary_self, row, prob]
  have ht := (total_pos x y).ne'
  field_simp
  ring

theorem tied_deriv [NeZero n] (y : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    HasDerivAt (fun t => row (vary y j t i) (vary y j t))
      (prob (y i) y j * (1+(y i-y j)*(y j-row (y i) y))) (y j) := by
  simp only [vary, if_neg hij]
  exact row_deriv _ _ _


/-- Recover one normalized weight by varying its centre, keeping the query fixed. -/
theorem recover_prob [NeZero n] {x : ℝ} {y : Fin n → ℝ} (hx : |x| < 1/2)
    (hy : ∀ k, |y k| < 1/2) (j : Fin n) :
    deriv (fun t => row x (vary y j t)) (y j) /
      (1 + (x-y j)*(y j-row x y)) = prob x y j := by
  rw [(row_deriv x y j).deriv, mul_div_cancel_right₀ _ (factor_pos hx hy j).ne']

theorem ratio [NeZero n] (x : ℝ) (y : Fin n → ℝ) (j b : Fin n) :
    prob x y j / prob x y b = exp (x*(y j-y b)-(y j^2-y b^2)/2) := by
  rw [show x*(y j-y b)-(y j^2-y b^2)/2 = -((x-y j)^2)/2 - -((x-y b)^2)/2 by ring,
    Real.exp_sub]
  change _ = kernel x (y j) / kernel x (y b)
  unfold prob
  have ht := (total_pos x y).ne'
  have hb := (kernel_pos x (y b)).ne'
  field_simp

theorem tied_ratio [NeZero n] (y : Fin n → ℝ) (i j : Fin n) :
    prob (y i) y j / prob (y i) y i = kernel (y i) (y j) := by
  rw [ratio]
  unfold kernel
  congr 1
  ring

/-- Evaluating all ratios to the same pivot suffices, using a constant 1 at that pivot. -/
theorem row_from_ratios [NeZero n] (x : ℝ) (y : Fin n → ℝ) (b : Fin n)
    (r : Fin n → ℝ) (hb : r b = 1)
    (hr : ∀ j, j ≠ b → r j = exp (x*(y j-y b)-(y j^2-y b^2)/2)) :
    row x y = (∑ j, r j * y j) / ∑ j, r j := by
  have he : ∀ j, r j = prob x y j / prob x y b := by
    intro j
    by_cases hj : j = b
    · rw [hj, hb, div_self (prob_pos _ _ _).ne']
    · rw [hr j hj, ratio]
  have htot : ∑ j, r j = 1 / prob x y b := by
    simp only [he, div_eq_mul_inv, ← sum_mul, sum_prob]
  have hsum : ∑ j, r j * y j = row x y / prob x y b := by
    rw [row_eq_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [he]
    ring
  rw [htot, hsum]
  have hp := (prob_pos x y b).ne'
  field_simp

theorem tied_row_from_pairs (y : Fin n → ℝ) (i : Fin n) (w : Fin n → Fin n → ℝ)
    (hdiag : ∀ a, w a a = 1)
    (hsym : ∀ a b, w a b = w b a)
    (h : ∀ a b, a < b → w a b = kernel (y a) (y b)) :
    row (y i) y = (∑ j, w i j * y j) / ∑ j, w i j := by
  have hw : ∀ j, w i j = kernel (y i) (y j) := by
    intro j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h i j hij
    · simp [hij, hdiag, kernel]
    · rw [hsym, h j i hij]
      unfold kernel
      congr 1
      ring
  simp only [hw, row, numerator, total]

/-- The field can be any subfield of the reals containing inputs, outputs and the
specified derivatives at the point. -/
theorem free_ratios_mem [NeZero n] (L : Subfield ℝ) {x : ℝ} {y : Fin n → ℝ}
    (hx : |x| < 1/2) (hy : ∀ k, |y k| < 1/2)
    (mx : x ∈ L) (my : ∀ k, y k ∈ L) (mr : row x y ∈ L)
    (md : ∀ k, deriv (fun t => row x (vary y k t)) (y k) ∈ L) (j b : Fin n) :
    exp (x*(y j-y b)-(y j^2-y b^2)/2) ∈ L := by
  have mp : ∀ k, prob x y k ∈ L := by
    intro k
    rw [← recover_prob hx hy k]
    exact L.div_mem (md k) (L.add_mem L.one_mem
      (L.mul_mem (L.sub_mem mx (my k)) (L.sub_mem (my k) mr)))
  rw [← ratio]
  exact L.div_mem (mp j) (mp b)

/-- The diagonal weight in a tied row is recovered by normalization, so no
derivative with respect to the query is needed. -/
theorem tied_ratios_mem [NeZero n] (L : Subfield ℝ) {y : Fin n → ℝ}
    (hy : ∀ k, |y k| < 1/2) (my : ∀ k, y k ∈ L) (i j : Fin n)
    (mr : row (y i) y ∈ L)
    (md : ∀ k, i ≠ k → deriv (fun t => row (vary y k t i) (vary y k t)) (y k) ∈ L) :
    kernel (y i) (y j) ∈ L := by
  have mp : ∀ k, i ≠ k → prob (y i) y k ∈ L := by
    intro k hik
    rw [← recover_prob (hy i) hy k]
    have hd := md k hik
    simp only [vary, if_neg hik] at hd
    exact L.div_mem hd (L.add_mem L.one_mem
      (L.mul_mem (L.sub_mem (my i) (my k)) (L.sub_mem (my k) mr)))
  have diag : prob (y i) y i ∈ L := by
    have H := sum_erase_add univ (prob (y i) y) (mem_univ i)
    rw [sum_prob] at H
    rw [show prob (y i) y i = 1 - ∑ k ∈ univ.erase i, prob (y i) y k by linarith]
    exact L.sub_mem L.one_mem (L.sum_mem (fun k hk => mp k (mem_erase.mp hk).1.symm))
  rw [← tied_ratio]
  by_cases hij : i = j
  · rw [← hij]
    exact L.div_mem diag diag
  · exact L.div_mem (mp j hij) diag


section Exponentials

open Polynomial
open scoped Topology

/-- Coefficient produced by eliminating `q(t) exp(b t²)` from a sum. -/
def eliminate (a b : ℝ) (p q : ℝ[X]) : ℝ[X] :=
  (q * derivative p - derivative q * p) + C (2*(a-b)) * (X * (q*p))

theorem eliminate_ne_zero {a b : ℝ} {p q : ℝ[X]} (hab : a ≠ b)
    (hp : p ≠ 0) (hq : q ≠ 0) : eliminate a b p q ≠ 0 := by
  have h₁ : (q * derivative p - derivative q * p).natDegree ≤ q.natDegree + p.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left
        ((natDegree_derivative_le p).trans (Nat.sub_le _ _)) _)
    · exact natDegree_mul_le.trans (Nat.add_le_add_right
        ((natDegree_derivative_le q).trans (Nat.sub_le _ _)) _)
  have h₂ : (C (2*(a-b)) * (X * (q*p))).natDegree = q.natDegree + p.natDegree + 1 := by
    rw [natDegree_C_mul (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hab)),
      natDegree_X_mul (mul_ne_zero hq hp), natDegree_mul hq hp]
  unfold eliminate
  apply ne_zero_of_natDegree_gt (n := q.natDegree + p.natDegree)
  rw [natDegree_add_eq_right_of_natDegree_lt (h₁.trans_lt (by rw [h₂]; omega)), h₂]
  omega

theorem exp_poly_deriv (a : ℝ) (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun u => p.eval u * exp (a*u^2))
      (((derivative p).eval t + 2*a*t*p.eval t) * exp (a*t^2)) t := by
  have h := (p.hasDerivAt t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul a).exp)
  convert h using 1
  ring

/-- No nontrivial exponential polynomial of this form vanishes on a nonempty
open subset of the line. The induction uses only differentiation on that subset. -/
theorem exp_poly_independent {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : Function.Injective a) (p : ι → ℝ[X]) (hs : s.Nonempty)
    (hp : ∀ i ∈ s, p i ≠ 0) (U : Set ℝ) (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ∀ t ∈ U, ∑ i ∈ s, (p i).eval t * exp (a i*t^2) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    intro hz
    obtain ⟨j,hj⟩ := hs
    by_cases ht : s.erase j = ∅
    · have he : s = {j} := by rw [← insert_erase hj, ht]; rfl
      obtain ⟨u,v,hlt,hi⟩ := hU.exists_Ioo_subset hne
      apply hp j hj
      apply eq_zero_of_infinite_isRoot
      refine (Set.Ioo_infinite hlt).mono ?_
      intro t hu
      have h := hz t (hi hu)
      rw [he, sum_singleton] at h
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
    · let q := fun i => eliminate (a i) (a j) (p i) (p j)
      apply ih (s.erase j) (erase_ssubset hj) q (nonempty_of_ne_empty ht)
      · intro i hi
        exact eliminate_ne_zero (ha.ne (mem_erase.mp hi).1)
          (hp i (mem_erase.mp hi).2) (hp j hj)
      intro t htu
      have hd := HasDerivAt.fun_sum (u := s) (fun i _ => exp_poly_deriv (a i) (p i) t)
      have heq : (fun u => ∑ i ∈ s, (p i).eval u * exp (a i*u^2)) =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.eventually_of_mem (hU.mem_nhds htu) hz
      have hd0 := hd.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq heq)
      have hj0 : (q j).eval t * exp (a j*t^2) = 0 := by
        simp [q, eliminate, mul_comm]
      conv_lhs => rw [← add_zero (∑ i ∈ s.erase j, (q i).eval t * exp (a i*t^2)), ← hj0,
        sum_erase_add _ _ hj]
      calc
        _ = (p j).eval t * (∑ i ∈ s,
            ((derivative (p i)).eval t + 2*a i*t*(p i).eval t) * exp (a i*t^2)) -
            ((derivative (p j)).eval t + 2*a j*t*(p j).eval t) *
            (∑ i ∈ s, (p i).eval t * exp (a i*t^2)) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          simp only [q, eliminate, eval_add, eval_sub, eval_mul, eval_C, eval_X]
          ring
        _ = 0 := by rw [hd0, hz t htu]; ring

end Exponentials


section Specialization
open Polynomial
variable {ι : Type} [Fintype ι]

def lineFamily (a : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => exp (a i*t^2)

def exponentSum (a : ι → ℝ) (d : ι →₀ ℕ) : ℝ :=
  ∑ i, (d i : ℝ) * a i

variable {R : Type} [CommRing R] [Algebra R ℝ]

theorem eval_line (a : ι → ℝ) (t : ℝ) (p : MvPolynomial (Option ι) R) :
    let q := MvPolynomial.optionEquivRight R ι p
    MvPolynomial.aeval (lineFamily a t) p =
      ∑ d ∈ q.support, ((MvPolynomial.coeff d q).map (algebraMap R ℝ)).eval t *
        exp (exponentSum a d*t^2) := by
  let φ := eval₂RingHom (algebraMap R ℝ) t
  let f := fun i => exp (a i*t^2)
  have h : (MvPolynomial.aeval (lineFamily a t) : MvPolynomial (Option ι) R →ₐ[R] ℝ).toRingHom =
      (MvPolynomial.eval₂Hom φ f).comp
        (MvPolynomial.optionEquivRight R ι).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
    · intro i
      cases i <;> simp [lineFamily, φ, f]
  let q := MvPolynomial.optionEquivRight R ι p
  have he : MvPolynomial.aeval (lineFamily a t) p = MvPolynomial.eval₂ φ f q :=
    DFunLike.congr_fun h p
  rw [he, MvPolynomial.eval₂_eq']
  refine sum_congr rfl fun d _ => ?_
  rw [eval_map]
  congr 1
  rw [exponentSum, sum_mul, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [mul_assoc, Real.exp_nat_mul]

theorem line_nonzero [FaithfulSMul R ℝ] (a : ι → ℝ) (ha : Function.Injective (exponentSum a))
    (p : MvPolynomial (Option ι) R) (hp : p ≠ 0) :
    IsOpen {t | MvPolynomial.aeval (lineFamily a t) p ≠ 0} ∧
    Dense {t | MvPolynomial.aeval (lineFamily a t) p ≠ 0} := by
  let q := MvPolynomial.optionEquivRight R ι p
  let c := fun d => (MvPolynomial.coeff d q).map (algebraMap R ℝ)
  have hq : q ≠ 0 := fun h => hp ((MvPolynomial.optionEquivRight R ι).injective
    (h.trans (map_zero _).symm))
  have hc : ∀ d ∈ q.support, c d ≠ 0 := by
    intro d hd h
    apply MvPolynomial.mem_support_iff.mp hd
    apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R ℝ)
    exact h.trans (Polynomial.map_zero _).symm
  change IsOpen {t | MvPolynomial.aeval (lineFamily a t) p ≠ 0} ∧ _
  simp_rw [eval_line]
  constructor
  · apply isOpen_ne_fun _ continuous_const
    apply continuous_finset_sum
    intro d _
    refine Continuous.mul (continuous_iff_continuousAt.mpr ?_) ?_
    · intro t
      exact ((c d).hasDerivAt t).continuousAt
    · exact (continuous_const.mul (continuous_id.pow 2)).rexp
  · rw [dense_iff_inter_open]
    intro U hU hne
    by_contra hn
    apply exp_poly_independent q.support _ ha c (MvPolynomial.support_nonempty.mpr hq) hc U hU hne
    intro t ht
    exact not_ne_iff.mp fun H => hn ⟨t,ht,H⟩

theorem generic_line (R : Type) [CommRing R] [Algebra R ℝ] [Countable R] [FaithfulSMul R ℝ]
    (a : ι → ℝ) (ha : Function.Injective (exponentSum a)) :
    Dense {t | AlgebraicIndependent R (lineFamily a t)} := by
  haveI : Countable (MvPolynomial (Option ι) R) := by
    change Countable ((Option ι →₀ ℕ) →₀ R)
    infer_instance
  let Z := fun p : {p : MvPolynomial (Option ι) R // p ≠ 0} =>
    {t | MvPolynomial.aeval (lineFamily a t) p.val ≠ 0}
  have h : Dense (⋂ p, Z p) :=
    dense_iInter_of_isOpen (fun p => (line_nonzero a ha _ p.property).1)
      (fun p => (line_nonzero a ha _ p.property).2)
  apply h.mono
  intro t ht
  change AlgebraicIndependent R _
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  exact (Set.mem_iInter.mp ht ⟨p,hn⟩) hp

end Specialization


section Rank
open Cardinal
variable {ι : Type} [Fintype ι] {m : ℕ}

theorem countable_coefficients {C : Set ℝ} (hC : C.Countable) :
    ∃ R : Subring ℝ, Countable R ∧ C ⊆ R := by
  let h := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Subtype.val : C → ℝ)
  haveI : Countable C := hC.to_subtype
  haveI : Countable (MvPolynomial C ℤ) := by
    change Countable ((C →₀ ℕ) →₀ ℤ)
    infer_instance
  refine ⟨h.range, h.rangeRestrict_surjective.countable, ?_⟩
  intro x hx
  exact ⟨MvPolynomial.X ⟨x,hx⟩, MvPolynomial.eval₂Hom_X' _ _ _⟩

def ClosedRoots (L : Subfield ℝ) : Prop :=
  ∀ x : ℝ, ∀ d : ℕ, 0 < d → x^d ∈ L → x ∈ L

/-- Adjoin the line coordinate and the values at the m transcendental gates,
then close under algebraic operations. -/
def valueField (R : Subring ℝ) (t : ℝ) (g : Fin m → ℝ) : Subfield ℝ where
  toSubring := (Subalgebra.algebraicClosure
    (Algebra.adjoin R (Set.range (fun i => Option.elim i t g))) ℝ).toSubring
  inv_mem' := by
    intro z hz
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      ((Subalgebra.mem_algebraicClosure _ _).mp hz).inv

theorem valueField_properties (R : Subring ℝ) (t : ℝ) (g : Fin m → ℝ) :
    ClosedRoots (valueField R t g) ∧ (R : Set ℝ) ⊆ valueField R t g ∧
    t ∈ valueField R t g ∧ ∀ i, g i ∈ valueField R t g := by
  let A := Algebra.adjoin R (Set.range (fun i => Option.elim i t g))
  have he : ∀ z : ℝ, z ∈ valueField R t g ↔ IsAlgebraic A z :=
    fun _ => Subalgebra.mem_algebraicClosure _ _
  have hin : ∀ z ∈ A, z ∈ valueField R t g :=
    fun z hz => (he z).mpr (isAlgebraic_algebraMap (⟨z, hz⟩ : A))
  refine ⟨fun z d hd h => (he z).mpr (IsAlgebraic.of_pow hd ((he _).mp h)), ?_, ?_, ?_⟩
  · exact fun z hz => hin z (A.algebraMap_mem (⟨z,hz⟩ : R))
  · exact hin t (Algebra.subset_adjoin ⟨none, rfl⟩)
  · exact fun i => hin (g i) (Algebra.subset_adjoin ⟨some i, rfl⟩)

theorem call_bound (R : Subring ℝ) (t : ℝ) (g : Fin m → ℝ) (a : ι → ℝ)
    (h : AlgebraicIndependent R (lineFamily a t))
    (hv : ∀ i, exp (a i*t^2) ∈ valueField R t g) :
    Fintype.card ι ≤ m := by
  let M := AlgebraicIndependent.matroid R ℝ
  let w := fun i => Option.elim i t g
  have hind : M.Indep (Set.range (lineFamily a t)) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h.to_subtype_range
  have hsub : Set.range (lineFamily a t) ⊆ M.closure (Set.range w) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact (valueField_properties R t g).2.2.1
    | some i => exact hv i
  have hle := hind.cardinalMk_le_cRk_of_subset hsub
  rw [M.cRk_closure, Cardinal.mk_range_eq _ h.injective] at hle
  have hh : Cardinal.mk (Option ι) ≤ Cardinal.mk (Option (Fin m)) :=
    hle.trans ((M.cRk_le_cardinalMk _).trans Cardinal.mk_range_le)
  simpa [Cardinal.mk_fintype] using hh

end Rank


section Circuits

open Filter
open scoped Topology

/-- Every nonempty open set contains a nonempty open subset on which P holds. -/
def LocallyOnOpen {X : Type} [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, P x

namespace LocallyOnOpen
variable {X : Type} [TopologicalSpace X] {P Q : X → Prop}

theorem all (h : ∀ x, P x) : LocallyOnOpen P :=
  fun U ho hn => ⟨U,Set.Subset.rfl,ho,hn,fun x _ => h x⟩

theorem mono (h : LocallyOnOpen P) (h' : ∀ x, P x → Q x) : LocallyOnOpen Q := by
  intro U ho hn
  obtain ⟨V,hs,hv,hne,hp⟩ := h U ho hn
  exact ⟨V,hs,hv,hne,fun x hx => h' x (hp x hx)⟩

theorem and (h : LocallyOnOpen P) (h' : LocallyOnOpen Q) :
    LocallyOnOpen (fun x => P x ∧ Q x) := by
  intro U ho hn
  obtain ⟨V,hs,hv,hne,hp⟩ := h U ho hn
  obtain ⟨W,ht,hw,hwn,hq⟩ := h' V hv hne
  exact ⟨W,ht.trans hs,hw,hwn,fun x hx => ⟨hp x (ht hx), hq x hx⟩⟩

theorem finite {ι : Type} [Fintype ι] {A : ι → X → Prop}
    (h : ∀ i, LocallyOnOpen (A i)) : LocallyOnOpen (fun x => ∀ i, A i x) := by
  classical
  suffices ∀ s : Finset ι, LocallyOnOpen (fun x => ∀ i ∈ s, A i x) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact all (by simp)
  | @insert i s _ ih => simpa using (h i).and ih

theorem split (h : LocallyOnOpen P) (r : X → Prop)
    (hr : ∀ x, P x → r x → ∀ᶠ y in 𝓝 x, r y)
    (yes : ∀ x, P x → r x → Q x)
    (no : ∀ x, P x → (∀ᶠ y in 𝓝 x, ¬ r y) → Q x) : LocallyOnOpen Q := by
  intro U ho hn
  obtain ⟨V,hs,hv,hne,hp⟩ := h U ho hn
  by_cases ht : ∃ x ∈ V, r x
  · obtain ⟨x,hx,hrx⟩ := ht
    obtain ⟨W, hw, hwop, hxw⟩ := mem_nhds_iff.mp
      (inter_mem (hv.mem_nhds hx) (hr x (hp x hx) hrx))
    exact ⟨W, (hw.trans Set.inter_subset_left).trans hs, hwop, ⟨x,hxw⟩,
      fun y hy => yes y (hp y (hw hy).1) (hw hy).2⟩
  · refine ⟨V,hs,hv,hne,fun x hx => no x (hp x hx) ?_⟩
    exact eventually_of_mem (hv.mem_nhds hx) fun y hy h' => ht ⟨y,hy,h'⟩

end LocallyOnOpen

variable {δ : Type} {m : ℕ} {C : Set ℝ} {g : Fin m → (δ → ℝ) → ℝ}

/-- The positive part of a radical. Adding its value at the negative argument
gives the even-root convention; subtracting it gives the signed odd root. -/
def posRoot (d : ℕ) (x : ℝ) : ℝ := if 0 < x then x ^ ((d : ℝ)⁻¹) else 0

/-- Arithmetic and order operations between calls. A wire is any available
output of an earlier exponential or logarithm. -/
inductive Elementary (C : Set ℝ) (wires : Set ((δ → ℝ) → ℝ)) :
    ((δ → ℝ) → ℝ) → Prop
  | const (c : ℝ) (hc : c ∈ C) : Elementary C wires (fun _ => c)
  | input (i : δ) : Elementary C wires (fun x => x i)
  | wire {f} (hf : f ∈ wires) : Elementary C wires f
  | neg {f} (hf : Elementary C wires f) : Elementary C wires (fun x => -f x)
  | add {f h} (hf : Elementary C wires f) (hh : Elementary C wires h) :
      Elementary C wires (fun x => f x + h x)
  | mul {f h} (hf : Elementary C wires f) (hh : Elementary C wires h) :
      Elementary C wires (fun x => f x * h x)
  | max {f h} (hf : Elementary C wires f) (hh : Elementary C wires h) :
      Elementary C wires (fun x => Max.max (f x) (h x))
  | inv {f} (hf : Elementary C wires f) : Elementary C wires (fun x => (f x)⁻¹)
  | root {f} (hf : Elementary C wires f) (d : ℕ) (hd : 0 < d) :
      Elementary C wires (fun x => posRoot d (f x))

/-- The index i counts a call, shared across any number of subsequent uses. -/
def Program (C : Set ℝ) (g : Fin m → (δ → ℝ) → ℝ) : Prop :=
  ∀ i, ∃ f, Elementary C (g '' {k | k < i}) f ∧
    (g i = (fun x => exp (f x)) ∨ g i = (fun x => log (f x)))

structure Contains (C : Set ℝ) (g : Fin m → (δ → ℝ) → ℝ)
    (x : δ → ℝ) (L : Subfield ℝ) : Prop where
  roots : ClosedRoots L
  constant : C ⊆ L
  input : ∀ i, x i ∈ L
  wire : ∀ i, g i x ∈ L

variable [DecidableEq δ] {x : δ → ℝ} {f h : (δ → ℝ) → ℝ}

def RegularAt (C : Set ℝ) (g : Fin m → (δ → ℝ) → ℝ) (f : (δ → ℝ) → ℝ)
    (x : δ → ℝ) : Prop :=
  ContinuousAt f x ∧ ∀ L : Subfield ℝ, Contains C g x L →
    f x ∈ L ∧ ∀ j, ∃ d ∈ L, HasDerivAt (fun t => f (vary x j t)) d (x j)

theorem continuous_vary (x : δ → ℝ) (j : δ) : Continuous (vary x j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · simpa [vary,h] using (continuous_id : Continuous (id : ℝ → ℝ))
  · simp [vary,h, continuous_const]

theorem RegularAt.congr (hf : RegularAt C g f x) (he : f =ᶠ[𝓝 x] h) : RegularAt C g h x := by
  refine ⟨hf.1.congr he, fun L hL => ?_⟩
  obtain ⟨hv,hd⟩ := hf.2 L hL
  refine ⟨he.eq_of_nhds ▸ hv, fun j => ?_⟩
  obtain ⟨d,hm,hd'⟩ := hd j
  have ht : Tendsto (vary x j) (𝓝 (x j)) (𝓝 x) := by
    simpa using (continuous_vary x j).continuousAt (x := x j)
      |>.tendsto
  exact ⟨d,hm,hd'.congr_of_eventuallyEq (ht.eventually he.symm)⟩

theorem regular_const {c : ℝ} (hc : ∀ L : Subfield ℝ, Contains C g x L → c ∈ L) :
    RegularAt C g (fun _ => c) x :=
  ⟨continuousAt_const,fun L hl => ⟨hc L hl,fun j =>
    ⟨0,L.zero_mem,hasDerivAt_const (x j) c⟩⟩⟩

theorem regular_input (i : δ) : RegularAt C g (fun y => y i) x := by
  refine ⟨(continuous_apply _).continuousAt, fun L hl => ⟨hl.input _, fun j => ?_⟩⟩
  by_cases h : i = j
  · exact ⟨1,L.one_mem,by simpa [vary, h] using hasDerivAt_id' (x j)⟩
  · exact ⟨0,L.zero_mem,by simpa [vary, h] using hasDerivAt_const (x j) (x i)⟩

theorem RegularAt.neg (hf : RegularAt C g f x) : RegularAt C g (fun y => -f y) x := by
  refine ⟨hf.1.neg, fun L hl => ⟨L.neg_mem (hf.2 L hl).1,fun j => ?_⟩⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  exact ⟨-d,L.neg_mem hm,hd.neg⟩

theorem RegularAt.add (hf : RegularAt C g f x) (hh : RegularAt C g h x) :
    RegularAt C g (fun y => f y + h y) x := by
  refine ⟨hf.1.add hh.1, fun L hl => ⟨L.add_mem (hf.2 L hl).1 (hh.2 L hl).1,fun j => ?_⟩⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  obtain ⟨e,hn,he⟩ := (hh.2 L hl).2 j
  exact ⟨d+e,L.add_mem hm hn,hd.add he⟩

theorem RegularAt.mul (hf : RegularAt C g f x) (hh : RegularAt C g h x) :
    RegularAt C g (fun y => f y * h y) x := by
  refine ⟨hf.1.mul hh.1, fun L hl => ⟨L.mul_mem (hf.2 L hl).1 (hh.2 L hl).1,fun j => ?_⟩⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  obtain ⟨e,hn,he⟩ := (hh.2 L hl).2 j
  exact ⟨_,L.add_mem (L.mul_mem hm (hh.2 L hl).1) (L.mul_mem (hf.2 L hl).1 hn),
    by simpa only [vary_self] using hd.fun_mul he⟩

theorem RegularAt.inv (hf : RegularAt C g f x) (hne : f x ≠ 0) :
    RegularAt C g (fun y => (f y)⁻¹) x := by
  refine ⟨hf.1.inv₀ hne, fun L hl => ⟨L.inv_mem (hf.2 L hl).1,fun j => ?_⟩⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  exact ⟨_,L.div_mem (L.neg_mem hm) (L.pow_mem (hf.2 L hl).1 2),
    by simpa only [vary_self] using hd.inv (by simpa)⟩



theorem RegularAt.root (hf : RegularAt C g f x) (hpos : 0 < f x) (d : ℕ) (hd : 0 < d) :
    RegularAt C g (fun y => posRoot d (f y)) x := by
  have hpow : RegularAt C g (fun y => f y ^ ((d:ℝ)⁻¹)) x := by
    refine ⟨hf.1.rpow_const (.inl hpos.ne'), fun L hl => ?_⟩
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have hp : f x ^ ((d:ℝ)⁻¹) ∈ L := by
      apply hl.roots _ d hd
      rw [← Real.rpow_mul_natCast hpos.le, inv_mul_cancel₀ hd', Real.rpow_one]
      exact (hf.2 L hl).1
    refine ⟨hp, fun j => ?_⟩
    obtain ⟨e,hm,he⟩ := (hf.2 L hl).2 j
    refine ⟨e * (d:ℝ)⁻¹ * (f x ^ ((d:ℝ)⁻¹) / f x),
      L.mul_mem (L.mul_mem hm (L.inv_mem (natCast_mem L d))) (L.div_mem hp (hf.2 L hl).1), ?_⟩
    simpa only [vary_self, Real.rpow_sub_one hpos.ne'] using
      he.rpow_const (p := (d:ℝ)⁻¹) (.inl (by simpa using hpos.ne'))
  apply hpow.congr
  exact (hf.1.tendsto.eventually_const_lt hpos).mono fun y hy => (if_pos hy).symm

theorem RegularAt.exp_call (hf : RegularAt C g f x) (i : Fin m)
    (he : g i = (fun y => exp (f y))) : RegularAt C g (g i) x := by
  rw [he]
  refine ⟨hf.1.rexp,fun L hl => ?_⟩
  have hv : exp (f x) ∈ L := by rw [← show g i x = exp (f x) from congrFun he x]; exact hl.wire i
  refine ⟨hv,fun j => ?_⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  exact ⟨_,L.mul_mem hv hm, by simpa only [vary_self] using hd.exp⟩

theorem RegularAt.log_call (hf : RegularAt C g f x) (i : Fin m)
    (he : g i = (fun y => log (f y))) (hne : f x ≠ 0) : RegularAt C g (g i) x := by
  rw [he]
  refine ⟨hf.1.log hne,fun L hl => ?_⟩
  have hv : log (f x) ∈ L := by rw [← show g i x = log (f x) from congrFun he x]; exact hl.wire i
  refine ⟨hv,fun j => ?_⟩
  obtain ⟨d,hm,hd⟩ := (hf.2 L hl).2 j
  exact ⟨_,L.div_mem hm (hf.2 L hl).1,by simpa only [vary_self] using hd.log (by simpa)⟩

theorem regular_zero : RegularAt C g (fun _ => 0) x :=
  regular_const (fun L _ => L.zero_mem)

theorem Elementary.regular {S : Set ((δ → ℝ) → ℝ)} (hE : Elementary C S f)
    (hw : ∀ w ∈ S, LocallyOnOpen (RegularAt C g w)) :
    LocallyOnOpen (RegularAt C g f) := by
  induction hE with
  | const c hc => exact .all fun _ => regular_const fun _ hl => hl.constant hc
  | input i => exact .all fun _ => regular_input _
  | wire hw' => exact hw _ hw'
  | neg _ ih => exact ih.mono fun _ h => h.neg
  | add _ _ ih ij => exact (ih.and ij).mono fun _ h => h.1.add h.2
  | mul _ _ ih ij => exact (ih.and ij).mono fun _ h => h.1.mul h.2
  | @max f h _ _ ih ij =>
    apply (ih.and ij).split (fun x => f x < h x) (fun _ u => u.1.1.eventually_lt u.2.1)
    · intro x u v
      exact u.2.congr ((u.1.1.eventually_lt u.2.1 v).mono fun y hy =>
        (max_eq_right hy.le).symm)
    · intro x u v
      exact u.1.congr (v.mono fun y hy => (max_eq_left (not_lt.mp hy)).symm)
  | @inv f _ ih =>
    apply ih.split (fun x => f x ≠ 0) (fun _ u => u.1.eventually_ne) (fun _ u v => u.inv v)
    intro x _ h
    apply regular_zero.congr
    exact h.mono fun y hy => by simp [not_ne_iff.mp hy]
  | @root f _ d hd ih =>
    apply ih.split (fun x => 0 < f x) (fun _ u => u.1.tendsto.eventually_const_lt)
      (fun _ u v => u.root v d hd)
    intro x _ h
    apply regular_zero.congr
    exact h.mono fun y hy => (if_neg hy).symm

theorem Program.regular (hp : Program C g) (i : Fin m) :
    LocallyOnOpen (RegularAt C g (g i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨f,hf,hg⟩ := hp i
    have H : LocallyOnOpen (RegularAt C g f) := by
      apply hf.regular
      rintro _ ⟨j,hj,rfl⟩
      exact ih j hj
    rcases hg with he | he
    · exact H.mono fun _ u => u.exp_call i he
    · apply H.split (fun x => f x ≠ 0) (fun _ u => u.1.eventually_ne)
        (fun _ u v => u.log_call i he v)
      intro x _ h
      apply regular_zero.congr
      exact h.mono fun y hy => by simp [he, not_ne_iff.mp hy]

theorem Program.regular_outputs {κ : Type} [Fintype κ] (hp : Program C g)
    {out : κ → (δ → ℝ) → ℝ} (ho : ∀ k, Elementary C (Set.range g) (out k)) :
    LocallyOnOpen (fun x => ∀ k, RegularAt C g (out k) x) := by
  apply LocallyOnOpen.finite
  intro k
  apply (ho k).regular
  rintro _ ⟨i,rfl⟩
  exact hp.regular i

end Circuits


def bump {δ : Type} [DecidableEq δ] (z : δ → ℝ) (i : δ) (t : ℝ) : δ → ℝ :=
  fun x => z x + if x = i then t else 0


section MixedDifferences

open Filter
open scoped Topology

variable {δ ι : Type} [DecidableEq δ] [Fintype δ] [DecidableEq ι] [Fintype ι]

omit [Fintype δ] in
theorem bump_mem {U : Set (δ → ℝ)} (hU : IsOpen U) {z : δ → ℝ} (hz : z ∈ U) (i j : δ) :
    ∃ t : ℝ, t ≠ 0 ∧ bump z i t ∈ U ∧ bump z j t ∈ U ∧ bump (bump z i t) j t ∈ U := by
  have hc (k : δ) : Continuous (bump z k) := by
    apply continuous_pi
    intro a
    by_cases ha : a = k
    · simp only [bump, if_pos ha]
      exact continuous_const.add continuous_id
    · simp only [bump, if_neg ha]
      exact continuous_const
  have hc' : Continuous (fun t => bump (bump z i t) j t) := by
    apply continuous_pi
    intro a
    have h := (continuous_apply a).comp (hc i)
    by_cases ha : a = j
    · simpa only [bump, if_pos ha] using h.add continuous_id
    · simpa only [bump, if_neg ha, add_zero] using h
  have hz' (k : δ) : bump z k 0 = z := by ext; simp [bump]
  have H (k : δ) : ∀ᶠ t in 𝓝 (0:ℝ), bump z k t ∈ U :=
    (hc k).continuousAt.preimage_mem_nhds (hU.mem_nhds (by rwa [hz']))
  have H' : ∀ᶠ t in 𝓝 (0:ℝ), bump (bump z i t) j t ∈ U :=
    hc'.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa only [hz']))
  have Hall : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 ∧ bump z i t ∈ U ∧ bump z j t ∈ U ∧
      bump (bump z i t) j t ∈ U :=
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).and
      (((H i).and ((H j).and H')).filter_mono nhdsWithin_le_nhds)
  exact Hall.exists

omit [Fintype δ] in
theorem mixed_sum (d : ι →₀ ℕ) (a : ι) (Q : (δ → ℝ) → ι → ℝ)
    (z : δ → ℝ) (i j : δ) (t : ℝ)
    (hm : ∀ b, Q (bump (bump z i t) j t) b - Q (bump z i t) b -
      Q (bump z j t) b + Q z b = if b = a then t^2 else 0) :
    exponentSum (Q (bump (bump z i t) j t)) d - exponentSum (Q (bump z i t)) d -
    exponentSum (Q (bump z j t)) d + exponentSum (Q z) d = d a * t^2 := by
  unfold exponentSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  calc
    _ = ∑ b, if b = a then (d b : ℝ) * t^2 else 0 := by
      apply sum_congr rfl
      intro b _
      rw [← mul_sub, ← mul_sub, ← mul_add, hm]
      by_cases hb : b = a <;> simp [hb]
    _ = _ := by simp

/-- Distinct monomials yield distinct exponents on a dense set of directions.
The mixed second difference singles out one coordinate of the multi-index. -/
theorem generic_exponents (Q : (δ → ℝ) → ι → ℝ) (hc : ∀ b, Continuous (fun z => Q z b))
    (hmix : ∀ a : ι, ∃ i j : δ, ∀ (z : δ → ℝ) (t : ℝ) (b : ι),
      Q (bump (bump z i t) j t) b - Q (bump z i t) b - Q (bump z j t) b + Q z b =
      if b = a then t^2 else 0) :
    Dense {z | Function.Injective (exponentSum (Q z))} := by
  have hcont (d : ι →₀ ℕ) : Continuous (fun z => exponentSum (Q z) d) :=
    continuous_finset_sum _ fun b _ => continuous_const.mul (hc b)
  let Z := fun p : {p : (ι →₀ ℕ) × (ι →₀ ℕ) // p.1 ≠ p.2} =>
    {z | exponentSum (Q z) p.val.1 ≠ exponentSum (Q z) p.val.2}
  have hD : ∀ p, Dense (Z p) := by
    rintro ⟨⟨d,e⟩,hde⟩
    rw [dense_iff_inter_open]
    intro U hU hne
    by_contra h
    have hsame : ∀ z ∈ U, exponentSum (Q z) d = exponentSum (Q z) e :=
      fun z hz => not_ne_iff.mp fun hn => h ⟨z,hz,hn⟩
    apply hde
    apply Finsupp.ext
    intro a
    obtain ⟨i,j,hm⟩ := hmix a
    obtain ⟨z,hz⟩ := hne
    obtain ⟨t,ht,hi,hj,hij⟩ := bump_mem hU hz i j
    have hh := mixed_sum d a Q z i j t (hm z t)
    rw [hsame _ hij, hsame _ hi, hsame _ hj, hsame _ hz, mixed_sum e a Q z i j t (hm z t)] at hh
    exact Nat.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 ht) hh.symm)
  have HD : Dense (⋂ p, Z p) := dense_iInter_of_isOpen
    (fun p => isOpen_ne_fun (hcont p.val.1) (hcont p.val.2)) hD
  apply HD.mono
  intro z hz d e he
  by_contra hne
  exact (Set.mem_iInter.mp hz ⟨(d,e),hne⟩) he

end MixedDifferences


/-- A program whose output and first partial derivatives recover the indicated
exponentials must have at least as many calls as recovered exponents. We select
an open set of regular points first, then a direction, then a scalar parameter. -/
theorem program_lower_open {δ ι κ : Type} [DecidableEq δ] [Fintype δ] [Fintype ι] [Fintype κ]
    {m : ℕ} {C : Set ℝ} {g : Fin m → (δ → ℝ) → ℝ} {out : κ → (δ → ℝ) → ℝ}
    (hC : C.Countable) (hp : Program C g) (ho : ∀ k, Elementary C (Set.range g) (out k))
    (F : κ → (δ → ℝ) → ℝ) (U : Set (δ → ℝ)) (hU : IsOpen U)
    (hne : U.Nonempty) (hu : ∀ z ∈ U, ∀ i, |z i| < 1/2)
    (he : ∀ k z, z ∈ U → out k z = F k z)
    (Q : (δ → ℝ) → ι → ℝ) (hd : Dense {z | Function.Injective (exponentSum (Q z))})
    (hscale : ∀ z (t : ℝ) i, Q (fun j => z j * t) i = Q z i * t^2)
    (recover : ∀ z, (∀ j, |z j| < 1/2) → ∀ L : Subfield ℝ, (∀ j, z j ∈ L) →
      (∀ k, F k z ∈ L) → (∀ k j, deriv (fun t => F k (vary z j t)) (z j) ∈ L) →
      ∀ i, exp (Q z i) ∈ L) : Fintype.card ι ≤ m := by
  obtain ⟨V,hvu,hV,hvn,hreg⟩ := hp.regular_outputs ho U hU hne
  obtain ⟨w,hw,hinj⟩ := hd.inter_open_nonempty V hV hvn
  obtain ⟨R,hcount,hR⟩ := countable_coefficients (hC.union (Set.countable_range w))
  let line := fun (t : ℝ) j => w j * t
  have hcont : Continuous line := continuous_pi fun _ => continuous_const.mul continuous_id
  have hne' : (line ⁻¹' V).Nonempty := ⟨1, by simpa [line] using hw⟩
  obtain ⟨t,htV,ht⟩ := (generic_line R (Q w) hinj).inter_open_nonempty _
    (hV.preimage hcont) hne'
  let z := line t
  have hz : z ∈ V := htV
  let values := fun i => g i z
  let L := valueField R t values
  have hL : Contains C g z L := by
    obtain ⟨hr,hr',ht',hg⟩ := valueField_properties R t values
    exact ⟨hr,fun _ h => hr' (hR (.inl h)),
      fun i => L.mul_mem (hr' (hR (.inr ⟨i,rfl⟩))) ht',hg⟩
  have hgood (k : κ) : RegularAt C g (F k) z := by
    apply (hreg z hz k).congr
    exact Filter.eventually_of_mem (hV.mem_nhds hz) fun y hy =>
      he k y (hvu hy)
  have hmem (k : κ) : F k z ∈ L := ((hgood k).2 L hL).1
  have hder (k : κ) (j : δ) : deriv (fun t => F k (vary z j t)) (z j) ∈ L := by
    obtain ⟨d,hmd,hd'⟩ := ((hgood k).2 L hL).2 j
    rwa [hd'.deriv]
  apply call_bound R t values (Q w) ht
  intro i
  rw [← hscale]
  exact recover z (hu z (hvu hz)) L hL.input hmem hder i

theorem program_lower {δ ι κ : Type} [DecidableEq δ] [Fintype δ] [Fintype ι] [Fintype κ]
    {m : ℕ} {C : Set ℝ} {g : Fin m → (δ → ℝ) → ℝ} {out : κ → (δ → ℝ) → ℝ}
    (hC : C.Countable) (hp : Program C g) (ho : ∀ k, Elementary C (Set.range g) (out k))
    (F : κ → (δ → ℝ) → ℝ) (he : ∀ k z, (∀ i, |z i| ≤ 1) → out k z = F k z)
    (Q : (δ → ℝ) → ι → ℝ) (hd : Dense {z | Function.Injective (exponentSum (Q z))})
    (hscale : ∀ z (t : ℝ) i, Q (fun j => z j * t) i = Q z i * t^2)
    (recover : ∀ z, (∀ j, |z j| < 1/2) → ∀ L : Subfield ℝ, (∀ j, z j ∈ L) →
      (∀ k, F k z ∈ L) → (∀ k j, deriv (fun t => F k (vary z j t)) (z j) ∈ L) →
      ∀ i, exp (Q z i) ∈ L) : Fintype.card ι ≤ m := by
  let U : Set (δ → ℝ) := {z | ∀ j, |z j| < 1/2}
  have hU : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).abs continuous_const
  have hne : U.Nonempty := ⟨fun _ => 0, fun j => by norm_num⟩
  exact program_lower_open hC hp ho F U hU hne (fun _ hz => hz)
    (fun k z hz => he k z fun i => (hz i).le.trans (by norm_num)) Q hd hscale recover



section Admissibility

/-- Even roots act on the absolute value. Odd roots are signed. -/
def radical (d : ℕ) (x : ℝ) :=
  if Even d then posRoot d x + posRoot d (-x) else posRoot d x + -posRoot d (-x)

theorem radical_even {d : ℕ} (hd : 0 < d) (he : Even d) (x : ℝ) :
    radical d x = |x| ^ ((d : ℝ)⁻¹) := by
  rw [radical, if_pos he]
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [posRoot, hx, hx.not_gt, abs_of_neg hx]
  · have hn : (d : ℝ)⁻¹ ≠ 0 := by positivity
    simp [hx, posRoot, Real.zero_rpow hn]
  · simp [posRoot, hx, hx.not_gt, abs_of_pos hx]

theorem radical_odd {d : ℕ} (ho : Odd d) (x : ℝ) : (radical d x)^d = x := by
  have hd := ho.pos
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [radical, if_neg (Nat.not_even_iff_odd.mpr ho)]
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp only [posRoot, if_neg hx.not_gt, if_pos (neg_pos.mpr hx), zero_add]
    rw [ho.neg_pow, ← Real.rpow_mul_natCast (neg_nonneg.mpr hx.le),
      inv_mul_cancel₀ hd', Real.rpow_one, neg_neg]
  · simp [hx, posRoot, zero_pow hd.ne']
  · simp only [posRoot, if_pos hx, if_neg (not_lt.mpr (neg_nonpos.mpr hx.le)), neg_zero, add_zero]
    rw [← Real.rpow_mul_natCast hx.le, inv_mul_cancel₀ hd', Real.rpow_one]

variable {δ : Type} {m r : ℕ} {C : Set ℝ} {W : Set ((δ → ℝ) → ℝ)}

/-- Between calls all arities reduce to binary sums, products and maxima.
Negation denotes multiplication by the free constant -1. Every reciprocal is
required to have nonzero input on the entire closed cube. -/
inductive Admissible (r : ℕ) (C : Set ℝ) (W : Set ((δ → ℝ) → ℝ)) :
    ((δ → ℝ) → ℝ) → Prop
  | const (c : ℝ) (hc : c ∈ C) : Admissible r C W (fun _ => c)
  | input (i : δ) : Admissible r C W (fun x => x i)
  | wire {f} (hf : f ∈ W) : Admissible r C W f
  | neg {f} (hf : Admissible r C W f) : Admissible r C W (fun x => -f x)
  | add {f h} (hf : Admissible r C W f) (hh : Admissible r C W h) :
      Admissible r C W (fun x => f x + h x)
  | mul {f h} (hf : Admissible r C W f) (hh : Admissible r C W h) :
      Admissible r C W (fun x => f x * h x)
  | max {f h} (hf : Admissible r C W f) (hh : Admissible r C W h) :
      Admissible r C W (fun x => Max.max (f x) (h x))
  | inv {f} (hf : Admissible r C W f) (hne : ∀ x, (∀ j, |x j| ≤ 1) → f x ≠ 0) :
      Admissible r C W (fun x => (f x)⁻¹)
  | root {f} (hf : Admissible r C W f) (d : ℕ) (hd : 0 < d) (hr : d ≤ r) :
      Admissible r C W (fun x => radical d (f x))

theorem Admissible.abs {f} (hf : Admissible r C W f) :
    Admissible r C W (fun x => |f x|) := by
  simp only [abs_eq_max_neg]
  exact hf.max hf.neg

theorem Admissible.pow {f} (hf : Admissible r C W f) (d : ℕ) (hd : 0 < d) :
    Admissible r C W (fun x => f x ^ d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : d = 0
    · simpa [he] using hf
    · simp only [pow_succ]
      exact (ih (Nat.pos_of_ne_zero he)).mul hf

theorem Admissible.elementary {f} (hf : Admissible r C W f) : Elementary C W f := by
  induction hf with
  | const c hc => exact .const c hc
  | input j => exact .input j
  | wire hw => exact .wire hw
  | neg _ ih => exact ih.neg
  | add _ _ ih ij => exact ih.add ij
  | mul _ _ ih ij => exact ih.mul ij
  | max _ _ ih ij => exact ih.max ij
  | inv _ _ ih => exact ih.inv
  | root _ d hd _ ih =>
    by_cases he : Even d
    · simp only [radical, if_pos he]
      exact (ih.root d hd).add (ih.neg.root d hd)
    · simp only [radical, if_neg he]
      exact (ih.root d hd).add (ih.neg.root d hd).neg

/-- Every logarithm is required to have positive input on the closed cube. -/
def AdmissibleProgram (r : ℕ) (C : Set ℝ) (g : Fin m → (δ → ℝ) → ℝ) : Prop :=
  ∀ i, ∃ f, Admissible r C (g '' {k | k < i}) f ∧
    (g i = (fun x => exp (f x)) ∨
      (g i = (fun x => log (f x)) ∧ ∀ x, (∀ j, |x j| ≤ 1) → 0 < f x))

theorem AdmissibleProgram.program {g : Fin m → (δ → ℝ) → ℝ}
    (h : AdmissibleProgram r C g) : Program C g := by
  intro i
  obtain ⟨f,hf,hc⟩ := h i
  exact ⟨f,hf.elementary,hc.imp_right And.left⟩

end Admissibility

end Separation.Shift
