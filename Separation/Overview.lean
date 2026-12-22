import Separation.Dag
import Separation.Ordered
import Separation.Decompile
import Separation.Power

/-!
The four supporting results on J = [0,1/2].
Represent P(X,Y) by the vector of coefficients of Y^j, each in ℝ[X].
The error inequalities are pointwise and uniform over J.
-/
noncomputable section
namespace Separation.Overview
open Real Polynomial
variable {κ B s n l D : ℕ} {η : ℝ}
abbrev J := Set.Icc (0 : ℝ) (1/2)
def F (n : ℕ) (p : J) := (1-p.val)^n
def S (η : ℝ) (n : ℕ) (p : J) := Stack.network η n p.val
def Rel (g f : J → ℝ) (ε : ℝ) := ∀ p, |g p / f p - 1| ≤ ε
def Relation (g : J → ℝ) (D : ℕ) :=
  ∃ P : Fin (D+1) → ℝ[X], P ≠ 0 ∧ (∀ j, (P j).natDegree ≤ D) ∧
    ∀ p : J, ∑ j, (P j).eval p.val * g p ^ (j:ℕ) = 0

/-- A graph equation for a scalar output with free predicates and s paid gates. -/
theorem algebraic {ρ : Channel.Lift 1 l} {W : Dag.Values J} {g : J → ℝ}
    (hB : 2 ≤ B) (hl : 0 < l)
    (h : Dag.Run (fun p _ => p.val) ρ B κ s W) (hout : g ∈ W) :
    Relation g (4 * (2^κ * B^2)^s) :=
  Mixed.Computes.graph hB (h.scalar hl hout).paid rfl

/-- The change of variables X ↦ X/2 preserves nonvanishing and degree. -/
theorem logarithmic_variation {g : J → ℝ} (hd : 1 ≤ D)
    (h : Relation g D) (hr : Rel g (F n) (1/2)) :
    (n : ℝ) ≤ 240 * (D : ℝ)^3 * log (2 * D) := by
  obtain ⟨P,hP,hdeg,he⟩ := h
  let φ : Set.Icc (0:ℝ) 1 → J := fun t =>
    ⟨(1/2)*t.val, mul_nonneg (by norm_num) t.property.1,
      mul_le_of_le_one_right (by norm_num) t.property.2⟩
  let Q : Fin (D+1) → ℝ[X] := fun j => (P j).comp (C (1/2) * X)
  have hc : (1:ℝ)/2 ≠ 0 := by norm_num
  have hQ : Q ≠ 0 := by
    intro hz
    apply hP
    funext j
    exact (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hc)).mp
      (congrFun hz j)
  have hqdeg (j) : (Q j).natDegree ≤ D := by
    dsimp [Q]
    rw [natDegree_comp, natDegree_C_mul_X _ hc, mul_one]
    exact hdeg j
  have heq (t : Set.Icc (0:ℝ) 1) :
      ∑ j, (Q j).eval t.val * (g ∘ φ) t ^ (j:ℕ) = 0 := by
    simpa only [Q,eval_comp,eval_mul,eval_C,eval_X,Function.comp_apply,φ] using he (φ t)
  have hf (t : Set.Icc (0:ℝ) 1) : 0 < (1 - (1/2) * t.val)^n :=
    pow_pos (by linarith [t.property.2]) n
  have ht := Variation.variation hd (fun t => (1 - (1/2) * t.val)^n) (g ∘ φ)
    (n*(1/2)) hf (fun t => hr (φ t))
    (Power.binomial_secant n (by norm_num) (by norm_num)) Q hQ hqdeg heq
  linarith

/-- Positivity, accuracy and exact count for the specified array of blocks. -/
theorem realization (hη : 0 < η) (hn : 2 ≤ n) :
    (∀ p, 0 < S η n p) ∧ Rel (S η n) (F n) (1/20) ∧
      (Stack.parameters η n).length = 20 * Stack.depth n + 9 := by
  obtain ⟨he,hp,_⟩ := Stack.one_token_stack hη hn
  have hr : Rel (S η n) (F n) (1/20) := fun p => he _ p.property.1 p.property.2
  refine ⟨?_,hr,hp⟩
  intro p
  have hf : 0 < F n p := pow_pos (by linarith [p.property.2]) _
  have hh : 0 < S η n p / F n p := by linarith [(abs_le.mp (hr p)).1]
  simpa using (lt_div_iff₀ hf).mp hh

/-- Direct lower bound, first for the relaxed representation with arbitrary bit wires. -/
theorem lower (hB : 2 ≤ B) (hη : 0 < η) (hn : 2 ≤ n) {g : J → ℝ}
    (h : Mixed.Computes Subtype.val B κ s g) (hr : Rel g (S η n) (1/20)) :
    log n ≤ log 122880 + 4 * s * log ((2:ℝ)^κ * (B:ℝ)^2) := by
  have hF : Rel g (F n) (1/2) := fun p =>
    (Mixed.transfer ((realization hη hn).2.1 p) (hr p)).trans (by norm_num)
  let D := 4 * (2^κ * B^2)^s
  have hb : 0 < B := by omega
  have hD : 0 < D := by unfold D; positivity
  have hg : Relation g D := h.graph hB rfl
  have hm := logarithmic_variation hD hg hF
  have hd : (0:ℝ) < D := by positivity
  have hu : (n:ℝ) ≤ 480 * (D:ℝ)^4 := by
    calc
      _ ≤ 240 * (D:ℝ)^3 * log (2 * D) := hm
      _ ≤ 240 * (D:ℝ)^3 * (2 * D) :=
        mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
      _ = _ := by ring
  have hlog := log_le_log (by positivity) hu
  unfold D at hlog
  push_cast at hlog
  rw [log_mul (by norm_num) (by positivity), log_pow, log_mul (by norm_num) (by positivity),
      log_pow] at hlog
  rw [show (122880:ℝ) = 480 * 4^4 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  push_cast at hlog ⊢
  linarith

/-- The scalar DAG lower bound only counts paid gates. -/
theorem direct_lower {ρ : Channel.Lift 1 l} {W : Dag.Values J} {g : J → ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) (hn : 2 ≤ n) (hl : 0 < l)
    (h : Dag.Run (fun p _ => p.val) ρ B κ s W) (hout : g ∈ W)
    (hr : Rel g (S η n) (1/20)) :
    log n ≤ log 122880 + 4 * s * log ((2:ℝ)^κ * (B:ℝ)^2) :=
  lower hB hη hn (h.scalar hl hout).paid hr

/-- Constructive upper bound with an explicit charge for constants, copies and the source. -/
theorem direct_upper (hη : 0 < η) (hn : 2 ≤ n) :
    ∃ s T, Ordered.Program s T ∧ Channel.cost (id : Channel.Lift 1 1) s ≤
        7 + 4 * Nat.log 2 n ∧ ∃ g ∈ T, Rel (g ∘ Subtype.val) (S η n) (1/20) := by
  obtain ⟨s,T,h,hc,hf⟩ := Ordered.power_wired n (by omega)
  refine ⟨s+2,_,(h.constant (399/400) hf).mul hf,?_,_,List.mem_cons_self,?_⟩
  · rw [Channel.cost_eq] at hc ⊢
    omega
  · exact fun p => Mixed.scaled_power ((realization hη hn).2.1 p)
end Separation.Overview
