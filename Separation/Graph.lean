import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A polynomial relation on the whole graph

The type `α` is any input domain, including a restriction to one path of a tree.
All degree bounds below concern *representations* of functions on this domain.
Consequently a choice among finitely many functions can depend arbitrarily on
the point, and a reciprocal requires no continuation off the domain.
-/

noncomputable section
namespace Separation.Graph

variable {α : Type} {S : Set (α → ℝ)} {f g t z : α → ℝ} {m n r B s D : ℕ}

/-- Polynomials of total degree at most `n` in the wires `S`, evaluated on `α`. -/
inductive Degree (S : Set (α → ℝ)) : ℕ → (α → ℝ) → Prop
  | one (n : ℕ) : Degree S n 1
  | step {n : ℕ} {f u : α → ℝ} : u ∈ S → Degree S n f → Degree S (n+1) (u * f)
  | add {n : ℕ} {f g : α → ℝ} : Degree S n f → Degree S n g → Degree S n (f + g)
  | smul {n : ℕ} (a : ℝ) {f : α → ℝ} : Degree S n f → Degree S n (a • f)

theorem Degree.wire (h : f ∈ S) : Degree S 1 f := by
  simpa using Degree.step h (Degree.one 0)

theorem Degree.const (a : ℝ) (n : ℕ) : Degree S n (fun _ => a) := by
  have e : (fun _ : α => a) = a • (1 : α → ℝ) := by ext; simp
  rw [e]
  exact Degree.smul a (Degree.one n)

theorem Degree.bump (h : Degree S m f) : Degree S (m+1) f := by
  induction h with
  | one => exact .one _
  | step hu _ ih => exact .step hu ih
  | add _ _ ih ik => exact .add ih ik
  | smul a _ ih => exact .smul a ih

theorem Degree.mono (h : Degree S m f) (hm : m ≤ n) : Degree S n f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.bump

theorem Degree.mul (h : Degree S m f) (k : Degree S n g) : Degree S (m+n) (f*g) := by
  induction h with
  | one => rw [one_mul]; exact k.mono (Nat.le_add_left _ _)
  | step hu _ ih => rw [Nat.succ_add, mul_assoc]; exact .step hu ih
  | add _ _ ih ik => rw [add_mul]; exact .add ih ik
  | smul a _ ih => rw [smul_mul_assoc]; exact .smul a ih

theorem Degree.pow (h : Degree S 1 f) (k : ℕ) : Degree S k (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

theorem Degree.sub (h : Degree S m f) (k : Degree S m g) : Degree S m (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Degree.affine (h : Degree S 1 f) (a b : ℝ) :
    Degree S 1 (fun x => a * f x + b) :=
  (h.smul a).add (.const b 1)

/-- `algebraic` covers sums, products and integer powers (r = 1), absolute
value and radicals (raising to r gives a wire or its square).
`select` covers arbitrary pointwise selection, in particular the maximum. -/
inductive Gate (S : Set (α → ℝ)) (B : ℕ) (z : α → ℝ) : Prop
  | algebraic {r : ℕ} : 0 < r → r ≤ B → Degree S B (z^r) → Gate S B z
  | select (l : List (α → ℝ)) : l.length ≤ B → (∀ u ∈ l, Degree S 1 u) →
      (∀ x, ∃ u ∈ l, z x = u x) → Gate S B z
  | reciprocal {u : α → ℝ} : Degree S 1 u → u * z = 1 → Gate S B z

/-- A trace of s single-output gates. Affine input functions are free. -/
inductive Circuit (t : α → ℝ) (B : ℕ) : ℕ → Set (α → ℝ) → Prop
  | input : Circuit t B 0 {t}
  | append {s : ℕ} {S : Set (α → ℝ)} {z : α → ℝ} :
      Circuit t B s S → Gate S B z → Circuit t B (s+1) (insert z S)

theorem Circuit.input_degree (h : Circuit t B s S) : Degree S 1 t := by
  apply Degree.wire
  induction h with
  | input => exact Set.mem_singleton t
  | append _ _ ih => exact Set.mem_insert_of_mem _ ih

/-- The linear span of products of old coefficients of degree at most n
and entries of a list of k functions, indexed by the naturals below k. -/
private inductive Expansion (S : Set (α → ℝ)) (n k : ℕ) (b : ℕ → α → ℝ) :
    (α → ℝ) → Prop
  | term {a : α → ℝ} {i : ℕ} : Degree S n a → i < k → Expansion S n k b (a * b i)
  | zero : Expansion S n k b 0
  | add {x y : α → ℝ} :
      Expansion S n k b x → Expansion S n k b y → Expansion S n k b (x + y)
  | smul (c : ℝ) {x : α → ℝ} : Expansion S n k b x → Expansion S n k b (c • x)

variable {b : ℕ → α → ℝ} {k : ℕ}

private theorem Expansion.mono (h : Expansion S n k b f) (hn : n ≤ m) (hk : k ≤ r) :
    Expansion S m r b f := by
  induction h with
  | term ha hi => exact .term (ha.mono hn) (lt_of_lt_of_le hi hk)
  | zero => exact .zero
  | add _ _ ih ik => exact .add ih ik
  | smul a _ ih => exact .smul a ih

private theorem Expansion.scale (h : Expansion S n k b f) (hg : Degree S m g) :
    Expansion S (m+n) k b (g * f) := by
  induction h with
  | term ha hi => rw [← mul_assoc]; exact .term (hg.mul ha) hi
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact .add ih ik
  | smul a _ ih => rw [mul_smul_comm]; exact .smul a ih

private theorem Expansion.shift (h : Expansion S n k (fun i => z^i) f) (d : ℕ) :
    Expansion S n (k+d) (fun i => z^i) (z^d * f) := by
  induction h with
  | @term a i ha hi =>
    change Expansion _ _ _ _ (z ^ d * (a * z ^ i))
    rw [mul_left_comm, ← pow_add]
    exact .term ha (show d+i < k+d by omega)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact .add ih ik
  | smul a _ ih => rw [mul_smul_comm]; exact .smul a ih

private theorem Expansion.pad (h : Expansion S n k (fun i => z^i) (z^k)) (hk : k ≤ B) :
    Expansion S n B (fun i => z^i) (z^B) := by
  have q := h.shift (B-k)
  rw [← pow_add, Nat.sub_add_cancel hk, Nat.add_sub_of_le hk] at q
  exact q

/-- The lower terms of the product of linear factors. -/
private theorem product_expansion (z : α → ℝ) (l : List (α → ℝ))
    (hl : ∀ u ∈ l, Degree S 1 u) :
    Expansion S l.length l.length (fun i => z^i)
      (z ^ l.length - (l.map (fun u => z-u)).prod) := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.map_nil, List.prod_nil, sub_self]
           exact .zero
  | cons u l ih =>
    obtain ⟨hu, ht⟩ : Degree S 1 u ∧ ∀ v ∈ l, Degree S 1 v := by
      exact ⟨hl u List.mem_cons_self, fun v hv => hl v (List.mem_cons_of_mem _ hv)⟩
    have he := ih ht
    have h₁ := (he.shift 1).mono (Nat.le_succ _) le_rfl
    have h₂ := (he.scale hu).mono (show 1+l.length ≤ l.length+1 by omega) (Nat.le_succ _)
    have h₃ : Expansion S (l.length+1) (l.length+1) (fun i => z^i) (u * z^l.length) :=
      .term (hu.mono (by omega)) (Nat.lt_succ_self _)
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    convert (h₁.add (h₂.smul (-1))).add h₃ using 1
    rw [neg_one_smul, pow_succ]
    ring

private theorem select_expansion (l : List (α → ℝ)) (hl : l.length ≤ B)
    (hw : ∀ u ∈ l, Degree S 1 u) (hz : ∀ x, ∃ u ∈ l, z x = u x) :
    Expansion S B B (fun i => z^i) (z^B) := by
  have hp : (l.map (fun u => z-u)).prod = 0 := by
    funext x
    obtain ⟨u,hu,he⟩ := hz x
    have hm : (z - u) ∈ l.map (fun u => z-u) := List.mem_map.mpr ⟨u,hu,rfl⟩
    generalize l.map (fun u => z-u) = L at hm ⊢
    induction L with
    | nil => simp at hm
    | cons v L ih =>
      rw [List.prod_cons, Pi.mul_apply]
      rcases List.mem_cons.mp hm with h|h
      · rw [← h, Pi.sub_apply, he, sub_self, zero_mul]; rfl
      · rw [ih h, Pi.zero_apply, mul_zero]
  have h := product_expansion z l hw
  rw [hp, sub_zero] at h
  exact (h.pad hl).mono hl le_rfl

/-- At filtration level n, multiply each of B generators by any permitted
wire. The coefficients in the next list of generators have degree ≤ B. -/
private def Transition (S : Set (α → ℝ)) (B : ℕ) (z : α → ℝ)
    (b : ℕ → ℕ → α → ℝ) :=
  (∀ n, Expansion S (n*B) B (b n) 1) ∧
  ∀ n, ∀ u ∈ insert z S, ∀ i < B, Expansion S B B (b (n+1)) (u * b n i)

private theorem monic_transition (hB : 2 ≤ B)
    (hr : Expansion S B B (fun i => z^i) (z^B)) :
    Transition S B z (fun _ i => z^i) := by
  constructor
  · intro n
    simpa using (Expansion.term (S:=S) (n:=n*B) (k:=B) (b:=fun i => z^i)
      (Degree.one _) (show 0 < B by omega))
  · intro n u hu i hi
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · change Expansion _ _ _ _ (u * u^i)
      rw [← pow_succ']
      rcases Nat.eq_or_lt_of_le (show i+1 ≤ B by omega) with e|e
      · rw [e]; exact hr
      · simpa using (Expansion.term (S:=S) (n:=B) (k:=B) (b:=fun j => u^j)
          (Degree.one _) e)
    · exact .term ((Degree.wire h).mono (by omega)) hi

private theorem reciprocal_transition {u : α → ℝ} (hB : 2 ≤ B)
    (hu : Degree S 1 u) (hz : u * z = 1) :
    Transition S B z (fun n _ => z^n) := by
  constructor
  · intro n
    have hn : n ≤ n * B := by simpa using Nat.mul_le_mul_left n (show 1 ≤ B by omega)
    have h := Expansion.term (k:=B) (b:=fun _ => z^n)
      ((hu.pow n).mono hn) (show 0 < B by omega)
    simp only [← mul_pow, hz, one_pow] at h
    exact h
  · intro n v hv i hi
    change Expansion S B B (fun _ => z^(n+1)) (v * z^n)
    rcases Set.mem_insert_iff.mp hv with rfl|h
    · rw [← pow_succ']
      simpa using (Expansion.term (S:=S) (n:=B) (k:=B) (b:=fun _ => v^(n+1))
        (Degree.one _) hi)
    · have a := Expansion.term (k:=B) (b:=fun _ => z^(n+1))
        (((Degree.wire h).mul hu).mono hB) hi
      simp only [pow_succ', mul_assoc, ← mul_assoc u z, hz, one_mul] at a
      simpa only [pow_succ'] using a

private theorem Gate.transition (hB : 2 ≤ B) (hg : Gate S B z) :
    ∃ b, Transition S B z b := by
  cases hg with
  | @algebraic r hr hrB hz =>
    refine ⟨_, monic_transition hB ?_⟩
    have h := Expansion.term (b:=fun i => z^i) hz hr
    simp only [pow_zero, mul_one] at h
    exact h.pad hrB
  | select l hl hw hz =>
    exact ⟨_, monic_transition hB (select_expansion l hl hw hz)⟩
  | reciprocal hu hz => exact ⟨_, reciprocal_transition hB hu hz⟩

private theorem expand_degree {v : ℕ → ℕ → α → ℝ}
    (ht : Transition S B z v) (hf : Degree (insert z S) n f) :
    Expansion S (n*B) B (v n) f := by
  induction hf with
  | one r => exact ht.1 r
  | @step r f u hu hp ih =>
    rw [Nat.succ_mul]
    clear hp
    induction ih with
    | @term a i ha hi =>
      rw [mul_left_comm]
      exact (ht.2 r u hu i hi).scale ha
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ik => rw [mul_add]; exact .add ih ik
    | smul a _ ih => rw [mul_smul_comm]; exact .smul a ih
  | add _ _ ih ik => exact .add ih ik
  | smul a _ ih => exact .smul a ih

open Submodule

private theorem mul_span {ι κ : Type} {v : ι → α → ℝ} {w : κ → α → ℝ} (a : α → ℝ)
    (h : ∀ i, v i * a ∈ span ℝ (Set.range w))
    (hf : f ∈ span ℝ (Set.range v)) : f * a ∈ span ℝ (Set.range w) := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ ih ik => rw [add_mul]; exact add_mem ih ik
  | smul c x _ ih => rw [smul_mul_assoc]; exact smul_mem _ c ih

private theorem input_span (h : Degree {t} n f) :
    f ∈ span ℝ (Set.range (fun i : Fin (n+1) => t ^ (i:ℕ))) := by
  induction h with
  | one r =>
    apply subset_span
    exact ⟨⟨0, Nat.zero_lt_succ _⟩, pow_zero _⟩
  | @step r f u hu _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hu
    rw [mul_comm]
    refine mul_span _ ?_ ih
    intro i
    apply subset_span
    exact ⟨i.succ, pow_succ _ _⟩
  | add _ _ ih ik => exact add_mem ih ik
  | smul a _ ih => exact smul_mem _ a ih

/-- A supporting list for every function of degree n has at most
`(n * B^s + 1) * B^s` entries, independently of the input domain. -/
theorem circuit_span (hB : 2 ≤ B) (hc : Circuit t B s S) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → α → ℝ),
      Fintype.card ι = (n * B^s + 1) * B^s ∧
      ∀ f, Degree S n f → f ∈ span ℝ (Set.range v) := by
  induction hc generalizing n with
  | input =>
    exact ⟨Fin (n+1), inferInstance, fun i => t^(i:ℕ), by simp, fun _ h => input_span h⟩
  | @append s S z hc hg ih =>
    obtain ⟨ι,I,v,hv,hf⟩ := ih (n*B)
    obtain ⟨b,hb⟩ := hg.transition hB
    refine ⟨ι × Fin B, inferInstance, fun p => v p.1 * b n p.2.val, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, hv, pow_succ]
      ring
    · intro x hx
      have he := expand_degree hb hx
      clear hx
      induction he with
      | @term a i ha hi =>
        refine mul_span _ ?_ (hf a ha)
        intro j
        exact subset_span ⟨(j,⟨i,hi⟩),rfl⟩
      | zero => exact zero_mem _
      | add _ _ ih ik => exact add_mem ih ik
      | smul c _ ih => exact smul_mem _ c ih

private theorem degree_card (hB : 2 ≤ B) (hD : D = 2 * B ^ (2*s)) :
    (2*D * B^s + 1) * B^s < (D+1)*(D+1) := by
  rw [hD, two_mul s, pow_add]
  have h : 1 ≤ B^s := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_right (B^s) h]

/-- Any D+1 coefficient functions of degree ≤ D, multiplied by powers of
an output up to D, are linearly dependent on the entire domain. -/
theorem graph_basis (hB : 2 ≤ B) (hc : Circuit t B s S) (hg : Degree S 1 g)
    (hD : D = 2 * B ^ (2*s)) (v : Fin (D+1) → α → ℝ) (hv : ∀ i, Degree S D (v i)) :
    ∃ c : Fin (D+1) × Fin (D+1) → ℝ, c ≠ 0 ∧
      ∀ x : α, ∑ ij, c ij * (v ij.1 x * g x ^ (ij.2:ℕ)) = 0 := by
  classical
  obtain ⟨ι,I,b,hcard,hspan⟩ := circuit_span hB hc (2*D)
  let W := span ℝ (Set.range b)
  haveI : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  let w : Fin (D+1) × Fin (D+1) → W := fun ij =>
    ⟨v ij.1 * g ^ (ij.2:ℕ),
      hspan _ (((hv ij.1).mul (hg.pow (ij.2:ℕ))).mono (by omega))⟩
  have hd : ¬ LinearIndependent ℝ w := by
    intro hi
    have hle := hi.fintype_card_le_finrank.trans (finrank_range_le_card b)
    rw [Fintype.card_prod, Fintype.card_fin, hcard] at hle
    exact (Nat.not_le.mpr (degree_card hB hD)) hle
  obtain ⟨c,he,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨c,fun h => hi (congrFun h i),fun x => ?_⟩
  have eq := congrArg (fun y : W => (y : α → ℝ) x) he
  simpa [Submodule.coe_sum, Finset.sum_apply, w] using eq

open Polynomial

private theorem polynomial_of_coeff
    {c : Fin (D+1) × Fin (D+1) → ℝ} (hc0 : c ≠ 0)
    (he : ∀ x : α, ∑ ij, c ij * ((t ^ (ij.1:ℕ)) x * g x ^ (ij.2:ℕ)) = 0) :
    ∃ p : Fin (D+1) → Polynomial ℝ, p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x : α, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  let p : Fin (D+1) → Polynomial ℝ := fun j =>
    ∑ i : Fin (D+1), monomial (i:ℕ) (c (i,j))
  refine ⟨p,?_,?_,?_⟩
  · intro h
    apply hc0
    funext ⟨i,j⟩
    have hj := congrArg (fun w : Polynomial ℝ => w.coeff i) (congrFun h j)
    simpa [p, finset_sum_coeff, coeff_monomial, Fin.val_inj] using hj
  · intro j
    exact natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt))
  · intro x
    have h := he x
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    simpa only [p, eval_finset_sum, eval_monomial, Finset.sum_mul, Pi.pow_apply, mul_assoc] using h

/-- A single bivariate equation with a nonzero coefficient, of degree at
most D in each variable, holding at every point of the graph. -/
theorem graph (hB : 2 ≤ B) (hc : Circuit t B s S) (hg : Degree S 1 g)
    (hD : D = 2 * B ^ (2*s)) :
    ∃ p : Fin (D+1) → Polynomial ℝ, p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x : α, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  obtain ⟨c,hc0,he⟩ := graph_basis hB hc hg hD (fun i => t^(i:ℕ))
    (fun i => (hc.input_degree.pow (i:ℕ)).mono (by omega))
  exact polynomial_of_coeff hc0 he

private theorem path_space (hB : 2 ≤ B) (hk : k ≤ s) (hc : Circuit t B k S) (n : ℕ) :
    ∃ W : Submodule ℝ (α → ℝ), Module.Finite ℝ W ∧
      Module.finrank ℝ W ≤ (n * B^s + 1) * B^s ∧ ∀ f, Degree S n f → f ∈ W := by
  obtain ⟨ι,I,b,hcard,hspan⟩ := circuit_span hB hc n
  refine ⟨span ℝ (Set.range b),Module.Finite.span_of_finite ℝ (Set.finite_range b),?_,hspan⟩
  refine (finrank_range_le_card (R:=ℝ) b).trans ?_
  rw [hcard]
  have hp := Nat.pow_le_pow_right (n:=B) (by omega) hk
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left n hp) 1) hp

private theorem path_card {R : ℕ} (hB : 2 ≤ B) (hD : D = 2 * R * (B^2)^s) :
    R * ((2*D * B^s + 1) * B^s) < (D+1)*(D+1) := by
  rw [hD, ← pow_mul, two_mul s, pow_add]
  have h : 1 ≤ B^s := Nat.one_le_pow _ _ (by omega)
  linarith [Nat.zero_le (R * B^s), Nat.mul_le_mul_left (R * B^s) h]

section Restriction

variable {β : Type} {T : Set (β → ℝ)}

theorem Degree.monoSet {T : Set (α → ℝ)} (h : Degree S n f) (hST : S ⊆ T) :
    Degree T n f := by
  induction h with
  | one => exact .one _
  | step h _ ih => exact .step (hST h) ih
  | add _ _ ih ik => exact .add ih ik
  | smul a _ ih => exact .smul a ih

theorem Degree.compose (h : Degree S n f) (φ : β → α)
    (hST : ∀ u ∈ S, Degree T 1 (u ∘ φ)) :
    Degree T n (f ∘ φ) := by
  induction h with
  | one => exact .one _
  | step hu _ ih => rw [← Nat.add_comm]; exact (hST _ hu).mul ih
  | add _ _ ih ik => exact .add ih ik
  | smul a _ ih => exact .smul a ih

theorem Degree.precomp (h : Degree S n f) (φ : β → α) :
    Degree ((fun u => u ∘ φ) '' S) n (f ∘ φ) :=
  h.compose φ (fun u hu => .wire ⟨u,hu,rfl⟩)

theorem Gate.compose (h : Gate S B z) (φ : β → α)
    (hST : ∀ u ∈ S, Degree T 1 (u ∘ φ)) : Gate T B (z ∘ φ) := by
  cases h with
  | algebraic hr hrB hd => exact .algebraic hr hrB (hd.compose φ hST)
  | select l hl hw hz =>
    refine .select (l.map (fun u => u ∘ φ)) (by simpa using hl) ?_ ?_
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact (hw u hu).compose φ hST
    · intro x
      obtain ⟨u,hu,he⟩ := hz (φ x)
      exact ⟨u ∘ φ,List.mem_map.mpr ⟨u,hu,rfl⟩,he⟩
  | reciprocal hu hz =>
    exact .reciprocal (hu.compose φ hST) (congrArg (fun v => v ∘ φ) hz)

theorem Circuit.precomp (h : Circuit t B s S) (φ : β → α) :
    Circuit (t ∘ φ) B s ((fun f => f ∘ φ) '' S) := by
  induction h with
  | input => rw [Set.image_singleton]; exact .input
  | append _ hg ih =>
    rw [Set.image_insert_eq]
    exact .append ih (hg.compose φ (fun u hu => .wire ⟨u,hu,rfl⟩))

/-- Restriction and affine change of the independent variable do not
require any additional gates. -/
theorem Circuit.rebase (h : Circuit t B s S) (φ : β → α) (x : β → ℝ)
    (hinput : Degree {x} 1 (t ∘ φ)) :
    ∃ T, Circuit x B s T ∧ (∀ k f, Degree S k f → Degree T k (f ∘ φ)) := by
  induction h with
  | input =>
    refine ⟨{x},.input,fun _ _ hf => hf.compose φ ?_⟩
    intro u hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    exact hinput
  | @append s S z _ hg ih =>
    obtain ⟨T,hc,hw⟩ := ih
    refine ⟨insert (z ∘ φ) T, .append hc (hg.compose φ (fun u hu => hw _ u (.wire hu))),
      fun _ _ hf => hf.compose φ ?_⟩
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · exact .wire (Set.mem_insert _ _)
    · exact (hw _ u (.wire hu)).monoSet (Set.subset_insert _ _)

theorem Circuit.rescale (h : Circuit t B s S) (φ : β → α) (x : β → ℝ) (a : ℝ)
    (he : ∀ u, t (φ u) = a * x u) :
    ∃ T, Circuit x B s T ∧ (∀ k f, Degree S k f → Degree T k (f ∘ φ)) := by
  apply h.rebase φ x
  have e : t ∘ φ = a • x := funext he
  rw [e]
  exact .smul a (.wire (Set.mem_singleton _))

end Restriction

variable {ι : Type} [Fintype ι]

/-- No regularity of the sets assigned to paths is needed. Even overlapping
covers are allowed. The dimension of the product of the path spaces is
bounded by the sum of the pathwise dimension bounds. -/
theorem graph_basis_cover {R : ℕ} (hB : 2 ≤ B) (hD : D = 2 * R * (B^2)^s)
    (U : ι → Set α) (hcov : ∀ x, ∃ i, x ∈ U i) (hcard : Fintype.card ι ≤ R)
    (hc : ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
      Degree S 1 (fun x : U i => g x))
    (v : Fin (D+1) → α → ℝ) (hv : ∀ i, Degree {t} D (v i)) :
    ∃ c : Fin (D+1) × Fin (D+1) → ℝ, c ≠ 0 ∧
      ∀ x : α, ∑ ij, c ij * (v ij.1 x * g x ^ (ij.2:ℕ)) = 0 := by
  classical
  let f : Fin (D+1) × Fin (D+1) → α → ℝ := fun ij => v ij.1 * g^(ij.2:ℕ)
  have hspaces (i : ι) : ∃ W : Submodule ℝ (U i → ℝ), Module.Finite ℝ W ∧
      Module.finrank ℝ W ≤ (2*D * B^s+1)*B^s ∧ ∀ ij, (fun x : U i => f ij x) ∈ W := by
    obtain ⟨k,hk,S,hci,hg⟩ := hc i
    obtain ⟨W,hfin,hbound,hw⟩ := path_space hB hk hci (2*D)
    refine ⟨W,hfin,hbound,fun ij => hw _ ?_⟩
    have hi := (hv ij.1).compose (fun x : U i => (x : α)) (T:=S) (by
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact hci.input_degree)
    exact (hi.mul (hg.pow (ij.2:ℕ))).mono (by omega)
  let W := fun i => (hspaces i).choose
  haveI hfin (i : ι) : Module.Finite ℝ (W i) := (hspaces i).choose_spec.1
  let w : Fin (D+1) × Fin (D+1) → (i : ι) → W i :=
    fun ij i => ⟨fun x => f ij x, (hspaces i).choose_spec.2.2 ij⟩
  have hd : ¬ LinearIndependent ℝ w := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Fintype.card_prod,Fintype.card_fin,Module.finrank_pi_fintype] at h
    have hsum := Finset.sum_le_card_nsmul Finset.univ
      (fun i => Module.finrank ℝ (W i)) _ (fun i _ => (hspaces i).choose_spec.2.1)
    rw [Finset.card_univ, smul_eq_mul] at hsum
    exact (Nat.not_le.mpr (path_card hB hD))
      (h.trans (hsum.trans (Nat.mul_le_mul_right _ hcard)))
  obtain ⟨c,he,ij,hij⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨c,fun h => hij (congrFun h ij),?_⟩
  intro x
  obtain ⟨i,hx⟩ := hcov x
  have e := congrArg (fun y : (j : ι) → W j => (y i : U i → ℝ) ⟨x,hx⟩) he
  simpa [Finset.sum_apply, Submodule.coe_sum, w, f] using e

/-- A global polynomial relation for a circuit on each of at most R sets. -/
theorem graph_cover {R : ℕ} (hB : 2 ≤ B) (hD : D = 2 * R * (B^2)^s)
    (U : ι → Set α) (hcov : ∀ x, ∃ i, x ∈ U i) (hcard : Fintype.card ι ≤ R)
    (hc : ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
      Degree S 1 (fun x : U i => g x)) :
    ∃ p : Fin (D+1) → Polynomial ℝ, p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x : α, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  obtain ⟨c,hc0,he⟩ := graph_basis_cover hB hD U hcov hcard hc (fun i => t^(i:ℕ))
    (fun i => ((Degree.wire (Set.mem_singleton t)).pow (i:ℕ)).mono (by omega))
  exact polynomial_of_coeff hc0 he

theorem graph_basis_paths (hB : 2 ≤ B) (hD : D = 2 * (3 * B^2)^s)
    (U : ι → Set α) (hcov : ∀ x, ∃ i, x ∈ U i) (hcard : Fintype.card ι ≤ 3^s)
    (hc : ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
      Degree S 1 (fun x : U i => g x))
    (v : Fin (D+1) → α → ℝ) (hv : ∀ i, Degree {t} D (v i)) :
    ∃ c : Fin (D+1) × Fin (D+1) → ℝ, c ≠ 0 ∧
      ∀ x : α, ∑ ij, c ij * (v ij.1 x * g x ^ (ij.2:ℕ)) = 0 := by
  exact graph_basis_cover (R := 3^s) hB (by rw [hD, mul_pow, mul_assoc]) U hcov hcard hc v hv

/-- A global polynomial relation for a circuit on each of at most 3^s sets. -/
theorem graph_paths (hB : 2 ≤ B) (hD : D = 2 * (3 * B^2)^s)
    (U : ι → Set α) (hcov : ∀ x, ∃ i, x ∈ U i) (hcard : Fintype.card ι ≤ 3^s)
    (hc : ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
      Degree S 1 (fun x : U i => g x)) :
    ∃ p : Fin (D+1) → Polynomial ℝ, p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x : α, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  obtain ⟨c,hc0,he⟩ := graph_basis_paths hB hD U hcov hcard hc (fun i => t^(i:ℕ))
    (fun i => ((Degree.wire (Set.mem_singleton t)).pow (i:ℕ)).mono (by omega))
  exact polynomial_of_coeff hc0 he

section PrimitiveGates

theorem Gate.polynomial (hB : 1 ≤ B) (hf : Degree S B f) : Gate S B f :=
  .algebraic (r:=1) (by decide) hB (by rw [pow_one]; exact hf)

theorem Gate.sum (hB : 1 ≤ B) (l : List (α → ℝ)) (hl : ∀ u ∈ l, Degree S 1 u) :
    Gate S B l.sum := by
  apply Gate.polynomial hB
  apply Degree.mono _ hB
  induction l with
  | nil => exact Degree.const 0 1
  | cons u l ih =>
    rw [List.sum_cons]
    exact .add (hl _ List.mem_cons_self) (ih (fun v h => hl v (List.mem_cons_of_mem _ h)))

theorem Gate.product (hB : 1 ≤ B) (l : List (α → ℝ))
    (hk : l.length ≤ B) (hl : ∀ u ∈ l, Degree S 1 u) : Gate S B l.prod := by
  apply Gate.polynomial hB
  apply Degree.mono _ hk
  clear hk
  induction l with
  | nil => exact .one _
  | cons u l ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact (hl _ List.mem_cons_self).mul (ih (fun v h => hl v (List.mem_cons_of_mem _ h)))

theorem Gate.power (hB : 1 ≤ B) (hf : Degree S 1 f) (hr : r ≤ B) : Gate S B (f^r) :=
  Gate.polynomial hB ((hf.pow r).mono hr)

theorem Gate.absolute (hB : 2 ≤ B) (hf : Degree S 1 f) : Gate S B (fun x => |f x|) := by
  apply Gate.algebraic (r:=2) (by decide) hB
  have he : (fun x => |f x|)^2 = f^2 := by ext; simp
  rw [he]
  exact (hf.pow 2).mono hB

theorem Gate.root (hf : Degree S 1 f) (hr : 0 < r) (hrB : r ≤ B)
    (he : ∀ x, z x ^ r = f x) : Gate S B z := by
  apply Gate.algebraic hr hrB
  have e : z^r = f := funext he
  rw [e]
  exact hf.mono (by omega)

theorem Gate.rootAbs (hf : Degree S 1 f) (hr : 0 < r) (hrB : 2*r ≤ B)
    (he : ∀ x, z x ^ r = |f x|) : Gate S B z := by
  apply Gate.algebraic (r:=2*r) (by omega) hrB
  have e : z^(2*r) = f^2 := by
    funext x
    rw [Pi.pow_apply, Pi.pow_apply, Nat.mul_comm, pow_mul, he, sq_abs]
  rw [e]
  exact (hf.pow 2).mono (by omega)

theorem Gate.inverse (hf : Degree S 1 f) (hn : ∀ x, f x ≠ 0) : Gate S B f⁻¹ :=
  .reciprocal hf (funext (fun x => mul_inv_cancel₀ (hn x)))

theorem Gate.maximum (u : Fin (r+1) → α → ℝ) (hrB : r+1 ≤ B)
    (hu : ∀ i, Degree S 1 (u i)) :
    Gate S B (fun x => (Finset.univ.image (fun i => u i x)).max'
      (Finset.univ_nonempty.image _)) := by
  apply Gate.select (List.ofFn u) (by simpa using hrB)
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hu i
  · intro x
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (fun i => u i x)))
    exact ⟨u i,List.mem_ofFn.mpr ⟨i,rfl⟩,he.symm⟩

end PrimitiveGates

/-- A computation tree of depth at most d. Each gate and each branch
costs one step. The branch may be an arbitrary map to three outcomes,
which includes the sign of any available wire. -/
inductive Tree (B : ℕ) : {α : Type} → ℕ → Set (α → ℝ) → (α → ℝ) → Prop
  | output {α : Type} {d : ℕ} {S : Set (α → ℝ)} {g : α → ℝ} :
      Degree S 1 g → Tree B d S g
  | gate {α : Type} {d : ℕ} {S : Set (α → ℝ)} {g z : α → ℝ} :
      Gate S B z → Tree B d (insert z S) g → Tree B (d+1) S g
  | test {α : Type} {d : ℕ} {S : Set (α → ℝ)} {g : α → ℝ} (branch : α → Fin 3) :
      (∀ i, Tree B d ((fun u => u ∘ (Subtype.val : {x // branch x = i} → α)) '' S)
        (g ∘ Subtype.val)) → Tree B (d+1) S g

variable {d : ℕ}

private def Itinerary (t g : α → ℝ) (B s d : ℕ) (code : α → Fin d → Fin 3) : Prop :=
  ∀ (β : Type) (φ : β → α) (l : Fin d → Fin 3), (∀ x, code (φ x) = l) →
    ∃ k ≤ s+d, ∃ T, Circuit (t ∘ φ) B k T ∧ Degree T 1 (g ∘ φ)

private theorem Tree.itinerary (ht : Tree B d S g) (hc : Circuit t B s S) :
    ∃ code, Itinerary t g B s d code := by
  induction ht generalizing s with
  | @output α d S g hg =>
    exact ⟨fun _ _ => 0, fun _ φ _ _ =>
      ⟨s, Nat.le_add_right _ _, _, hc.precomp φ, hg.precomp φ⟩⟩
  | @gate α d S g z hz _ ih =>
    obtain ⟨code,hcode⟩ := ih (hc.append hz)
    refine ⟨fun x => Fin.cons (α:=fun _ => Fin 3) 0 (code x), ?_⟩
    intro β φ l hl
    obtain ⟨k,hk,T,hw,hg⟩ := hcode β φ (fun j => l j.succ) (by
      intro x
      funext j
      simpa using congrFun (hl x) j.succ)
    exact ⟨k,by omega,T,hw,hg⟩
  | @test α d S g branch _ ih =>
    have hor (i : Fin 3) := ih i (hc.precomp (Subtype.val : {x // branch x = i} → α))
    let code := fun i => (hor i).choose
    refine ⟨fun x => Fin.cons (α:=fun _ => Fin 3) (branch x) (code (branch x) ⟨x,rfl⟩), ?_⟩
    intro β φ l hl
    have hbr (x : β) : branch (φ x) = l 0 := by simpa using congrFun (hl x) 0
    let φ' := fun x : β => (⟨φ x,hbr x⟩ : {y // branch y = l 0})
    have hcst (x : β) : code (l 0) (φ' x) = fun j => l j.succ := by
      have he (i : Fin 3) (hi : branch (φ x) = i) :
          code i ⟨φ x,hi⟩ = code (branch (φ x)) ⟨φ x,rfl⟩ := by subst i; rfl
      unfold φ'
      rw [he _ (hbr x)]
      funext j
      simpa using congrFun (hl x) j.succ
    obtain ⟨k,hk,T,hw,hg⟩ := (hor (l 0)).choose_spec β φ' _ hcst
    exact ⟨k,by omega,T,hw,hg⟩

theorem Tree.cover (h : Tree B s {t} g) :
    ∃ U : (Fin s → Fin 3) → Set α, (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
        Degree S 1 (fun x : U i => g x) := by
  obtain ⟨code,hc⟩ := h.itinerary Circuit.input
  refine ⟨fun i => {x | code x = i}, fun x => ⟨code x,rfl⟩,fun i => ?_⟩
  obtain ⟨k,hk,T,hw,hg⟩ := hc {x // code x = i} Subtype.val i (fun x => x.property)
  exact ⟨k,by omega,T,hw,hg⟩

theorem Tree.graph (hB : 2 ≤ B) (h : Tree B s {t} g) (hD : D = 2 * (3 * B^2)^s) :
    ∃ p : Fin (D+1) → Polynomial ℝ, p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x : α, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  obtain ⟨U,hcov,hc⟩ := h.cover
  exact graph_paths hB hD U hcov (by simp) hc

end Separation.Graph
