import Separation.MixedMean

/-!
Ordered lists of vertices, represented by their values on an arbitrary domain.
A source list is followed in topological order by zero-cost predicates and paid
gates. New vertices are pushed on the front. Each decoration has an ordered
injection of the parents, an evaluation domain and a compatibility proof.
For lower bounds we may take any output index, and drop connectedness.
-/
noncomputable section
namespace Separation.Dag
open Channel Mixed Graph
variable {α : Type} {d l κ B r s : ℕ}
abbrev Values (α : Type) := List (α → ℝ)

def source (x : α → Fin d → ℝ) (π : Lift d l) : Values α :=
  List.ofFn (fun i a => x a (π i))

structure Parents (W : Values α) (r : ℕ) where
  pos : 0 < r
  index : Fin r → Fin W.length
  inj : Function.Injective index
  dom : Set (Fin r → ℝ)
  comp : ∀ a, (fun i => W.get (index i) a) ∈ dom

variable {W : Values α}
def Parents.val (p : Parents W r) (i : Fin r) := W.get (p.index i)
def Parents.args (p : Parents W r) (a : α) (i : Fin r) := p.val i a
theorem Parents.mem (p : Parents W r) (i : Fin r) : p.val i ∈ W := List.get_mem _ _

/-- Identities at the lifted sources. A gate's function only matters on its
declared domain. The algebraic condition uses precisely its parent values. -/
inductive Run (x : α → Fin d → ℝ) (π : Lift d l) (B κ : ℕ) : ℕ → Values α → Prop where
 | input : Run x π B κ 0 (source x π)
 | test {m T a} (p : Parents T a) (f : (Fin a → ℝ) → Bool) :
    Run x π B κ m T → Run x π B κ m (wire (f ∘ p.args) :: T)
 | paid {m T a} (p : Parents T a) (f : (Fin a → ℝ) → ℝ) :
    Run x π B κ m T → a ≤ κ → Gate (Set.range p.val) B (f ∘ p.args) →
      Run x π B κ (m+1) ((f ∘ p.args) :: T)

variable {x : α → Fin d → ℝ} {π : Lift d l}

theorem Run.factors (h : Run x π B κ s W) (a b : α)
    (he : ∀ i, x a (π i) = x b (π i)) : ∀ u ∈ W, u a = u b := by
  induction h with
  | input =>
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact he i
  | test p f _ ih =>
    have ha : p.args a = p.args b := funext fun i => ih _ (p.mem i)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [wire,ha]
    · exact ih _ hu
  | paid p f _ _ _ ih =>
    have ha : p.args a = p.args b := funext fun i => ih _ (p.mem i)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [ha]
    · exact ih _ hu

def Covered (S : Set (α → ℝ)) (W : Values α) :=
  ∀ u ∈ W, u ∈ S ∨ ∃ b : α → Bool, u = wire b

private theorem bits {S : Set (α → ℝ)} (p : Parents W r)
    (hc : Covered S W) (hk : r ≤ κ) :
    ∃ b : Fin κ → α → Bool, ∀ i, p.val i ∈ S ∨ p.val i = wire (b (Fin.castLE hk i)) := by
  have H (i : Fin r) : ∃ b : α → Bool, p.val i ∈ S ∨ p.val i = wire b := by
    rcases hc _ (p.mem i) with hu|⟨b,hb⟩
    · exact ⟨fun _ => false,Or.inl hu⟩
    · exact ⟨b,Or.inr hb⟩
  choose b hb using H
  refine ⟨fun i => if hi : i.val < r then b ⟨i.val,hi⟩ else fun _ => false,fun i => ?_⟩
  simpa using hb i

theorem Run.erase (h : Run x π B κ s W) :
    ∃ S, Eval x π B κ s S ∧ Covered S W := by
  induction h with
  | input =>
    refine ⟨_,.input,?_⟩
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact Or.inl ⟨i,rfl⟩
  | test p f _ ih =>
    obtain ⟨S,hs,hc⟩ := ih
    refine ⟨S,hs,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact Or.inr ⟨_,rfl⟩
    · exact hc _ hu
  | paid p f _ hk hg ih =>
    obtain ⟨S,hs,hc⟩ := ih
    obtain ⟨b,hb⟩ := bits p hc hk
    refine ⟨_,Eval.step (z:=f ∘ p.args) b hs ?_,?_⟩
    · apply hg.compose id
      rintro _ ⟨i,rfl⟩
      apply Degree.wire
      rcases hb i with hu|hu
      · exact Or.inl hu
      · exact Or.inr ⟨_,hu.symm⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Or.inl (Set.mem_insert _ _)
      · exact (hc _ hu).imp_left (Set.mem_insert_of_mem _)

theorem Run.scalar {π : Lift 1 l} {t g : α → ℝ}
    (h : Run (fun a _ => t a) π B κ s W) (hl : 0 < l) (hout : g ∈ W) :
    Scalar t π B κ s g := by
  obtain ⟨S,hs,hc⟩ := h.erase
  refine ⟨hl,S,hs,?_⟩
  rcases hc g hout with hg|⟨b,rfl⟩
  · exact ⟨fun _ => false,.wire (Set.mem_insert_of_mem _ hg)⟩
  · exact ⟨b,.wire (Set.mem_insert _ _)⟩

open MixedMean
def raw {n : ℕ} (a : In n) (i : Fin n) : ℝ := wire (fun y => y i) a

theorem Run.registers {T : Values (In d)} (h : Run raw π B κ s T) :
    ∃ S, Registers d κ s S ∧ Covered S T := by
  induction h with
  | input =>
    refine ⟨_,.start,?_⟩
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact Or.inr ⟨fun a => a (π i),rfl⟩
  | test p f _ ih =>
    obtain ⟨S,hs,hc⟩ := ih
    refine ⟨S,hs,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact Or.inr ⟨_,rfl⟩
    · exact hc _ hu
  | paid p f _ hk _ ih =>
    obtain ⟨S,hs,hc⟩ := ih
    obtain ⟨b,hb⟩ := bits p hc hk
    refine ⟨_,Registers.step (z:=f ∘ p.args) b hs ?_,?_⟩
    · intro a c hw he
      apply congrArg f
      funext i
      change p.val i a = p.val i c
      rcases hb i with hu|hu
      · exact hw _ hu
      · rw [hu]
        simp [wire,he]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Or.inl (Set.mem_insert _ _)
      · exact (hc _ hu).imp_left (Set.mem_insert_of_mem _)

theorem Run.mean_lower {q : ℕ} {π : Lift (2^q) l} {T : Values (In (2^q))}
    (h : Run raw π B κ s T) (hout : Grid.mean ∈ T) :
    2^q ≤ l ∧ q ≤ κ*s ∧ 2^q + s ≤ cost π s := by
  apply MixedMean.lower
  · intro a b he
    exact h.factors a b (fun i => by simp [raw,wire,he]) _ hout
  obtain ⟨S,hs,hc⟩ := h.registers
  refine ⟨S,hs,?_⟩
  rcases hc _ hout with hg|⟨b,hb⟩
  · exact ⟨fun _ => false,fun _ _ he _ => he _ hg⟩
  · refine ⟨b,fun a c _ he => ?_⟩
    rw [hb]
    simp [wire,he]

end Separation.Dag
