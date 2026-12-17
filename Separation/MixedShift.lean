import Separation.ShiftExact

/-!
Finite Boolean switching for exact Gaussian mean shift. Each frozen trace
has its own totalized elementary program. Only the selected trace must
match the target. Allowing different programs on each branch relaxes fixed
wiring. Neither the selection function nor its fibres need be measurable.
-/
noncomputable section
namespace Separation.Shift
open Filter Topology Real

variable {δ κ : Type} {m n : ℕ}

/-- The bits can index arbitrary totalized programs. Lean's total functions
allow inverses and logs away from their original domains after freezing.
Only agreement on the set actually assigned to each program is used. -/
def switchedCounts (F : κ → (δ → ℝ) → ℝ) : Set ℕ :=
  {m | ∃ b : ℕ, ∃ tag : (δ → ℝ) → Fin b → Bool, ∃ C : Set ℝ, C.Finite ∧
    ∃ g : (Fin b → Bool) → Fin m → (δ → ℝ) → ℝ,
    ∃ out : (Fin b → Bool) → κ → (δ → ℝ) → ℝ,
      (∀ a, Program C (g a)) ∧ (∀ a k, Elementary C (Set.range (g a)) (out a k)) ∧
      ∀ z, (∀ i, |z i| ≤ 1) → ∀ k, out (tag z) k z = F k z}

theorem ordinary_subset (F : κ → (δ → ℝ) → ℝ) : callCounts F ⊆ switchedCounts F := by
  rintro m ⟨C,hC,g,hg,out,ho,he⟩
  exact ⟨0,fun _ _ => false,C,hC,fun _ => g,fun _ => out,fun _ => hg,
    fun _ => ho,fun z hz k => he k z hz⟩

/-- Equality of each pair of continuous functions stabilizes locally after
shrinking an arbitrary open set. This is applied only to finitely many pairs. -/
private theorem stable {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (h : LocallyOnOpen (fun x => ContinuousAt f x ∧ ContinuousAt g x)) :
    LocallyOnOpen (fun x => f x = g x → ∀ᶠ y in 𝓝 x, f y = g y) := by
  apply h.split (fun x => f x ≠ g x)
  · intro x hc hx
    exact ((hc.1.sub hc.2).eventually_ne (sub_ne_zero.mpr hx)).mono
      (fun _ hne => sub_ne_zero.mp hne)
  · exact fun _ _ hne he => (hne he).elim
  · exact fun _ _ hne _ => hne.mono fun _ he => not_not.mp he

variable [DecidableEq δ] [Fintype δ] [Fintype κ]

/-- A branch of a finite cover that agrees on a nonempty open region.
The conclusion imposes no condition on which branch was actually selected
at the other points of that region. -/
theorem extract_open {F : κ → (δ → ℝ) → ℝ}
    (hF : LocallyOnOpen (fun x => ∀ k, ContinuousAt (F k) x))
    (hm : m ∈ switchedCounts F) :
    ∃ C : Set ℝ, C.Finite ∧ ∃ g : Fin m → (δ → ℝ) → ℝ, Program C g ∧
    ∃ out : κ → (δ → ℝ) → ℝ, (∀ k, Elementary C (Set.range g) (out k)) ∧
      ∃ U : Set (δ → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ z ∈ U, ∀ i, |z i| < 1/2) ∧
      ∀ k z, z ∈ U → out k z = F k z := by
  obtain ⟨b,tag,C,hC,g,out,hg,ho,he⟩ := hm
  have hs : LocallyOnOpen (fun x => ∀ a k, out a k x = F k x →
      ∀ᶠ y in 𝓝 x, out a k y = F k y) := by
    apply LocallyOnOpen.finite
    intro a
    apply LocallyOnOpen.finite
    intro k
    exact stable ((((hg a).regular_outputs (ho a)).and hF).mono
      fun _ hr => ⟨(hr.1 k).1,hr.2 k⟩)
  let U : Set (δ → ℝ) := {z | ∀ i, |z i| < 1/2}
  have hU : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).abs continuous_const
  have hne : U.Nonempty := ⟨fun _ => 0,fun _ => by norm_num⟩
  obtain ⟨V,hsu,_,⟨x,hx⟩,hv⟩ := hs U hU hne
  have hxu := hsu hx
  have heq : ∀ᶠ y in 𝓝 x, ∀ k, out (tag x) k y = F k y :=
    eventually_all.mpr fun k => hv x hx (tag x) k
      (he x (fun i => (hxu i).le.trans (by norm_num)) k)
  obtain ⟨W,hw,hop,hxw⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hxu) heq)
  exact ⟨C,hC,g (tag x),hg _,out (tag x),ho _,W,hop,⟨x,hxw⟩,
    fun _ h => (hw h).1,fun k _ h => (hw h).2 k⟩

theorem switched_free_minimum [NeZero n] :
    IsLeast (switchedCounts (freeRow (n:=n))) (n*(n-1)) := by
  refine ⟨ordinary_subset _ free_minimum.1, ?_⟩
  intro m hm
  let b : Fin n := 0
  have hr := (free_program b).regular_outputs (out:=freeRow) (fun i => (free_readout b i).2)
  obtain ⟨C,hC,g,hg,out,ho,U,hU,hn,hu,he⟩ :=
    extract_open (hr.mono fun _ h k => (h k).1) hm
  rw [← free_card b]
  exact program_lower_open hC.countable hg ho freeRow U hU hn hu he
    (freeExponent b) (free_generic b) (free_homogeneous b) (free_recover b)

theorem switched_tied_minimum [NeZero n] :
    IsLeast (switchedCounts (fun i : Fin n => fun z : Fin n → ℝ => row (z i) z))
      (n.choose 2) := by
  refine ⟨ordinary_subset _ tied_minimum.1, ?_⟩
  intro m hm
  let F := fun i : Fin n => fun z : Fin n → ℝ => row (z i) z
  have hr := (tied_program n).regular_outputs (out:=F) (fun i => (tied_readout i).2)
  obtain ⟨C,hC,g,hg,out,ho,U,hU,hn,hu,he⟩ :=
    extract_open (hr.mono fun _ h k => (h k).1) hm
  rw [← tied_card]
  exact program_lower_open hC.countable hg ho F U hU hn hu he
    tiedExponent tied_generic tied_scaling tied_recover

end Separation.Shift
