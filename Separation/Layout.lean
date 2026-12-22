import Separation.Construct
import Separation.Diagonal

/-!
An arithmetic sublanguage for the upper bound. Every node of this core
has a position and a parent set. Extending the reverse ordered list shifts
all old positions by one. The zero position designates the new vertex.
-/
noncomputable section
namespace Separation.Layout
open Dag Channel
variable {α : Type} {H m s B κ : ℕ} {x : α → Fin H → ℝ}
  {W : Values α} {u v : α → ℝ}

abbrev Edges (m : ℕ) := Fin m → Fin m → Prop

def extend {m : ℕ} (E : Edges m) (P : Fin m → Prop) : Edges (m+1) := fun i j =>
  (∃ a, i = a.succ ∧ j = 0 ∧ P a) ∨
  ∃ a b, i = a.succ ∧ j = b.succ ∧ E a b

/-- A reverse topological order with exactly the last H positions as sources. -/
def Ordered (H : ℕ) {m : ℕ} (E : Edges m) : Prop :=
  H ≤ m ∧ (∀ i j, E i j → j.val < i.val) ∧
    ∀ j, (∃ i, E i j) ↔ j.val + H < m

theorem Ordered.extend {E : Edges m} (he : Ordered H E) {P : Fin m → Prop}
    (hp : ∃ i, P i) : Ordered H (extend E P) := by
  obtain ⟨hm,ho,hs⟩ := he
  refine ⟨by omega,?_,?_⟩
  · rintro _ _ (⟨a,rfl,rfl,_⟩|⟨a,b,rfl,rfl,h⟩)
    · simp
    · simpa using ho a b h
  · intro j
    constructor
    · rintro ⟨_,⟨a,rfl,rfl,_⟩|⟨a,b,rfl,rfl,h⟩⟩
      · simpa using Nat.lt_succ_of_le hm
      · have h₁ := (hs b).mp ⟨a,h⟩
        rw [Fin.val_succ]; omega
    · intro h
      cases j using Fin.cases with
      | zero =>
        obtain ⟨a,ha⟩ := hp
        exact ⟨a.succ,Or.inl ⟨a,rfl,rfl,ha⟩⟩
      | succ b =>
        rw [Fin.val_succ] at h
        obtain ⟨a,ha⟩ := (hs b).mpr (by omega)
        exact ⟨a.succ,Or.inr ⟨a,b,rfl,rfl,ha⟩⟩

inductive Arithmetic (x : α → Fin H → ℝ) :
    (s : ℕ) → (W : Values α) → Edges W.length → Prop where
  | input : Arithmetic x 0 (source x id) (fun _ _ => False)
  | constant {s} {W : Values α} {E : Edges W.length} (j : Fin W.length) (c : ℝ) : Arithmetic x s W E →
      Arithmetic x (s+1) ((fun _ => c) :: W) (extend E (· = j))
  | copy {s} {W : Values α} {E : Edges W.length} (j : Fin W.length) : Arithmetic x s W E →
      Arithmetic x (s+1) (W.get j :: W) (extend E (· = j))
  | add {s} {W : Values α} {E : Edges (W.length+1)} {u : α → ℝ} (j : Fin W.length) : Arithmetic x s (u :: W) E →
      Arithmetic x (s+1) ((u + W.get j) :: u :: W) (extend (m := W.length+1) E (fun i => i = 0 ∨ i = j.succ))
  | mul {s} {W : Values α} {E : Edges (W.length+1)} {u : α → ℝ} (j : Fin W.length) : Arithmetic x s (u :: W) E →
      Arithmetic x (s+1) ((u * W.get j) :: u :: W) (extend (m := W.length+1) E (fun i => i = 0 ∨ i = j.succ))

theorem Arithmetic.order {E : Edges W.length} (h : Arithmetic x s W E) : Ordered H E := by
  induction h with
  | input => simp [Ordered, source]
  | constant j _ _ ih | copy j _ ih => exact ih.extend ⟨j,rfl⟩
  | add j _ ih | mul j _ ih => exact ih.extend ⟨j.succ,Or.inr rfl⟩

theorem Arithmetic.run {E : Edges W.length} (h : Arithmetic x s W E)
    (hb : 2 ≤ B) (hk : 2 ≤ κ) : Run x id B κ s W := by
  induction h with
  | input => exact .input
  | constant j c _ ih => exact ih.constant hb hk c (List.get_mem _ j)
  | copy j _ ih => exact ih.copy hb hk (List.get_mem _ j)
  | add j _ ih => exact ih.add hb hk (List.get_mem _ j)
  | mul j _ ih => exact ih.mul hb hk (List.get_mem _ j)

def Core (x : α → Fin H → ℝ) (s : ℕ) (W : Values α) := ∃ E, Arithmetic x s W E

theorem Core.constant (h : Core x s W) (c : ℝ) (hu : u ∈ W) :
    Core x (s+1) ((fun _ => c) :: W) := by
  obtain ⟨E,he⟩ := h
  obtain ⟨j,_⟩ := List.mem_iff_get.mp hu
  exact ⟨_,he.constant j c⟩

theorem Core.copy (h : Core x s W) (hu : u ∈ W) : Core x (s+1) (u :: W) := by
  obtain ⟨E,he⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨_,he.copy j⟩

theorem Core.add (h : Core x s (u :: W)) (hv : v ∈ W) :
    Core x (s+1) ((u+v) :: u :: W) := by
  obtain ⟨E,he⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨_,he.add j⟩

theorem Core.mul (h : Core x s (u :: W)) (hv : v ∈ W) :
    Core x (s+1) ((u*v) :: u :: W) := by
  obtain ⟨E,he⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨_,he.mul j⟩

theorem Core.power (h : Core x s W) (hu : u ∈ W)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ r T, Core x r T ∧ r ≤ s + 3 * Nat.log 2 n ∧ W ⊆ T ∧ u^n ∈ T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨s,W,h,Nat.le_add_right _ _,List.Subset.refl _,by simpa [h1]⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨k,T,hT,hr,hsub,hf⟩ := ih (n/2) (by omega) (by omega)
    have hsq := (hT.copy hf).mul hf
    rw [← pow_add] at hsq
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn2]
    by_cases he : n % 2 = 0
    · rw [show n/2 + n/2 = n by omega] at hsq
      exact ⟨k+2,_,hsq,by omega,fun _ hw =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hw)),by simp⟩
    · have hmul := hsq.mul (List.mem_cons_of_mem _ (hsub hu))
      rw [← pow_succ, show n/2 + n/2 + 1 = n by omega] at hmul
      exact ⟨k+3,_,hmul,by omega,fun _ hw => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hw))),by simp⟩

theorem Core.complement_power (h : Core x s W) (hu : u ∈ W)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ r T, Core x r T ∧ r ≤ s + 4 + 3 * Nat.log 2 n ∧ W ⊆ T ∧
      (fun p => (1-u p)^n) ∈ T := by
  have h₁ := (h.constant (-1) hu).mul hu
  have h₂ := (h₁.constant 1 List.mem_cons_self).add List.mem_cons_self
  obtain ⟨r,T,hT,hr,hsub,hf⟩ := h₂.power List.mem_cons_self n hn
  refine ⟨r,T,hT,hr,?_,?_⟩
  · intro w hw
    exact hsub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hw))))
  · convert hf using 1
    ext p
    simp [sub_eq_add_neg]
end Separation.Layout
