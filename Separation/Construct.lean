import Separation.Dag
import Mathlib.Tactic.FinCases

/-! Binary powering as an extension of an existing DAG. Each binary gate
reads distinct positions in the wire list. A square uses a paid copy. -/
noncomputable section
namespace Separation.Dag
open Graph Channel
variable {α : Type} {d l s r B κ : ℕ} {x : α → Fin d → ℝ}
  {ρ : Lift d l} {W : Values α} {u v : α → ℝ}

private theorem one_parent (hu : u ∈ W) :
    ∃ p : Parents W 1, p.val 0 = u := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
  exact ⟨⟨by decide,fun _ => i, fun _ _ _ => Subsingleton.elim _ _, Set.univ,
    fun _ => Set.mem_univ _⟩,hi⟩

private theorem two_parents (u : α → ℝ) (hv : v ∈ W) :
    ∃ p : Parents (u :: W) 2, p.val 0 = u ∧ p.val 1 = v := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
  let f : Fin 2 → Fin (W.length+1) := fun i => if i = 0 then 0 else j.succ
  have hi : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f]
    exact Ne.symm j.succ_ne_zero
  exact ⟨⟨by decide, f, hi, Set.univ, fun _ => Set.mem_univ _⟩,rfl,hj⟩

theorem Run.constant (h : Run x ρ B κ s W) (hb : 2 ≤ B) (hk : 2 ≤ κ)
    (c : ℝ) (hu : u ∈ W) : Run x ρ B κ (s+1) ((fun _ => c) :: W) := by
  obtain ⟨p,_⟩ := one_parent hu
  exact h.paid p (fun _ => c) (by omega) (Gate.polynomial (by omega) (.const c B))

theorem Run.copy (h : Run x ρ B κ s W) (hb : 2 ≤ B) (hk : 2 ≤ κ)
    (hu : u ∈ W) : Run x ρ B κ (s+1) (u :: W) := by
  obtain ⟨p,rfl⟩ := one_parent hu
  have hw : Degree (Set.range p.val) 1 (p.val 0) := .wire ⟨0,rfl⟩
  exact h.paid p (fun a => a 0) (by omega) (Gate.polynomial (by omega) (hw.mono (by omega)))

theorem Run.add (h : Run x ρ B κ s (u :: W)) (hb : 2 ≤ B) (hk : 2 ≤ κ)
    (hv : v ∈ W) : Run x ρ B κ (s+1) ((u+v) :: u :: W) := by
  obtain ⟨p,h₀,h₁⟩ := two_parents u hv
  have h0 : Degree (Set.range p.val) 1 (p.val 0) := .wire ⟨0,rfl⟩
  have h1 : Degree (Set.range p.val) 1 (p.val 1) := .wire ⟨1,rfl⟩
  have he : (fun a : Fin 2 → ℝ => a 0 + a 1) ∘ p.args = u + v :=
    congrArg₂ (·+·) h₀ h₁
  rw [← he]
  exact h.paid p _ hk (Gate.polynomial (by omega) ((h0.add h1).mono (by omega)))

theorem Run.mul (h : Run x ρ B κ s (u :: W)) (hb : 2 ≤ B) (hk : 2 ≤ κ)
    (hv : v ∈ W) : Run x ρ B κ (s+1) ((u*v) :: u :: W) := by
  obtain ⟨p,h₀,h₁⟩ := two_parents u hv
  have h0 : Degree (Set.range p.val) 1 (p.val 0) := .wire ⟨0,rfl⟩
  have h1 : Degree (Set.range p.val) 1 (p.val 1) := .wire ⟨1,rfl⟩
  have he : (fun a : Fin 2 → ℝ => a 0 * a 1) ∘ p.args = u * v :=
    congrArg₂ (·*·) h₀ h₁
  rw [← he]
  exact h.paid p _ hk (Gate.polynomial (by omega) ((h0.mul h1).mono hb))

theorem Run.power (h : Run x ρ B κ s W) (hb : 2 ≤ B) (hk : 2 ≤ κ) (hu : u ∈ W)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ r T, Run x ρ B κ r T ∧ r ≤ s + 4 * Nat.log 2 n ∧ W ⊆ T ∧ u^n ∈ T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨s,W,h,Nat.le_add_right _ _,List.Subset.refl _,by simpa [h1]⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨k,T,hT,hr,hsub,hf⟩ := ih (n/2) (by omega) (by omega)
    have hsq := (hT.copy hb hk hf).mul hb hk hf
    rw [← pow_add] at hsq
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn2]
    by_cases he : n % 2 = 0
    · rw [show n/2 + n/2 = n by omega] at hsq
      exact ⟨k+2,_,hsq,by omega,fun _ hw =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hw)),by simp⟩
    · have hmul := hsq.mul hb hk (List.mem_cons_of_mem _ (hsub hu))
      rw [← pow_succ, show n/2 + n/2 + 1 = n by omega] at hmul
      exact ⟨k+3,_,hmul,by omega,fun _ hw => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hw))),by simp⟩

theorem Run.scaled_power (h : Run x ρ B κ s W) (hb : 2 ≤ B) (hk : 2 ≤ κ) (hu : u ∈ W)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ r T, Run x ρ B κ r T ∧ r ≤ s + 6 + 4 * Nat.log 2 n ∧ W ⊆ T ∧
      (fun p => (399/400)*(1-u p)^n) ∈ T := by
  have h₁ := (h.constant hb hk (-1) hu).mul hb hk hu
  have h₂ := (h₁.constant hb hk 1 List.mem_cons_self).add hb hk List.mem_cons_self
  obtain ⟨r,T,hT,hr,hsub,hf⟩ := h₂.power hb hk List.mem_cons_self n hn
  have h₃ := (hT.constant hb hk (399/400) hf).mul hb hk hf
  refine ⟨_,_,h₃,by omega,?_,?_⟩
  · intro w hw
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hw))))))
  · apply List.mem_cons.mpr
    left
    ext p
    simp [sub_eq_add_neg]
end Separation.Dag
