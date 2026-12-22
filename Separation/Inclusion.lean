import Separation.Witness

/-! Inclusion of the connected upper witnesses in the DAG relaxation. -/
noncomputable section
namespace Separation.Layout
open Overview Dag Graph
variable {H n B κ l s : ℕ} {η : ℝ}
  {α : Type} {d : ℕ} {x : α → Fin d → ℝ} {ρ : Channel.Lift d l}

private theorem suffix_parents (T : Values α) {W : Values α} (u : α → ℝ)
    {v : α → ℝ} (hv : v ∈ W) :
    ∃ p : Parents (T ++ u :: W) 2, p.val 0 = u ∧ p.val 1 = v := by
  induction T with
  | nil =>
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
    let f : Fin 2 → Fin (W.length+1) := fun i => if i = 0 then 0 else j.succ
    have hi : Function.Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f]
      exact Ne.symm j.succ_ne_zero
    exact ⟨⟨by decide,f,hi,Set.univ,fun _ => Set.mem_univ _⟩,rfl,hj⟩
  | cons a T ih =>
    obtain ⟨p,h0,h1⟩ := ih
    have hi : Function.Injective (fun i => (p.index i).succ) := by
      intro i j h
      apply p.inj
      simpa using h
    exact ⟨⟨by decide,fun i => (p.index i).succ,hi,Set.univ,fun _ => Set.mem_univ _⟩,h0,h1⟩

private theorem products {W : Values α} {u : α → ℝ}
    (hb : 2 ≤ B) (hk : 2 ≤ κ) (h : Run x ρ B κ s (u :: W))
    (v : Fin H → α → ℝ) (hv : ∀ i, v i ∈ W) (U : Finset (Fin H)) :
    ∃ T, Run x ρ B κ (s + U.card) (T ++ u :: W) ∧ ∀ i ∈ U, u * v i ∈ T := by
  induction U using Finset.induction_on with
  | empty => exact ⟨[],by simpa,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨T,hT,hw⟩ := ih
    obtain ⟨p,h₀,h₁⟩ := suffix_parents T u (hv i)
    have h0 : Degree (Set.range p.val) 1 (p.val 0) := .wire ⟨0,rfl⟩
    have h1 : Degree (Set.range p.val) 1 (p.val 1) := .wire ⟨1,rfl⟩
    have he : (fun a : Fin 2 → ℝ => a 0 * a 1) ∘ p.args = u * v i :=
      congrArg₂ (·*·) h₀ h₁
    refine ⟨(u * v i) :: T,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc,List.cons_append,← he]
      exact hT.paid p _ hk (Gate.polynomial (by omega) ((h0.mul h1).mono hb))
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hw j hj)

theorem witnessed_subset (hH : 0 < H) (hb : 2 ≤ B) (hk : 2 ≤ κ) :
    witnessed H η n ⊆ costs B κ H η n := by
  rintro m ⟨s,W,E,j,h,rfl,hr,_⟩
  let p : Parents W W.length :=
    ⟨hH.trans_le h.order.1,id,Function.injective_id,Set.univ,fun _ => Set.mem_univ _⟩
  have ht := (h.run hb hk).test p testGate
  have hc := ht.constant hb hk (399/400) List.mem_cons_self
  obtain ⟨T,hT,ht'⟩ := products hb hk hc (fun i => W.get (j i))
    (fun i => List.mem_cons_of_mem _ (List.get_mem _ (j i))) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hT
  refine ⟨H,hH,id,_,_,fun i x => value W j x (.out i),hT,?_,?_,hr⟩
  · rw [Channel.cost_eq]; omega
  · intro i
    exact List.mem_append.mpr (Or.inl (ht' i (Finset.mem_univ i)))
end Separation.Layout
