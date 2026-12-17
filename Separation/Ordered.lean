import Separation.Channel

/-! Constructive upper bounds with a single paid input row. A list is a
reverse topological ordering of the vertices. The binary rules use the head
vertex and a vertex in the tail. These are distinct even at equal values. -/
noncomputable section
namespace Separation.Ordered
open Channel Mixed

abbrev Val := ℝ → ℝ
inductive Program : ℕ → List Val → Prop where
  | input : Program 0 [id]
  | constant {m W u} (c : ℝ) : Program m W → u ∈ W →
      Program (m+1) ((fun _ => c) :: W)
  | copy {m W u} : Program m W → u ∈ W → Program (m+1) (u :: W)
  | add {m W u v} : Program m (u :: W) → v ∈ W →
      Program (m+1) ((u+v) :: u :: W)
  | mul {m W u v} : Program m (u :: W) → v ∈ W →
      Program (m+1) ((u*v) :: u :: W)

variable {m : ℕ} {W : List Val} {f : Val}

theorem power (h : Program m W) (hf : f ∈ W) (n : ℕ) (hn : 1 ≤ n) :
    ∃ r T, Program r T ∧ r ≤ m + 4 * Nat.log 2 n ∧ W ⊆ T ∧ f^n ∈ T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨m,W,h,Nat.le_add_right _ _,List.Subset.refl _,by simpa [h1]⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨k,T,hT,hk,hsub,hf'⟩ := ih (n/2) (by omega) (by omega)
    have hsq := (hT.copy hf').mul hf'
    rw [← pow_add] at hsq
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn2]
    by_cases he : n % 2 = 0
    · rw [show n/2 + n/2 = n by omega] at hsq
      exact ⟨k+2,_,hsq,by omega,fun _ hu =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hu)),by simp⟩
    · have hmul := hsq.mul (List.mem_cons_of_mem _ (hsub hf))
      rw [← pow_succ, show n/2 + n/2 + 1 = n by omega] at hmul
      exact ⟨k+3,_,hmul,by omega,fun _ hu => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hu))),by simp⟩

theorem power_wired (n : ℕ) (hn : 1 ≤ n) :
    ∃ s T, Program s T ∧ cost (id : Lift 1 1) s ≤ 5 + 4*Nat.log 2 n ∧
      (fun p : ℝ => (1-p)^n) ∈ T := by
  have h := (Program.input.constant (-1) (List.mem_singleton_self id)).mul
    (List.mem_singleton_self id)
  have h' := (h.constant 1 List.mem_cons_self).add List.mem_cons_self
  obtain ⟨m,T,ht,hm,_,hf⟩ := power h' List.mem_cons_self n hn
  refine ⟨m,T,ht,by rw [cost_eq]; omega,?_⟩
  convert hf using 1
  ext p
  simp [sub_eq_add_neg]

theorem decompile_wired {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    ∃ s T, Program s T ∧ cost (id : Lift 1 1) s ≤ 7 + 4*Nat.log 2 n ∧
      ∃ g ∈ T, (∀ p ∈ Set.Icc (0:ℝ) (1 / (4 * √(n:ℝ))),
        |g p / Head.block η (Head.powerWeights η n) p - 1| ≤ 1/20) ∧
      (∀ p ∈ Set.Icc (0:ℝ) (1/2), |g p / Stack.network η n p - 1| ≤ 1/20) := by
  obtain ⟨s,T,h,hc,hf⟩ := power_wired n (by omega)
  refine ⟨s+2,_,(h.constant (399/400) hf).mul hf,?_,_,List.mem_cons_self,?_,?_⟩
  · rw [cost_eq] at hc ⊢
    omega
  · exact fun p hp => scaled_power ((Head.two_token_power η hη n hn).2.2.1 p hp)
  · exact fun p hp => scaled_power ((Stack.one_token_stack hη hn).1 p hp.1 hp.2)

end Separation.Ordered
