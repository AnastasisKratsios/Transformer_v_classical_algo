import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact binary powering and lower bounds for real circuits of bounded fan-in. -/
noncomputable section
namespace Separation.Arithmetic

/-- Linear registers of a straight-line computation. Only binary sums and products are charged. -/
inductive Program : ℕ → Set (ℝ → ℝ) → Prop
  | input : Program 0 {f | f = id ∨ ∃ c : ℝ, f = fun _ => c}
  | add {m S u v} : Program m S → u ∈ S → v ∈ S → Program (m+1) (insert (u+v) S)
  | mul {m S u v} : Program m S → u ∈ S → v ∈ S → Program (m+1) (insert (u*v) S)

theorem repeat_squaring {m : ℕ} {S : Set (ℝ → ℝ)} (h : Program m S)
    {f : ℝ → ℝ} (hf : f ∈ S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k T, Program k T ∧ k ≤ m + 2 * Nat.log 2 n ∧ S ⊆ T ∧ f^n ∈ T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨m,S,h,Nat.le_add_right _ _,Set.Subset.rfl,by simpa [h1]⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨k,T,hT,hk,hsub,hf'⟩ := ih (n/2) (by omega) (by omega)
    have hsq := hT.mul hf' hf'
    rw [← pow_add] at hsq
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn2]
    by_cases he : n % 2 = 0
    · rw [show n/2 + n/2 = n by omega] at hsq
      exact ⟨k+1,_,hsq,by omega, hsub.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩
    · have hmul := hsq.mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (hsub hf))
      rw [← pow_succ, show n/2 + n/2 + 1 = n by omega] at hmul
      exact ⟨k+2,_,hmul,by omega, (hsub.trans (Set.subset_insert _ _)).trans
        (Set.subset_insert _ _), Set.mem_insert _ _⟩

theorem binary_powering (n : ℕ) (hn : 1 ≤ n) :
    ∃ m S, Program m S ∧ m ≤ 2 + 2 * Nat.log 2 n ∧ (fun p : ℝ => (1-p)^n) ∈ S := by
  have h := Program.input.mul (u := fun _ => (-1:ℝ)) (v := id)
    (Or.inr ⟨_,rfl⟩) (Or.inl rfl)
  have h' := h.add (u := fun _ => (1:ℝ)) (Set.mem_insert_of_mem _ (Or.inr ⟨_,rfl⟩))
    (Set.mem_insert _ _)
  obtain ⟨m,T,ht,hm,_,hf⟩ := repeat_squaring h' (Set.mem_insert _ _) n hn
  refine ⟨m,T,ht,hm,?_⟩
  convert hf using 1
  ext p
  simp [sub_eq_add_neg]

open Finset

abbrev Wire (n : ℕ) := ((Fin n → ℝ) → ℝ) × ℕ
def Reads {n : ℕ} (f : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i ∈ I, x i = y i) → f x = f y

/-- An arbitrary scalar gate can read any set of at most k earlier wires.
The second component of a wire is the depth at which it is available. -/
inductive Network (n k : ℕ) : ℕ → Set (Wire n) → Prop
  | inputs : Network n k 0 {u | ∃ I, I.card ≤ 1 ∧ Reads u.1 I}
  | gate {s S} (P : Finset (Wire n)) (w : Wire n) :
      Network n k s S → (∀ u ∈ P, u ∈ S) → P.card ≤ k →
      (∀ u ∈ P, u.2 < w.2) →
      (∀ x y, (∀ u ∈ P, u.1 x = u.1 y) → w.1 x = w.1 y) →
      Network n k (s+1) (insert w S)


variable {n k s : ℕ} {S : Set (Wire n)}

private theorem together (P : Finset (Wire n)) (d : ℕ)
    (h : ∀ u ∈ P, ∃ I : Finset (Fin n), I.card ≤ d ∧ Reads u.1 I) :
    ∃ I : Finset (Fin n), I.card ≤ P.card * d ∧ ∀ u ∈ P, Reads u.1 I := by
  classical
  choose! T hT hR using h
  refine ⟨P.biUnion T, ?_, ?_⟩
  · exact card_biUnion_le.trans (by simpa using sum_le_card_nsmul P (fun u => (T u).card) d hT)
  intro u hu x y hxy
  exact hR u hu x y (fun i hi => hxy i (mem_biUnion.mpr ⟨u,hu,hi⟩))

theorem size_support (hk : 2 ≤ k) (hc : Network n k s S)
    (T : Finset (Wire n)) (ht : ∀ u ∈ T, u ∈ S) :
    ∃ I : Finset (Fin n), I.card ≤ T.card + s*(k-1) ∧ ∀ u ∈ T, Reads u.1 I := by
  classical
  induction hc generalizing T with
  | inputs => simpa using together T 1 ht
  | @gate s S P w _ hp hcard _ hgate ih =>
    by_cases hw : w ∈ T
    · let U := T.erase w ∪ P
      have hu : ∀ u ∈ U, u ∈ S := by
        intro u h
        rcases mem_union.mp h with h|h
        · exact (Set.mem_insert_iff.mp (ht _ (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
        · exact hp u h
      obtain ⟨I,hI,hreads⟩ := ih U hu
      refine ⟨I, ?_, ?_⟩
      · have hsize : U.card ≤ T.card - 1 + P.card := by
          simpa only [card_erase_of_mem hw] using card_union_le (T.erase w) P
        have := card_pos.mpr (show T.Nonempty from ⟨w,hw⟩)
        rw [Nat.succ_mul]
        omega
      intro u hut x y hxy
      by_cases he : u = w
      · subst u
        exact hgate _ _ (fun v hv => hreads v (mem_union_right _ hv) x y hxy)
      · exact hreads u (mem_union_left _ (mem_erase.mpr ⟨he,hut⟩)) x y hxy
    · obtain ⟨I,hI,hr⟩ := ih T (fun u hut => (Set.mem_insert_iff.mp (ht _ hut)).resolve_left
        (fun h => hw (h ▸ hut)))
      exact ⟨I,by rw [Nat.succ_mul]; omega,hr⟩

theorem depth_support (hk : 2 ≤ k) (hc : Network n k s S) (u : Wire n) (hu : u ∈ S) :
    ∃ I : Finset (Fin n), I.card ≤ k^u.2 ∧ Reads u.1 I := by
  induction hc generalizing u with
  | inputs =>
    obtain ⟨I,hI,hR⟩ := hu
    exact ⟨I,hI.trans (Nat.one_le_pow _ _ (by omega)),hR⟩
  | @gate s S P w _ hp hcard hdepth hgate ih =>
    rcases Set.mem_insert_iff.mp hu with h|h
    · subst u
      obtain ⟨I,hI,hR⟩ := together P (k^(w.2-1)) (by
        intro v hv
        obtain ⟨J,hJ,hj⟩ := ih v (hp v hv)
        have := hdepth v hv
        exact ⟨J,hJ.trans (Nat.pow_le_pow_right (by omega) (by omega)),hj⟩)
      refine ⟨I,hI.trans ?_,fun x y hxy => hgate _ _ (fun v hv => hR v hv x y hxy)⟩
      by_cases h : w.2 = 0
      · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
          have := hdepth v hv; omega)
        simp [he]
      · calc
          _ ≤ k * k^(w.2-1) := Nat.mul_le_mul_right _ hcard
          _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    · exact ih _ h

def empirical (x : Fin n → ℝ) := (∑ i, x i) / (n:ℝ)

private theorem all_inputs {f : (Fin n → ℝ) → ℝ} (hn : 0 < n)
    (hf : ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) → f x = empirical x)
    {I : Finset (Fin n)} (hr : Reads f I) : n ≤ I.card := by
  have hi : (univ : Finset (Fin n)) ⊆ I := by
    intro j _
    by_contra hj
    let e := fun i : Fin n => if i = j then (1:ℝ) else 0
    have he := hr (fun _ => 0) e (fun i hii => by
      have : i ≠ j := by rintro rfl; contradiction
      simp [e,this])
    rw [hf _ (fun _ => Or.inl rfl),hf e (fun i => by dsimp [e]; split <;> simp)] at he
    have hsum : ∑ i, e i = 1 := by simp [e]
    simp only [empirical, sum_const_zero, zero_div, hsum] at he
    exact (one_div_ne_zero (by positivity : (n:ℝ) ≠ 0)) he.symm
  simpa using card_le_card hi

theorem mean_lower (hn : 0 < n) (hk : 2 ≤ k) (hc : Network n k s S)
    (u : Wire n) (hu : u ∈ S)
    (hf : ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) → u.1 x = empirical x) :
    n ≤ 1 + s*(k-1) ∧ Nat.clog k n ≤ u.2 := by
  classical
  obtain ⟨I,hI,hr⟩ := size_support hk hc {u} (by simpa)
  obtain ⟨J,hJ,hj⟩ := depth_support hk hc u hu
  rw [card_singleton] at hI
  exact ⟨(all_inputs hn hf (hr u (mem_singleton_self _))).trans hI,
    (Nat.clog_le_iff_le_pow hk).mpr ((all_inputs hn hf hj).trans hJ)⟩
end Separation.Arithmetic

