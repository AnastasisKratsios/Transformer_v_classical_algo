import Separation.Grid
/-!
A scalar description of the gate signatures.  The lower proof deliberately
allows *all* Boolean functions and *all* unary and binary scalar operations.
The word witness uses just bit outputs of unsigned modular addition,
zero gates and a sign-magnitude decoder. No table of Boolean truth values or
choice of rounding in a modular binary gate is needed for the lower bound.
-/
noncomputable section
open Finset
namespace Separation.Grid

variable {n s q : ℕ}

abbrev Trace (n s : ℕ) := (Fin n → Bool) → Fin s → ℝ
abbrev Parent (n s : ℕ) := Fin n ⊕ Fin s

def earlier (i : Fin s) : Parent n s → Prop
  | .inl _ => True
  | .inr j => j < i

def read (v : Trace n s) (x : Fin n → Bool) : Parent n s → ℝ
  | .inl k => bit (x k)
  | .inr j => v x j

/-- Permitted non-Boolean operations with a bounded number of arguments.
Projections use just the selected argument. -/
def Bounded (q : ℕ) (v : Trace n s) (i : Fin s) : Prop :=
  ∃ m ≤ 2*q+2, ∃ (p : Fin m → Parent n s) (f : (Fin m → ℝ) → ℝ),
    (∀ j, earlier i (p j)) ∧ ∀ x, v x i = f (fun j => read v x (p j))

theorem bounded_raw {v : Trace n s} {i : Fin s} (h : Bounded q v i) :
    ∃ A : Finset (Fin n), A.card ≤ 2*q+2 ∧
      ∀ x y, (∀ j, j < i → v x j = v y j) → (∀ j ∈ A, x j = y j) → v x i = v y i := by
  classical
  obtain ⟨m, hm,p,f,hp,hv⟩ := h
  let raw : Parent n s → Finset (Fin n)
    | .inl j => {j}
    | .inr _ => ∅
  let A := univ.biUnion fun j => raw (p j)
  have hraw (j : Fin m) (_ : j ∈ (univ : Finset (Fin m))) : (raw (p j)).card ≤ 1 := by
    cases p j <;> simp [raw]
  refine ⟨A,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_card_nsmul univ (fun j => (raw (p j)).card) 1 hraw).trans (by simpa)
  intro x y hxy hA
  rw [hv x,hv y]
  apply congrArg f
  funext j
  have hj := hp j
  cases e : p j with
  | inl k =>
    have hk : k ∈ A := mem_biUnion.mpr ⟨j,mem_univ j, by simp [e,raw]⟩
    simp [read, hA k hk]
  | inr k =>
    rw [e] at hj
    exact hxy k hj

def ScalarTrace (q : ℕ) (v : Trace n s) : Prop :=
  ∀ i, (∀ x, v x i = 0 ∨ v x i = 1) ∨ Bounded q v i ∨
    ∃ (m : ℕ) (raw : Fin m → Fin n) (P : Finset (Fin s)) (r : ℕ), RankGate v i raw P r

theorem ScalarTrace.admissible {v : Trace n s} (h : ScalarTrace q v) : Admissible q v := by
  intro i
  rcases h i with hi|hi|hi
  · exact Or.inl hi
  · exact Or.inr (Or.inl (bounded_raw hi))
  · exact Or.inr (Or.inr hi)

theorem word_wiring {v : Trace n s} (h : WordProgram q v) : ScalarTrace q v := by
  intro i
  rcases h i with h0|⟨m,B,j,r,_,_,hbit⟩|⟨p,_,hp,hd⟩
  · exact Or.inl (fun x => Or.inl (h0 x))
  · left
    intro x
    rw [hbit]
    unfold digit
    rcases Nat.mod_two_eq_zero_or_one (wordSum B r x / 2^j) with h|h <;> simp [h]
  · right; left
    refine ⟨2*q+2,le_rfl,fun j => .inr (p j),fun a =>
      decode q (fun j => if hj : j < 2*q+2 then a ⟨j,hj⟩ else 0),
      fun j => hp j, fun x => ?_⟩
    exact (hd x).2

/-- For this enlargement of the grid vocabulary the minimum obeys the same
two bounds. Any restriction allowing the concrete word trace inherits them. -/
theorem scalar_minimum (hq : 3 ≤ q) :
    ∃ s, IsLeast (meanCosts q (fun _ => ScalarTrace q)) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) :=
  minimum_bound hq _ (fun _ _ h => h.admissible) (word_wiring (program_valid q))

theorem restricted_minimum (hq : 3 ≤ q)
    (allowed : ∀ s, Trace (2^q) s → Prop)
    (hm : ∀ s v, allowed s v → ScalarTrace q v)
    (hw : ∀ s v, WordProgram q v → allowed s v) :
    ∃ s, IsLeast (meanCosts q allowed) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) :=
  minimum_bound hq allowed (fun s v h => (hm s v h).admissible) (hw _ _ (program_valid q))

end Separation.Grid
