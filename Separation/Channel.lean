import Separation.Mixed

/-! Binary row-stochastic lifting. Input vertices are distinct even when their
labels refer to the same coordinate. Work is the number of nonzeros plus the
number of paid computation vertices. -/
noncomputable section
namespace Separation.Channel

open Finset Mixed
variable {d l s κ B n : ℕ} {α : Type}

/-- Row i has its unique 1 in column π i. -/
abbrev Lift (d l : ℕ) := Fin l → Fin d

def matrix (π : Lift d l) (i : Fin l) (j : Fin d) : ℕ := if π i = j then 1 else 0
def nnz (π : Lift d l) := ∑ i, ∑ j, if matrix π i j ≠ 0 then 1 else 0
def cost (π : Lift d l) (s : ℕ) := nnz π + s

theorem binary (π : Lift d l) (i : Fin l) (j : Fin d) :
    matrix π i j = 0 ∨ matrix π i j = 1 := by unfold matrix; split <;> simp

theorem row_sum (π : Lift d l) (i : Fin l) : ∑ j, matrix π i j = 1 := by simp [matrix]

theorem apply_matrix (π : Lift d l) (x : Fin d → ℝ) (i : Fin l) :
    ∑ j, (matrix π i j : ℝ) * x j = x (π i) := by simp [matrix]

theorem cost_eq (π : Lift d l) (s : ℕ) : cost π s = l + s := by simp [cost,nnz,matrix]

/-- Converse for arbitrary row-stochastic arrays of natural numbers. -/
theorem onehot (A : Fin l → Fin d → ℕ) (h : ∀ i, ∑ j, A i j = 1) :
    ∃ π : Lift d l, A = matrix π := by
  have H (i : Fin l) : ∃ j, 0 < A i j := by
    by_contra! hneg
    have hzero : ∀ j, A i j = 0 := fun j => Nat.eq_zero_of_le_zero (hneg j)
    simpa [hzero] using h i
  choose π hp using H
  refine ⟨π,?_⟩
  funext i j
  have hsum := h i
  rw [← add_sum_erase _ _ (mem_univ (π i))] at hsum
  have hpos := hp i
  unfold matrix
  split
  · next he => subst j; omega
  · next hn =>
    have hle := single_le_sum (f:= A i) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm hn,mem_univ j⟩ : j ∈ univ.erase (π i))
    omega

/-- Topologically ordered paid vertices. Arbitrary bits can depend on the
entire lifted input. The relaxation also admits affine real intermediates,
unused vertices and arbitrary fan-out. -/
inductive Eval (x : α → Fin d → ℝ) (π : Lift d l) (B κ : ℕ) :
    ℕ → Set (α → ℝ) → Prop where
  | input : Eval x π B κ 0 (Set.range (fun i a => x a (π i)))
  | step {m S z} (b : Fin κ → α → Bool) :
      Eval x π B κ m S →
      Graph.Gate (S ∪ Set.range (fun i => wire (b i))) B z →
      Eval x π B κ (m+1) (insert z S)

def Scalar (t : α → ℝ) (π : Lift 1 l) (B κ s : ℕ) (g : α → ℝ) : Prop :=
  0 < l ∧ ∃ S, Eval (fun a _ => t a) π B κ s S ∧
    ∃ b : α → Bool, Graph.Degree (insert (wire b) S) 1 g

variable {π : Lift 1 l} {g t : α → ℝ}

theorem forget {S} (hl : 0 < l)
    (h : Eval (fun a _ => t a) π B κ s S) : Trace t B κ s S := by
  induction h with
  | input =>
    have he : Set.range (fun _ : Fin l => t) = {t} := by
      ext f
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨⟨0,hl⟩,(Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [he]
    exact .input
  | step b _ hg ih => exact .step b ih hg

theorem Scalar.paid (h : Scalar t π B κ s g) : Computes t B κ s g := by
  obtain ⟨hl,S,hc,b,hg⟩ := h
  exact ⟨S,forget hl hc,b,hg⟩

end Separation.Channel
