import Separation.Free
import Separation.Tied

/-!
# Exact Gaussian mean-shift programs

Both programs use only the constants 0, 1, 1/2, exponentials of polynomials
in the inputs, and a weighted average with strictly positive denominator.
-/

noncomputable section
namespace Separation.Shift

open Finset Real

variable {δ : Type} {n r : ℕ}

def constants : Set ℝ := {0, 1, 1/2}

theorem constants_finite : constants.Finite := by
  simp [constants]

private theorem sum_elementary {W : Set ((δ → ℝ) → ℝ)} (s : Finset (Fin n))
    (f : Fin n → (δ → ℝ) → ℝ) (hf : ∀ j, Admissible r constants W (f j)) :
    Admissible r constants W (fun z => ∑ j ∈ s, f j z) := by
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty]
    exact .const 0 (by simp [constants])
  | @insert j s h ih =>
    simp only [sum_insert h]
    exact (hf j).add ih

private theorem average_elementary [NeZero n] {W : Set ((δ → ℝ) → ℝ)}
    (w : Fin n → (δ → ℝ) → ℝ) (y : Fin n → δ)
    (hw : ∀ j, Admissible r constants W (w j)) (hp : ∀ z j, 0 < w j z) :
    (∀ z, 0 < ∑ j, w j z) ∧
      Admissible r constants W (fun z => (∑ j, w j z * z (y j)) / ∑ j, w j z) := by
  constructor
  · intro z
    exact Finset.sum_pos (fun j _ => hp z j) Finset.univ_nonempty
  · have hnum := sum_elementary univ (fun j z => w j z * z (y j))
      (fun j => (hw j).mul (.input (y j)))
    have hden := sum_elementary univ w hw
    simp only [div_eq_mul_inv]
    exact hnum.mul (.inv hden (fun z _ =>
      (Finset.sum_pos (fun j _ => hp z j) Finset.univ_nonempty).ne'))

private theorem half_elementary {W : Set ((δ → ℝ) → ℝ)} {f : (δ → ℝ) → ℝ}
    (hf : Admissible r constants W f) : Admissible r constants W (fun z => f z / 2) := by
  rw [show (fun z => f z / 2) = (fun z => f z * (1/2)) by funext; ring]
  exact hf.mul (.const (1/2) (by simp [constants]))

private theorem sub_elementary {W : Set ((δ → ℝ) → ℝ)} {f h : (δ → ℝ) → ℝ}
    (hf : Admissible r constants W f) (hh : Admissible r constants W h) :
    Admissible r constants W (fun z => f z - h z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hh.neg

private theorem square_elementary {W : Set ((δ → ℝ) → ℝ)} {f : (δ → ℝ) → ℝ}
    (hf : Admissible r constants W f) : Admissible r constants W (fun z => (f z)^2) := by
  simp only [sq]
  exact hf.mul hf

section FreeQueries

private theorem free_score (b : Fin n) (a : Fin n × {j : Fin n // j ≠ b})
    (W : Set (((Fin n ⊕ Fin n) → ℝ) → ℝ)) :
    Admissible r constants W (fun z => freeExponent b z a) := by
  have hx : Admissible r constants W (fun z => z (.inl a.1)) := .input _
  have hy : Admissible r constants W (fun z => z (.inr a.2.val)) := .input _
  have hz : Admissible r constants W (fun z => z (.inr b)) := .input _
  exact sub_elementary (hx.mul (sub_elementary hy hz))
    (half_elementary (sub_elementary (square_elementary hy) (square_elementary hz)))

/-- Each query has one exponential call per non-pivot centre. -/
def freeCalls (b : Fin n) (k : Fin (n*(n-1))) (z : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  exp (freeExponent b z ((Fintype.equivFinOfCardEq (free_card b)).symm k))

theorem free_admissible_program (b : Fin n) : AdmissibleProgram r constants (freeCalls b) := by
  intro k
  exact ⟨_, free_score b ((Fintype.equivFinOfCardEq (free_card b)).symm k) _, Or.inl rfl⟩

def freeWeight (b i j : Fin n) (z : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  if hj : j = b then 1 else exp (freeExponent b z (i, ⟨j,hj⟩))

private theorem free_weight (b i j : Fin n) :
    Admissible r constants (Set.range (freeCalls b)) (freeWeight b i j) := by
  by_cases hj : j = b
  · rw [show freeWeight b i j = (fun _ => 1) by funext z; simp [freeWeight, hj]]
    exact .const 1 (by simp [constants])
  · apply Admissible.wire
    let e := Fintype.equivFinOfCardEq (free_card b)
    refine ⟨e (i,⟨j,hj⟩), ?_⟩
    funext z
    simp [freeCalls, e, freeWeight, hj]

theorem free_admissible_readout [NeZero n] (b i : Fin n) :
    (∀ z, 0 < ∑ j, freeWeight b i j z) ∧
      Admissible r constants (Set.range (freeCalls b)) (freeRow i) := by
  have he : freeRow i = fun z => (∑ j, freeWeight b i j z * z (.inr j)) / ∑ j, freeWeight b i j z := by
    funext z
    exact row_from_ratios (z (.inl i)) (fun j => z (.inr j)) b (fun j => freeWeight b i j z)
      (by simp [freeWeight]) (fun j hj => by simp [freeWeight, hj, freeExponent])
  rw [he]
  apply average_elementary (freeWeight b i) Sum.inr (free_weight b i)
  intro z j
  unfold freeWeight
  split
  · exact one_pos
  · exact exp_pos _

theorem free_program (b : Fin n) : Program constants (freeCalls b) :=
  (free_admissible_program (r := 0) b).program

theorem free_readout [NeZero n] (b i : Fin n) :
    (∀ z, 0 < ∑ j, freeWeight b i j z) ∧
      Elementary constants (Set.range (freeCalls b)) (freeRow i) :=
  (free_admissible_readout (r := 0) b i).imp_right Admissible.elementary

theorem free_upper [NeZero n] :
    ∃ C : Set ℝ, C.Countable ∧
      ∃ g : Fin (n*(n-1)) → ((Fin n ⊕ Fin n) → ℝ) → ℝ,
        Program C g ∧ ∀ i, Elementary C (Set.range g) (freeRow i) :=
  ⟨constants, constants_finite.countable, freeCalls 0, free_program 0,
    fun i => (free_readout 0 i).2⟩

end FreeQueries

section TiedQueries

private theorem tied_score (a : PairIndex n) (W : Set ((Fin n → ℝ) → ℝ)) :
    Admissible r constants W (fun z => tiedExponent z a) := by
  have hx : Admissible r constants W (fun z => z a.val.1) := .input _
  have hy : Admissible r constants W (fun z => z a.val.2) := .input _
  exact half_elementary (square_elementary (sub_elementary hx hy)).neg

/-- One call per increasing pair. -/
def tiedCalls (n : ℕ) (k : Fin (n.choose 2)) (z : Fin n → ℝ) : ℝ :=
  exp (tiedExponent z ((Fintype.equivFinOfCardEq (tied_card n)).symm k))

theorem tied_admissible_program (n : ℕ) : AdmissibleProgram r constants (tiedCalls n) := by
  intro k
  exact ⟨_, tied_score ((Fintype.equivFinOfCardEq (tied_card n)).symm k) _, Or.inl rfl⟩

private theorem tied_increasing (i j : Fin n) (hij : i < j) :
    Admissible r constants (Set.range (tiedCalls n)) (fun z => kernel (z i) (z j)) := by
  apply Admissible.wire
  let e := Fintype.equivFinOfCardEq (tied_card n)
  refine ⟨e ⟨(i,j),hij⟩, ?_⟩
  funext z
  simp [tiedCalls, e, tiedExponent, kernel]

private theorem tied_weight (i j : Fin n) :
    Admissible r constants (Set.range (tiedCalls n)) (fun z => kernel (z i) (z j)) := by
  rcases lt_trichotomy i j with h|h|h
  · exact tied_increasing i j h
  · subst j
    simp only [kernel, sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, exp_zero]
    exact .const 1 (by simp [constants])
  · have he : (fun z : Fin n → ℝ => kernel (z i) (z j)) =
        (fun z : Fin n → ℝ => kernel (z j) (z i)) := by
      funext z
      unfold kernel
      rw [sub_sq_comm]
    rw [he]
    exact tied_increasing j i h

theorem tied_admissible_readout [NeZero n] (i : Fin n) :
    (∀ z, 0 < total (z i) z) ∧
      Admissible r constants (Set.range (tiedCalls n)) (fun z => row (z i) z) :=
  average_elementary (fun j z => kernel (z i) (z j)) id (tied_weight i)
    (fun _ _ => kernel_pos _ _)

theorem tied_program (n : ℕ) : Program constants (tiedCalls n) :=
  (tied_admissible_program (r := 0) n).program

theorem tied_readout [NeZero n] (i : Fin n) :
    (∀ z, 0 < total (z i) z) ∧
      Elementary constants (Set.range (tiedCalls n)) (fun z => row (z i) z) :=
  (tied_admissible_readout (r := 0) i).imp_right Admissible.elementary

theorem tied_upper [NeZero n] :
    ∃ C : Set ℝ, C.Countable ∧
      ∃ g : Fin (n.choose 2) → (Fin n → ℝ) → ℝ,
        Program C g ∧ ∀ i, Elementary C (Set.range g) (fun z => row (z i) z) :=
  ⟨constants, constants_finite.countable, tiedCalls n, tied_program n, fun i => (tied_readout i).2⟩

end TiedQueries
end Separation.Shift
