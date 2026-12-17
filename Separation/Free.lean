import Separation.Shift

/-! Free Gaussian queries. The tag .inl indexes queries and .inr indexes centres. -/

noncomputable section
namespace Separation.Shift

open Finset Real

variable {n m : ℕ}

def freeExponent (b : Fin n) (z : (Fin n ⊕ Fin n) → ℝ) (a : Fin n × {j : Fin n // j ≠ b}) :=
  z (.inl a.1) * (z (.inr a.2.val) - z (.inr b)) -
    ((z (.inr a.2.val))^2 - (z (.inr b))^2)/2

def freeRow (i : Fin n) (z : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  row (z (.inl i)) (fun j => z (.inr j))

theorem free_card (b : Fin n) : Fintype.card (Fin n × {j : Fin n // j ≠ b}) = n*(n-1) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  simp [Fintype.card_subtype_compl]

theorem free_continuous (b : Fin n) (a : Fin n × {j : Fin n // j ≠ b}) :
    Continuous (fun z => freeExponent b z a) := by
  unfold freeExponent
  have h (j : Fin n ⊕ Fin n) : Continuous (fun z : (Fin n ⊕ Fin n) → ℝ => z j) :=
    continuous_apply j
  exact ((h _).mul ((h _).sub (h _))).sub (((h _).pow 2).sub ((h _).pow 2) |>.div_const _)

theorem free_homogeneous (b : Fin n) (z : (Fin n ⊕ Fin n) → ℝ) (t : ℝ)
    (a : Fin n × {j : Fin n // j ≠ b}) :
    freeExponent b (fun i => z i * t) a = freeExponent b z a * t^2 := by
  unfold freeExponent
  ring

theorem free_recover [NeZero n] (b : Fin n) (z : (Fin n ⊕ Fin n) → ℝ)
    (hz : ∀ k, |z k| < 1/2) (L : Subfield ℝ) (hzL : ∀ k, z k ∈ L)
    (ho : ∀ i : Fin n, freeRow i z ∈ L)
    (hd : ∀ i j, deriv (fun t => freeRow i (vary z j t)) (z j) ∈ L)
    (a : Fin n × {j : Fin n // j ≠ b}) : exp (freeExponent b z a) ∈ L := by
  apply free_ratios_mem (y := fun j => z (.inr j)) L (hz (.inl a.1))
    (fun j => hz (.inr j)) (hzL _) (fun j => hzL (.inr j)) (ho _) _ a.2.val b
  intro k
  have he : (fun t => freeRow a.1 (vary z (.inr k) t)) =
      (fun t => row (z (.inl a.1)) (vary (fun j => z (.inr j)) k t)) := by
    funext t
    simp [freeRow, vary]
    rfl
  rw [← he]
  exact hd _ _

/-- The mixed difference in a query and a nonpivot centre detects exactly
the coefficient of their ordered pair. -/
theorem free_difference (b : Fin n) (a : Fin n × {j : Fin n // j ≠ b})
    (z : (Fin n ⊕ Fin n) → ℝ) (t : ℝ) (c : Fin n × {j : Fin n // j ≠ b}) :
    freeExponent b (bump (bump z (.inl a.1) t) (.inr a.2.val) t) c -
      freeExponent b (bump z (.inl a.1) t) c -
      freeExponent b (bump z (.inr a.2.val) t) c + freeExponent b z c =
      if c = a then t^2 else 0 := by
  by_cases h : c.1 = a.1 <;> by_cases k : c.2.val = a.2.val
  all_goals simp [freeExponent, bump, Prod.ext_iff, Subtype.ext_iff, a.2.property.symm, h, k]
  ring

theorem free_generic (b : Fin n) :
    Dense {z : (Fin n ⊕ Fin n) → ℝ | Function.Injective (exponentSum (freeExponent b z))} :=
  generic_exponents (freeExponent b) (free_continuous b)
    (fun a => ⟨.inl a.1, .inr a.2.val, free_difference b a⟩)

/-- Every exact program for all free rows on the closed cube uses at least
n(n-1) scalar exponential and logarithm calls in total. -/
theorem free_lower [NeZero n] {C : Set ℝ}
    {g : Fin m → ((Fin n ⊕ Fin n) → ℝ) → ℝ}
    {out : Fin n → ((Fin n ⊕ Fin n) → ℝ) → ℝ}
    (hC : C.Countable) (hp : Program C g) (ho : ∀ k, Elementary C (Set.range g) (out k))
    (he : ∀ k z, (∀ i, |z i| ≤ 1) → out k z = row (z (.inl k)) (fun j => z (.inr j))) :
    n*(n-1) ≤ m := by
  let b : Fin n := 0
  rw [← free_card b]
  exact program_lower hC hp ho freeRow he (freeExponent b) (free_generic b)
    (free_homogeneous b) (free_recover b)

end Separation.Shift
