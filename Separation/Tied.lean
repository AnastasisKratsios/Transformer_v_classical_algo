import Separation.Shift

/-! Exact evaluation of Gaussian mean shift with a single set of centres. -/

noncomputable section
namespace Separation.Shift
open Finset Real

variable {n m : ℕ}

abbrev PairIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def tiedExponent (z : Fin n → ℝ) (a : PairIndex n) : ℝ :=
  -((z a.val.1 - z a.val.2)^2)/2

/-- Choosing the increasing representative gives a bijection with
unordered off-diagonal pairs. -/
theorem tied_card (n : ℕ) : Fintype.card (PairIndex n) = n.choose 2 := by
  let f : PairIndex n → {p : Sym2 (Fin n) // ¬p.IsDiag} := fun p =>
    ⟨Sym2.mk p.val, fun hd => p.property.ne ((Sym2.isDiag_iff_proj_eq _).mp hd)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ he
      change a < b at hab
      change c < d at hcd
      rcases Sym2.eq_iff.mp (show s(a,b) = s(c,d) from congrArg Subtype.val he) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact (not_lt_of_ge hab.le hcd).elim
    · rintro ⟨p,hp⟩
      induction p using Sym2.ind with
      | _ a b =>
        rcases lt_or_gt_of_ne (show a ≠ b from fun e =>
          hp ((Sym2.isDiag_iff_proj_eq (a,b)).mpr e)) with h|h
        · exact ⟨⟨(a,b),h⟩,rfl⟩
        · exact ⟨⟨(b,a),h⟩,Subtype.ext Sym2.eq_swap⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

theorem tied_scaling (z : Fin n → ℝ) (t : ℝ) (a : PairIndex n) :
    tiedExponent (fun j => z j * t) a = tiedExponent z a * t^2 := by
  unfold tiedExponent
  ring

theorem tied_continuous (b : PairIndex n) :
    Continuous (fun z : Fin n → ℝ => tiedExponent z b) :=
  (((continuous_apply b.val.1).sub (continuous_apply b.val.2)).pow 2).neg.div_const 2

/-- The mixed difference at an unordered pair of coordinates extracts
exactly the coefficient of that pair. -/
theorem tied_difference (a : PairIndex n) (z : Fin n → ℝ) (t : ℝ) (b : PairIndex n) :
    tiedExponent (bump (bump z a.val.1 t) a.val.2 t) b -
      tiedExponent (bump z a.val.1 t) b - tiedExponent (bump z a.val.2 t) b +
      tiedExponent z b = if b = a then t^2 else 0 := by
  by_cases hb : b = a
  · subst b
    simp only [tiedExponent, bump, ite_true, if_neg a.property.ne,
      if_neg a.property.ne.symm]
    ring
  · have hdisj :
        (b.val.1 ≠ a.val.1 ∧ b.val.2 ≠ a.val.1) ∨
        (b.val.1 ≠ a.val.2 ∧ b.val.2 ≠ a.val.2) := by
      have ha := a.property
      have hc := b.property
      by_contra h
      apply hb
      apply Subtype.ext
      exact Prod.ext (by omega) (by omega)
    rcases hdisj with ⟨h,k⟩|⟨h,k⟩ <;>
      simp only [tiedExponent, bump, if_neg h, if_neg k, if_neg hb] <;> ring

theorem tied_recover [NeZero n] (y : Fin n → ℝ) (hy : ∀ k, |y k| < 1/2)
    (L : Subfield ℝ) (hl : ∀ j, y j ∈ L)
    (hr : ∀ i, row (y i) y ∈ L)
    (hd : ∀ i k, deriv (fun t => row (vary y k t i) (vary y k t)) (y k) ∈ L)
    (a : PairIndex n) : exp (tiedExponent y a) ∈ L :=
  tied_ratios_mem L hy hl _ _ (hr a.val.1) (fun k _ => hd a.val.1 k)

theorem tied_generic :
    Dense {z : Fin n → ℝ | Function.Injective (exponentSum (tiedExponent z))} :=
  generic_exponents tiedExponent tied_continuous
    (fun a => ⟨a.val.1,a.val.2,tied_difference a⟩)

/-- Any elementary circuit with exponential and logarithm calls that
computes all tied rows on the closed cube uses at least one call per
unordered pair of distinct indices. -/
theorem tied_lower [NeZero n] {C : Set ℝ} {g : Fin m → (Fin n → ℝ) → ℝ}
    {out : Fin n → (Fin n → ℝ) → ℝ}
    (hC : C.Countable) (hp : Program C g)
    (ho : ∀ k, Elementary C (Set.range g) (out k))
    (he : ∀ k z, (∀ i, |z i| ≤ 1) → out k z = row (z k) z) :
    n.choose 2 ≤ m := by
  rw [← tied_card]
  exact program_lower hC hp ho (fun k z => row (z k) z) he
    tiedExponent tied_generic tied_scaling tied_recover

end Separation.Shift
