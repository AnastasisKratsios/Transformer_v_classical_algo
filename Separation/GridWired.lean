import Separation.Dictionary
import Separation.Channel

/-! Grid size with the sparse input lift charged. The word gate minimum in
Dictionary counts computation vertices alone. The linear total-cost
construction here uses one shared scale, n products and n-1 additions. -/
noncomputable section
namespace Separation.Grid
open Channel Finset

variable {q n : ℕ}

theorem residue_scaled (hq : 1 ≤ q) {a : ℕ} (ha : a ≤ 2^q) :
    residue q (a / (2:ℝ)^q) = a / (2:ℝ)^q := by
  have hlt : a < 2^(2*q) := ha.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hi : (a:ℤ) < 2^(2*q) := by exact_mod_cast hlt
  have he : ((a:ℤ) + 2^(2*q)) % (2*2^(2*q)) = a + 2^(2*q) :=
    Int.emod_eq_of_lt (by positivity) (by linarith)
  have hn : 0 ≤ (a:ℝ)/2^q := by positivity
  unfold residue
  rw [if_neg (not_lt_of_ge hn), abs_of_nonneg hn, div_mul_cancel₀ _ (by positivity)]
  simp only [Int.floor_natCast]
  rw [he, add_sub_cancel_right]
  simp

/-- Values after appending the scale and one multiplication per input. -/
def scaled (q : ℕ) (x : Fin n → Bool) (i : Fin n) :=
  residue q (((bit (x i)):ℝ) * (1/2^q))

def part (q : ℕ) (x : Fin n → Bool) (S : Finset (Fin n)) :=
  (∑ j ∈ S, (bit (x j):ℝ)) / 2^q

/-- Reduction of an already computed nonempty family of distinct product
vertices. An insert appends one modular addition on disjoint supports. -/
inductive Accumulate (q n : ℕ) : Finset (Fin n) → ℕ → ((Fin n → Bool) → ℝ) → Prop where
 | single (i : Fin n) : Accumulate q n {i} 0 (fun x => scaled q x i)
 | append {S m f} (i : Fin n) : i ∉ S → Accumulate q n S m f →
     Accumulate q n (insert i S) (m+1) (fun x => residue q (f x + scaled q x i))

private theorem scaled_eq (hq : 1 ≤ q) (x : Fin n → Bool) (i : Fin n) :
    scaled q x i = (bit (x i):ℝ) / 2^q := by
  unfold scaled
  rw [← mul_div_assoc, mul_one]
  apply residue_scaled hq
  have h : bit (x i) ≤ 1 := by cases h : x i <;> decide
  exact h.trans (Nat.one_le_pow _ _ (by decide))

private theorem part_eq (hq : 1 ≤ q) (x : Fin (2^q) → Bool) (S : Finset (Fin (2^q))) :
    residue q (part q x S) = part q x S := by
  have hs : (∑ i ∈ S, bit (x i)) ≤ 2^q :=
    le_trans (sum_le_sum_of_subset (subset_univ S)) (weight_le x)
  simpa [part] using residue_scaled hq hs

theorem accumulate_part (hq : 1 ≤ q) (S : Finset (Fin (2^q))) (hne : S.Nonempty) :
    Accumulate q (2^q) S (S.card-1) (fun x => part q x S) := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa [part,scaled_eq hq] using Accumulate.single (q:=q) i
    · have H := Accumulate.append i hi (ih hs)
      rw [card_insert_of_notMem hi]
      have hpos := card_pos.mpr hs
      rw [show S.card+1-1 = S.card-1+1 by omega]
      convert H using 1
      funext x
      rw [← part_eq hq x (insert i S), scaled_eq hq]
      simp [part,sum_insert hi,add_div,add_comm]

theorem wired_mean_upper (hq : 1 ≤ q) :
    Accumulate q (2^q) univ (2^q-1) mean ∧
      cost (id : Lift (2^q) (2^q)) (1+2^q+(2^q-1)) = 3 * 2^q := by
  have hn : 0 < 2^q := by positivity
  refine ⟨?_,by rw [cost_eq]; omega⟩
  have hn' : (univ : Finset (Fin (2^q))).Nonempty :=
    ⟨⟨0,hn⟩,mem_univ _⟩
  change Accumulate _ _ _ _ (fun x => mean x)
  simpa [mean,weight,part] using accumulate_part hq univ hn'

end Separation.Grid
