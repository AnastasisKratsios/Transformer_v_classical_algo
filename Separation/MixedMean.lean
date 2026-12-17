import Separation.Channel

/-! Three resources for the Boolean mean. A free bit can read any number
of lifted inputs. Raw inputs at paid vertices are also bit slots. -/
noncomputable section
namespace Separation.MixedMean
open Channel Mixed Finset
variable {n l s κ q : ℕ}
abbrev In (n : ℕ) := Fin n → Bool

/-- The lower bound even allows an arbitrary new function of *all*
earlier paid registers and κ arbitrary new bit functions. -/
inductive Registers (n κ : ℕ) : ℕ → Set (In n → ℝ) → Prop where
  | start : Registers n κ 0 {f | ∃ c : ℝ, f = fun _ => c}
  | step {m S z} (b : Fin κ → In n → Bool) :
      Registers n κ m S →
      (∀ x y, (∀ f ∈ S, f x = f y) → (∀ i, b i x = b i y) → z x = z y) →
      Registers n κ (m+1) (insert z S)

theorem freeze {S} (h : Registers n κ s S) :
    ∃ tag : In n → Tags κ s, ∀ x y, tag x = tag y → ∀ f ∈ S, f x = f y := by
  induction h with
  | start =>
    refine ⟨fun _ => Fin.elim0,?_⟩
    rintro _ _ _ _ ⟨_,rfl⟩
    rfl
  | @step m S z b _ hz ih =>
    obtain ⟨tag,hg⟩ := ih
    refine ⟨fun x => Fin.cons (fun i => b i x) (tag x),?_⟩
    intro x y he
    have ht : tag x = tag y := by
      funext i
      simpa using congrFun he i.succ
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact hz x y (hg x y ht) (fun i => by simpa using congrFun (congrFun he 0) i)
    · exact hg x y ht f hf

def Reads (κ s : ℕ) (f : In n → ℝ) : Prop :=
  ∃ S, Registers n κ s S ∧ ∃ b : In n → Bool,
    ∀ x y, (∀ u ∈ S, u x = u y) → b x = b y → f x = f y

theorem card (h : Reads (n:=n) κ s Grid.mean) : n+1 ≤ 2^(κ*s+1) := by
  obtain ⟨S,hr,b,hb⟩ := h
  obtain ⟨a,ha⟩ := freeze hr
  let tag (i : Fin (n+1)) : Label κ s := (a (Grid.chain i), b (Grid.chain i))
  have hinj : Function.Injective tag := by
    intro i j he
    have hs := hb (Grid.chain i) (Grid.chain j)
      (ha _ _ (congrArg Prod.fst he)) (congrArg Prod.snd he)
    exact (show StrictMono (fun i : Fin (n+1) => Grid.mean (Grid.chain i)) from
      fun _ _ hlt => Grid.mean_chain_strict hlt).injective hs
  simpa only [Fintype.card_fin,label_card] using Fintype.card_le_of_injective tag hinj

theorem lower {π : Lift (2^q) l} (hπ : Factors π Grid.mean)
    (h : Reads (n:=2^q) κ s Grid.mean) :
    2^q ≤ l ∧ q ≤ κ*s ∧ 2^q + s ≤ cost π s := by
  have hw := mean_wiring hπ
  rw [cost_eq]
  refine ⟨hw,?_,by omega⟩
  by_contra! hlt
  have H := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
  have := card h
  omega

/-- A straight-line witness using the identity lift. Start with a unary
zero gate. Each step creates a new bit on all inputs, a unary constant
on input zero, their product, and a sum with the old accumulator.
All binary operations use two distinct parent vertices. -/
inductive Decode (n : ℕ) : ℕ → (In n → ℝ) → Prop where
  | zero : 0 < n → Decode n 1 (fun _ => 0)
  | add {r f} (a : ℝ) (b : In n → ℝ) :
      Decode n r f → (∀ x, b x = 0 ∨ b x = 1) →
      Decode n (r+3) (fun x => f x + a * b x)

private theorem partial_sum (q k : ℕ) :
    Decode (2^q) (1+3*k) (fun x => ∑ j ∈ range k,
      ((2:ℝ)^j / (↑(2^q : ℕ) : ℝ)) * (Grid.digit (Grid.weight x) j : ℝ)) := by
  induction k with
  | zero => simpa using Decode.zero (show 0 < 2^q by positivity)
  | succ k ih =>
    simp only [sum_range_succ, Nat.mul_succ, ← Nat.add_assoc]
    apply Decode.add _ _ ih
    intro x
    unfold Grid.digit
    rcases Nat.mod_two_eq_zero_or_one (Grid.weight x / 2^k) with h|h <;> simp [h]

theorem upper (q : ℕ) :
    Decode (2^q) (1+3*(q+1)) Grid.mean ∧
      cost (id : Lift (2^q) (2^q)) (1+3*(q+1)) = 2^q + 1 + 3*(q+1) := by
  refine ⟨?_,by rw [cost_eq]; omega⟩
  convert partial_sum q (q+1) using 1
  ext x
  have hlt : Grid.weight x < 2^(q+1) :=
    (Grid.weight_le x).trans_lt (by rw [pow_succ]; have : 0 < 2^q := (by positivity); omega)
  have hd := Grid.digits_exact (Grid.weight x) (q+1)
  rw [Nat.mod_eq_of_lt hlt] at hd
  have hr := congrArg Nat.cast (α:=ℕ) (β:=ℝ) hd
  push_cast at hr
  simp only [Grid.mean, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hr]

end Separation.MixedMean
