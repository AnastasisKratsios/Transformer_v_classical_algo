import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The Bernoulli mean. The lower bound is for a larger class than the grid
dictionary. All real-valued local gates can use all earlier values and up
to 2q+2 raw bits. A Boolean gate can test any predicate of the input.
An order statistic can have arbitrarily many raw parents, with repetitions,
and a set of distinct earlier computed parents. It is specified by its
thresholds, so ties and values outside the Boolean range are allowed.
-/

open Finset

namespace Separation.Grid

noncomputable section

variable {n s q : ℕ}

def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

def weight (x : Fin n → Bool) : ℕ := ∑ j, bit (x j)

def mean (x : Fin n → Bool) : ℝ := (weight x : ℝ) / n

def chain (h : Fin (n + 1)) (j : Fin n) : Bool := decide (j.val < h.val)

private theorem bit_chain_le {h k : Fin (n + 1)} (hk : h ≤ k) (j : Fin n) :
    bit (chain h j) ≤ bit (chain k j) := by
  simp [bit, chain]
  split_ifs <;> omega

private theorem same_bits (A : Finset (Fin n)) {h k : Fin (n + 1)} (hk : h ≤ k)
    (he : ∑ j ∈ A, bit (chain h j) = ∑ j ∈ A, bit (chain k j)) :
    ∀ j ∈ A, chain h j = chain k j := by
  have e := (sum_eq_sum_iff_of_le (s := A) (fun j _ => bit_chain_le hk j)).mp he
  intro j hj
  specialize e j hj
  cases eh : chain h j <;> cases ek : chain k j <;> simp_all [bit]

theorem mean_chain_strict {h k : Fin (n + 1)} (hk : h < k) :
    mean (chain h) < mean (chain k) := by
  let j : Fin n := ⟨h.val, by omega⟩
  have hj : bit (chain h j) < bit (chain k j) := by
    have hl : h.val < k.val := hk
    simp [chain, j, bit, hl]
  have hl : weight (chain h) < weight (chain k) :=
    sum_lt_sum (fun i _ => bit_chain_le hk.le i) ⟨j, mem_univ _, hj⟩
  have hn : 0 < n := by omega
  unfold mean
  exact div_lt_div_of_pos_right (by exact_mod_cast hl) (by positivity)

def zeroCount {m : ℕ} (raw : Fin m → Fin n) (x : Fin n → Bool) : ℕ :=
  #{j | x (raw j) = false}

def below {m : ℕ} (raw : Fin m → Fin n) (x : Fin n → Bool) (t : ℝ) : ℕ :=
  #{j | (bit (x (raw j)) : ℝ) ≤ t}

/-- An order statistic has value at most t iff at least r parents have value at most t. -/
def RankGate (v : (Fin n → Bool) → Fin s → ℝ) (i : Fin s)
    {m : ℕ} (raw : Fin m → Fin n) (parents : Finset (Fin s)) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ m + parents.card ∧ (∀ j ∈ parents, j < i) ∧
    ∀ x t, v x i ≤ t ↔
      r ≤ below raw x t + #{j ∈ parents | v x j ≤ t}

/-- A topological list of scalar gate values, specified on all promised inputs. -/
def Admissible (q : ℕ) (v : (Fin n → Bool) → Fin s → ℝ) : Prop :=
  ∀ i,
    (∀ x, v x i = 0 ∨ v x i = 1) ∨
    (∃ A : Finset (Fin n), A.card ≤ 2 * q + 2 ∧
      ∀ x y, (∀ j, j < i → v x j = v y j) →
        (∀ j ∈ A, x j = y j) → v x i = v y i) ∨
    ∃ (m : ℕ) (raw : Fin m → Fin n) (parents : Finset (Fin s)) (r : ℕ), RankGate v i raw parents r

private theorem below_lt_zero {m : ℕ} (raw : Fin m → Fin n) (x : Fin n → Bool)
    {t : ℝ} (ht : t < 0) : below raw x t = 0 := by
  unfold below
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun j _ => not_le.mpr (by
    exact lt_of_lt_of_le ht (by positivity))))

private theorem below_ge_one {m : ℕ} (raw : Fin m → Fin n) (x : Fin n → Bool)
    {t : ℝ} (ht : 1 ≤ t) : below raw x t = m := by
  unfold below
  refine Eq.trans ?_ (card_fin m)
  rw [card_filter_eq_iff]
  intro j _
  cases x (raw j) <;> simp [bit] <;> linarith

private theorem below_middle {m : ℕ} (raw : Fin m → Fin n) (x : Fin n → Bool)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : below raw x t = zeroCount raw x := by
  unfold below zeroCount
  congr 1
  apply filter_congr
  intro j _
  cases x (raw j) <;> simp [bit, ht, not_le.mpr ht']

/-- For t in [0,1), k is the number of computed parents at most t. -/
theorem rank_clamp {b z k r : ℕ} (hk : k ≤ b) :
    r ≤ z + k ↔ min (b + 1) (r - z) ≤ k := by omega

private theorem rank_mono {m : ℕ} (raw : Fin m → Fin n) (r b : ℕ) :
    Monotone (fun h : Fin (n+1) => min (b + 1) (r - zeroCount raw (chain h))) := by
  intro h k hk
  apply min_le_min le_rfl
  apply Nat.sub_le_sub_left
  apply card_le_card
  intro j hj
  simp [chain] at hj ⊢
  omega

private theorem rank_determined {m r : ℕ} {raw : Fin m → Fin n}
    {v : (Fin n → Bool) → Fin s → ℝ} {i : Fin s} {parents : Finset (Fin s)}
    (hg : RankGate v i raw parents r) {x y : Fin n → Bool}
    (hp : ∀ j, j < i → v x j = v y j)
    (he : min (parents.card+1) (r-zeroCount raw x) =
      min (parents.card+1) (r-zeroCount raw y)) :
    v x i = v y i := by
  have same (t : ℝ) : v x i ≤ t ↔ v y i ≤ t := by
    have heq : parents.filter (fun j => v x j ≤ t) = parents.filter (fun j => v y j ≤ t) :=
      filter_congr (fun j hj => by rw [hp j (hg.2.2.1 j hj)])
    rw [hg.2.2.2, hg.2.2.2, heq]
    rcases lt_or_ge t 0 with h0 | h0
    · rw [below_lt_zero _ _ h0, below_lt_zero _ _ h0]
    rcases lt_or_ge t 1 with h1 | h1
    · rw [below_middle _ _ h0 h1, below_middle _ _ h0 h1]
      have hb := card_filter_le parents (fun j => v y j ≤ t)
      exact (rank_clamp hb).trans (by rw [he]; exact (rank_clamp hb).symm)
    · rw [below_ge_one _ _ h1, below_ge_one _ _ h1]
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)


/-- One integer record per gate plus the Boolean pattern suffices. -/
private theorem records {v : (Fin n → Bool) → Fin s → ℝ} (hv : Admissible q v)
    (i : Fin s) :
    ∃ a : Fin (n+1) → ℕ, Monotone a ∧ (∀ h, a h ≤ 2*q+2+(s+1)) ∧
      ∀ h k, h ≤ k → a h = a k →
        (v (chain h) i = 1 ↔ v (chain k) i = 1) →
        (∀ j, j < i → v (chain h) j = v (chain k) j) →
        v (chain h) i = v (chain k) i := by
  rcases hv i with hb | ⟨A, hA, hd⟩ | ⟨m, raw, parents, r, hg⟩
  · refine ⟨fun _ => 0, monotone_const, fun _ => Nat.zero_le _, ?_⟩
    intro h k _ _ e _
    rcases hb (chain h) with h0 | h1
    · rcases hb (chain k) with k0 | k1
      · exact h0.trans k0.symm
      · exact ((zero_ne_one : (0 : ℝ) ≠ 1) (h0.symm.trans (e.mpr k1))).elim
    · exact h1.trans (e.mp h1).symm
  · refine ⟨fun h => ∑ j ∈ A, bit (chain h j), ?_, ?_, ?_⟩
    · intro h k hk
      exact sum_le_sum (fun j _ => bit_chain_le hk j)
    · intro h
      have hsum : ∑ j ∈ A, bit (chain h j) ≤ A.card := by
        simpa using sum_le_card_nsmul A (fun j => bit (chain h j)) 1
          (fun j _ => bit_le (chain h j))
      exact hsum.trans (hA.trans (Nat.le_add_right _ _))
    · intro h k hk he _ hp
      exact hd _ _ hp (same_bits A hk he)
  · refine ⟨_, rank_mono raw r parents.card, ?_, ?_⟩
    · intro h
      have H : parents.card ≤ s := (card_le_univ _).trans_eq (Fintype.card_fin s)
      exact (min_le_left _ _).trans (by omega)
    · intro h k _ he _ hp
      exact rank_determined hg hp he

/-- Exact finite lower bound for any gate producing the empirical mean. -/
theorem chain_bound {v : (Fin n → Bool) → Fin s → ℝ} (hv : Admissible q v)
    (out : Fin s) (hout : ∀ x, v x out = mean x) :
    n + 1 ≤ (1 + s*(2*q+2) + s*(s+1)) * 2^s := by
  classical
  choose a hmono hb hdet using records hv
  let B := 1 + s*(2*q+2) + s*(s+1)
  have hr (h : Fin (n+1)) : ∑ i, a i h < B := by
    have H : ∑ i, a i h ≤ s * (2*q+2+(s+1)) := by
      simpa using sum_le_card_nsmul univ (fun i => a i h) (2*q+2+(s+1)) (fun i _ => hb i h)
    rw [Nat.mul_add] at H
    unfold B
    omega
  let code : Fin (n+1) → Fin B × (Fin s → Bool) :=
    fun h => (⟨∑ i, a i h, hr h⟩, fun i => decide (v (chain h) i = 1))
  have ordered {h k} (hk : h ≤ k) (he : code h = code k) : h = k := by
    have same_sum : ∑ i, a i h = ∑ i, a i k := congrArg (fun p => p.1.val) he
    have same_a (i : Fin s) : a i h = a i k :=
      (sum_eq_sum_iff_of_le (s := univ) (fun j _ => hmono j hk)).mp same_sum i (mem_univ _)
    have same_v (i : Fin s) : v (chain h) i = v (chain k) i := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        apply hdet i h k hk (same_a i) _ ih
        have hh : decide (v (chain h) i = 1) = decide (v (chain k) i = 1) :=
          congrArg (fun p => p.2 i) he
        simpa using hh
    rcases hk.eq_or_lt with heq | hlt
    · exact heq
    · have hs := same_v out
      rw [hout, hout] at hs
      exact ((mean_chain_strict hlt).ne hs).elim
  have hinj : Function.Injective code := by
    intro h k he
    rcases le_total h k with hl | hl
    · exact ordered hl he
    · exact (ordered hl he.symm).symm
  simpa [B, Fintype.card_fun] using Fintype.card_le_of_injective code hinj


theorem no_raw_output (hn : 2 ≤ n) (j : Fin n) :
    ¬ ∀ x : Fin n → Bool, (bit (x j) : ℝ) = mean x := by
  intro H
  let i : Fin (n+1) := ⟨0, by omega⟩
  let k : Fin (n+1) := ⟨1, by omega⟩
  let l : Fin (n+1) := ⟨2, by omega⟩
  have h₁ := mean_chain_strict (show i < k from by simp [i,k,Fin.lt_def])
  have h₂ := mean_chain_strict (show k < l from by simp [k,l,Fin.lt_def])
  rw [← H, ← H] at h₁ h₂
  have h₃ : bit (chain i j) < bit (chain k j) := by exact_mod_cast h₁
  have h₄ : bit (chain k j) < bit (chain l j) := by exact_mod_cast h₂
  have := bit_le (chain l j)
  omega

/-- The additive loss compared with q is at most logarithmic in q. -/
theorem near_linear_bound {v : (Fin (2^q) → Bool) → Fin s → ℝ} (hv : Admissible q v)
    (out : Fin s) (hout : ∀ x, v x out = mean x) :
    q ≤ s + Nat.log2 (1 + 3*q*(q+1)) := by
  have h := chain_bound hv out hout
  by_cases hs : q ≤ s
  · omega
  have h₁ : 1 + s*(2*q+2) + s*(s+1) ≤ 1 + 3*q*(q+1) := by
    have H₁ := Nat.mul_le_mul_right (2*q+2) (Nat.le_of_not_ge hs)
    have H₂ := Nat.mul_le_mul (Nat.le_of_not_ge hs) (Nat.succ_le_succ (Nat.le_of_not_ge hs))
    nlinarith
  by_contra! ht
  have lt : (1 + 3*q*(q+1)).log2 < q-s := by omega
  have h₂ := (Nat.log2_lt (by omega)).mp lt
  have h₃ := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h₁ h₂) (show 0 < 2^s by positivity)
  rw [← pow_add, Nat.sub_add_cancel (by omega)] at h₃
  omega

private theorem quadratic_le_pow (m : ℕ) (hm : 16 ≤ m) :
    1 + 5*m*(m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

theorem linear_bound {v : (Fin (2^q) → Bool) → Fin s → ℝ} (hv : Admissible q v)
    (out : Fin s) (hout : ∀ x, v x out = mean x) (hq : 32 ≤ q) :
    q < 2*s := by
  have h := chain_bound hv out hout
  by_contra! hs
  let m := q/2
  have hm : 16 ≤ m := by unfold m; omega
  have hm' : s ≤ m := by unfold m; omega
  have hq' : q ≤ 2*m+1 := by unfold m; omega
  have h₁ : 1 + s*(2*q+2) + s*(s+1) ≤ 1 + 5*m*(m+1) := by
    have H₁ := Nat.mul_le_mul hm' (show 2*q+2 ≤ 4*m+4 by omega)
    have H₂ := Nat.mul_le_mul hm' (Nat.succ_le_succ hm')
    nlinarith
  have h₂ := Nat.mul_le_mul_right (2^s) (h₁.trans (quadratic_le_pow m hm))
  rw [← pow_add] at h₂
  have h₃ : 2^(m+s) ≤ 2^q := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  omega


/- Exact word circuit. Arguments to the decoder are ordered sign first,
   then magnitudes from highest to lowest. The word addition uses copied
   input vertices only. Each use of a scalar output bit costs one gate. -/

theorem weight_le (x : Fin n → Bool) : weight x ≤ n := by
  simpa [weight] using sum_le_card_nsmul univ (fun j => bit (x j)) 1 (fun j _ => bit_le (x j))

def wordSum {m : ℕ} (B : ℕ) (read : Fin m → ℕ → Fin n) (x : Fin n → Bool) : ℕ :=
  (∑ i, ∑ j ∈ range B, 2^j * bit (x (read i j))) % (2^B)

def digit (a j : ℕ) := a / 2^j % 2

def decode (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 - 2*f 0) * (∑ j ∈ range (2*q+1), (2:ℝ)^j * f (2*q+1-j)) / 2^q

def parentsAt (q : ℕ) (p : Fin (2*q+2) → Fin s) (values : Fin s → ℝ) (j : ℕ) : ℝ :=
  if hj : j < 2*q+2 then values (p ⟨j, hj⟩) else 0

/-- The small sublanguage used by the upper bound. -/
def WordProgram (q : ℕ) (v : (Fin n → Bool) → Fin s → ℝ) : Prop :=
  ∀ i,
    (∀ x, v x i = 0) ∨
    (∃ (m B j : ℕ) (read : Fin m → ℕ → Fin n), 0 < m ∧ j < B ∧
      ∀ x, v x i = (digit (wordSum B read x) j : ℝ)) ∨
    ∃ p : Fin (2*q+2) → Fin s, StrictMono p ∧ (∀ j, p j < i) ∧
      ∀ x, (∀ j, v x (p j) = 0 ∨ v x (p j) = 1) ∧
        v x i = decode q (parentsAt q p (v x))

private theorem digit_bool (a j : ℕ) :
    (digit a j : ℝ) = 0 ∨ (digit a j : ℝ) = 1 := by
  unfold digit
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with h|h <;> simp [h]

theorem WordProgram.admissible {v : (Fin n → Bool) → Fin s → ℝ} (hv : WordProgram q v) :
    Admissible q v := by
  intro i
  rcases hv i with h0 | ⟨m, B, j, read, _, _, hw⟩ | ⟨p, _, hp, hd⟩
  · exact Or.inl (fun x => Or.inl (h0 x))
  · left
    intro x
    rw [hw x]
    exact digit_bool _ _
  · right; left
    refine ⟨∅, by simp, ?_⟩
    intro x y he _
    rw [(hd x).2, (hd y).2]
    congr 1
    funext j
    unfold parentsAt
    split
    · exact he _ (hp _)
    · rfl

def copies (q : ℕ) (i : Fin (2^q)) (j : ℕ) : Fin (2^q) :=
  if j = 0 then i else ⟨0, by positivity⟩

private theorem one_word (x : Fin (2^q) → Bool) (i : Fin (2^q)) (k : ℕ) :
    (∑ j ∈ range (k+1), 2^j * bit (x (copies q i j))) =
      bit (x i) + (2^(k+1)-2) * bit (x ⟨0, by positivity⟩) := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h : 2 ≤ 2^(k+1) := Nat.one_lt_two_pow (by omega)
    have he : 2^(k+1+1) - 2 = 2^(k+1) - 2 + 2^(k+1) := by
      rw [pow_succ _ (k+1)]; omega
    rw [he, Nat.add_mul, add_assoc]
    simp [copies]

/-- Duplicating the first raw bit in every higher slot cancels modulo 2^(q+1). -/
theorem word_sum_exact (x : Fin (2^q) → Bool) :
    wordSum (q+1) (copies q) x = weight x := by
  have hw : weight x < 2^(q+1) := (weight_le x).trans_lt
    (Nat.pow_lt_pow_of_lt (by decide) (by omega))
  unfold wordSum
  simp_rw [one_word x]
  rw [sum_add_distrib, sum_const, card_fin, smul_eq_mul]
  have h₂ : 1 ≤ 2^q := Nat.one_le_pow _ _ (by decide)
  have he : 2^(q+1)-2 = 2 * (2^q - 1) := by rw [pow_succ]; omega
  rw [he]
  have hmul (b : ℕ) : 2^q * (2 * (2^q - 1) * b) = 2^(q+1) * ((2^q-1)*b) := by
    rw [pow_succ]; ring
  rw [hmul, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hw

theorem digits_exact (a k : ℕ) : ∑ j ∈ range k, 2^j * digit a j = a % 2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]
    rfl


def decoderInput (q : ℕ) (x : Fin (2^q) → Bool) (u : ℕ) : ℝ :=
  if u < q+1 then 0 else (digit (wordSum (q+1) (copies q) x) (2*q+1-u) : ℝ)

private theorem input_bool (x : Fin (2^q) → Bool) (u : ℕ) :
    decoderInput q x u = 0 ∨ decoderInput q x u = 1 := by
  unfold decoderInput
  split
  · exact Or.inl rfl
  · exact digit_bool _ _

theorem decoder_exact (x : Fin (2^q) → Bool) :
    decode q (decoderInput q x) = mean x := by
  have hsign : decoderInput q x 0 = 0 := by simp [decoderInput]
  have hl : ∑ j ∈ range (q+1), (2:ℝ)^j * decoderInput q x (2*q+1-j) =
      (weight x : ℝ) := by
    have hm : weight x < 2^(q+1) := (weight_le x).trans_lt
      (Nat.pow_lt_pow_of_lt (by decide) (by omega))
    have h := digits_exact (weight x) (q+1)
    rw [Nat.mod_eq_of_lt hm] at h
    refine Eq.trans ?_ (congrArg (fun z : ℕ => (z : ℝ)) h)
    dsimp only
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have he : 2*q+1-(2*q+1-j) = j := by omega
    have ht : ¬ 2*q+1-j < q+1 := by omega
    simp [decoderInput, ht, he, word_sum_exact]
  have hu : ∑ j ∈ range q, (2:ℝ)^(q+1+j) * decoderInput q x (2*q+1-(q+1+j)) = 0 := by
    apply sum_eq_zero
    intro j _
    have ht : 2*q+1-(q+1+j) < q+1 := by omega
    simp [decoderInput, ht]
  unfold decode
  have he : 2*q+1 = (q+1)+q := by omega
  rw [hsign, show range (2*q+1) = range ((q+1)+q) from congrArg range he,
    sum_range_add, hl, hu]
  simp [mean]

def wordValues (q : ℕ) (x : Fin (2^q) → Bool) (i : Fin (2*q+3)) : ℝ :=
  if i.val < 2*q+2 then decoderInput q x i.val else decode q (decoderInput q x)

theorem program_valid (q : ℕ) : WordProgram q (wordValues q) := by
  intro i
  by_cases hi : i.val < 2*q+2
  · by_cases hj : i.val < q+1
    · left; intro x; simp [wordValues, hi, decoderInput, hj]
    · right; left
      refine ⟨2^q, q+1, 2*q+1-i.val, copies q, by positivity, by omega, ?_⟩
      intro x
      simp [wordValues, hi, decoderInput, hj]
  · right; right
    refine ⟨Fin.castSucc, Fin.strictMono_castSucc, ?_, ?_⟩
    · intro j
      simp only [Fin.lt_def, Fin.coe_castSucc]
      omega
    intro x
    have hn (j : Fin (2*q+2)) : wordValues q x j.castSucc = decoderInput q x j.val := by
      simp [wordValues, j.isLt]
    constructor
    · intro j
      rw [hn]
      exact input_bool _ _
    · have hx (j : ℕ) (hj : j < 2*q+2) :
          parentsAt q Fin.castSucc (wordValues q x) j = decoderInput q x j := by
        rw [parentsAt, dif_pos hj]
        exact hn _
      rw [wordValues, if_neg hi]
      unfold decode
      rw [hx _ (by omega)]
      have hs : ∑ j ∈ range (2*q+1), (2:ℝ)^j * parentsAt q Fin.castSucc (wordValues q x)
          (2*q+1-j) = ∑ j ∈ range (2*q+1), (2:ℝ)^j * decoderInput q x (2*q+1-j) := by
        apply sum_congr rfl
        intro j _
        rw [hx _ (by omega)]
      rw [hs]

theorem word_upper (q : ℕ) :
    ∃ v : (Fin (2^q) → Bool) → Fin (2*q+3) → ℝ,
      WordProgram q v ∧ (∀ x, v x (Fin.last (2*q+2)) = mean x) := by
  refine ⟨wordValues q, program_valid q, ?_⟩
  intro x
  simp [wordValues, decoder_exact]


/- The pre-normalized uniform head, with zero query, key and feedforward maps. -/

def slopes : Fin 8 → ℝ := ![1,-1,-1,1,0,0,0,0]
def offsets : Fin 8 → ℝ := ![0,0,1,-1,1,-1,0,0]
def valueMap : Fin 8 → ℝ := ![1,0,0,0,0,0,0,0]
def writeMap : Fin 8 → ℝ := ![0,0,0,0,0,0,1,0]
def readMap : Fin 8 → ℝ := writeMap

def token (b : Bool) (i : Fin 8) := slopes i * (bit b : ℝ) + offsets i

def center (u : Fin 8 → ℝ) (i : Fin 8) := u i - (∑ j, u j) / 8

def normalize (u : Fin 8 → ℝ) (i : Fin 8) :=
  center u i / Real.sqrt (1/2 + (∑ j, (center u j)^2) / 8)

def value (b : Bool) := ∑ j, valueMap j * normalize (token b) j

def denominator (n : ℕ) := ∑ _j : Fin n, Real.exp 0

def row (x : Fin n → Bool) :=
  ∑ j, (Real.exp 0 / denominator n) * value (x j)

def block (x : Fin n → Bool) (i : Fin n) :=
  ∑ j, readMap j * (token (x i) j + writeMap j * row x)

theorem eleven_coefficients :
    #{i | slopes i ≠ 0} + #{i | offsets i ≠ 0} + #{i | valueMap i ≠ 0} +
      #{i | writeMap i ≠ 0} + #{i | readMap i ≠ 0} = 11 := by
  norm_num [card_filter, Fin.sum_univ_succ, slopes, offsets, valueMap, writeMap, readMap]

theorem token_moments (b : Bool) :
    (∑ i, token b i) = 0 ∧ (∑ i, (token b i)^2) = 4 := by
  cases b <;> norm_num [Fin.sum_univ_succ, token, slopes, offsets, bit]

theorem fixed_token (b : Bool) : normalize (token b) = token b := by
  have hc : center (token b) = token b := by
    ext j
    simp [center, (token_moments b).1]
  ext j
  rw [normalize, hc, (token_moments b).2]
  norm_num

theorem value_eq (b : Bool) : value b = (bit b : ℝ) := by
  rw [value, fixed_token]
  simp [Fin.sum_univ_succ, valueMap, token, slopes, offsets]

theorem denominator_eq (n : ℕ) : denominator n = (n : ℝ) := by
  simp [denominator]

private theorem partial_sum (x : Fin n → Bool) (A : Finset (Fin n)) :
    (∑ j ∈ A, (Real.exp 0 / denominator n) * value (x j)) =
       (↑(∑ j ∈ A, bit (x j)) : ℝ) / n := by
  simp_rw [value_eq, denominator_eq, Real.exp_zero]
  rw [← mul_sum, Nat.cast_sum]
  ring

theorem block_exact (x : Fin n → Bool) (i : Fin n) : block x i = mean x := by
  have hrow : row x = mean x := partial_sum x univ
  unfold block
  rw [hrow]
  simp [Fin.sum_univ_succ, readMap, writeMap, token, slopes, offsets]

/-- A stored scalar belongs to the signed dyadic grid. -/
def OnGrid (q : ℕ) (z : ℝ) : Prop :=
  ∃ j : ℤ, |j| < 2^(2*q+1) ∧ z = (j : ℝ) / 2^q

theorem dyadic_on_grid {m : ℕ} (h : m ≤ 2^q) : OnGrid q ((m : ℝ) / 2^q) := by
  refine ⟨m, ?_, by simp⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast lt_of_le_of_lt h (Nat.pow_lt_pow_of_lt (by decide)
    (show q < 2*q+1 by omega))

theorem integer_on_grid {m : ℤ} (h : |m| ≤ 2^q) : OnGrid q (m : ℝ) := by
  refine ⟨m * 2^q, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ 2^q by positivity)]
    calc
      _ ≤ (2:ℤ)^q * 2^q := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 2^(2*q) := by rw [← pow_add, two_mul]
      _ < 2^(2*q+1) := by
        rw [pow_succ]
        have : 0 < (2:ℤ)^(2*q) := by positivity
        omega
  · push_cast
    exact (mul_div_cancel_right₀ _ (by positivity)).symm

theorem partial_sum_on_grid (x : Fin (2^q) → Bool) (A : Finset (Fin (2^q))) :
    OnGrid q (∑ j ∈ A, (Real.exp 0 / denominator (2^q)) * value (x j)) := by
  rw [partial_sum, Nat.cast_pow, Nat.cast_ofNat]
  apply dyadic_on_grid
  have ha : A.card ≤ 2^q := (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply le_trans _ ha
  simpa using sum_le_card_nsmul A (fun j => bit (x j)) 1 (fun j _ => bit_le (x j))

theorem attention_on_grid (x : Fin (2^q) → Bool) (i : Fin (2^q)) :
    OnGrid q (denominator (2^q)) ∧ OnGrid q (Real.exp 0 / denominator (2^q)) ∧
      OnGrid q (block x i) := by
  rw [denominator_eq, Real.exp_zero, block_exact, mean]
  push_cast
  refine ⟨?_, ?_, dyadic_on_grid (weight_le x)⟩
  · have h := integer_on_grid (q:=q) (m := 2^q) (by rw [abs_of_nonneg (by positivity)])
    simpa using h
  · simpa using dyadic_on_grid (q:=q) (Nat.one_le_pow q 2 (by decide))


theorem mean_on_grid (x : Fin (2^q) → Bool) : OnGrid q (mean x) := by
  unfold mean
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact dyadic_on_grid (weight_le x)

theorem word_values_on_grid (x : Fin (2^q) → Bool) (i : Fin (2*q+3)) :
    OnGrid q (wordValues q x i) := by
  unfold wordValues
  split
  · rcases input_bool x i.val with h | h
    · rw [h]
      simpa using integer_on_grid (q:=q) (m:=0) (by simp)
    · rw [h]
      simpa using integer_on_grid (q:=q) (m:=1) (by simp; exact one_le_pow₀ (by norm_num))
  · rw [decoder_exact]
    exact mean_on_grid x

theorem denominator_subsum_on_grid (A : Finset (Fin (2^q))) :
    OnGrid q (∑ _j ∈ A, Real.exp 0) := by
  have h : A.card ≤ 2^q := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hz : |(A.card:ℤ)| ≤ 2^q := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  simpa using integer_on_grid hz

theorem inverse_power_on_grid {k : ℕ} (hk : k ≤ q) : OnGrid q (1 / (2:ℝ)^k) := by
  have he : (1:ℝ)/2^k = (↑(2^(q-k):ℕ):ℝ)/2^q := by
    push_cast
    rw [show (2:ℝ)^q = 2^(q-k)*2^k by rw [← pow_add, Nat.sub_add_cancel hk]]
    field_simp
  rw [he]
  exact dyadic_on_grid (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

private theorem small_integer_sum (hq : 3 ≤ q) (f : Fin 8 → ℝ)
    (hf : ∀ i, ∃ z : ℤ, |z| ≤ 1 ∧ f i = z) (A : Finset (Fin 8)) :
    OnGrid q (∑ i ∈ A, f i) := by
  choose z hz he using hf
  have ha : A.card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hq' : 8 ≤ (2:ℤ)^q := by
    exact_mod_cast (show 8 ≤ (2:ℕ)^q from Nat.pow_le_pow_right (n:=2) (by decide) hq)
  have hs : |∑ i ∈ A, z i| ≤ 2^q := by
    refine (abs_sum_le_sum_abs z A).trans ?_
    have ht : ∑ i ∈ A, |z i| ≤ (A.card:ℤ) := by
      simpa using sum_le_card_nsmul A (fun i => |z i|) 1 (fun i _ => hz i)
    exact ht.trans (le_trans (by exact_mod_cast ha) hq')
  simp_rw [he]
  rw [← Int.cast_sum]
  exact integer_on_grid hs

private theorem token_ternary (b : Bool) (i : Fin 8) :
    token b i = -1 ∨ token b i = 0 ∨ token b i = 1 := by
  cases b <;> fin_cases i <;> norm_num [token, slopes, offsets, bit]

theorem normalization_subsums (hq : 3 ≤ q) (b : Bool) (A : Finset (Fin 8)) :
    OnGrid q (∑ i ∈ A, token b i) ∧ OnGrid q (∑ i ∈ A, (center (token b) i)^2) := by
  constructor
  · apply small_integer_sum hq
    intro i
    rcases token_ternary b i with hm | h0 | h1
    · exact ⟨-1, by norm_num, by simpa using hm⟩
    · exact ⟨0, by norm_num, by simpa using h0⟩
    · exact ⟨1, by norm_num, by simpa using h1⟩
  · apply small_integer_sum hq
    intro i
    simp [center, (token_moments b).1]
    rcases token_ternary b i with hm | h0 | h1
    · exact ⟨1, by norm_num, by norm_num [hm]⟩
    · exact ⟨0, by norm_num, by norm_num [h0]⟩
    · exact ⟨1, by norm_num, by norm_num [h1]⟩

theorem normalization_on_grid (hq : 3 ≤ q) (b : Bool) :
    OnGrid q ((∑ i, token b i) / 8) ∧
    OnGrid q ((∑ i, (center (token b) i)^2) / 8) ∧
    OnGrid q (Real.sqrt (1/2 + (∑ i, (center (token b) i)^2) / 8)) ∧
    ∀ i, OnGrid q (normalize (token b) i) := by
  have hc : center (token b) = token b := by
    ext j
    simp [center, (token_moments b).1]
  rw [hc, (token_moments b).1, (token_moments b).2, fixed_token]
  have h₀ : OnGrid q 0 := by simpa using integer_on_grid (q:=q) (m:=0) (by simp)
  have h₁ : OnGrid q 1 := by simpa using integer_on_grid (q:=q) (m:=1) (by simp; exact one_le_pow₀ (by norm_num))
  have hhalf := inverse_power_on_grid (q:=q) (k:=1) (by omega)
  refine ⟨by simpa using h₀, ?_, ?_, fun i => ?_⟩
  · norm_num at hhalf ⊢
    exact hhalf
  · norm_num
    exact h₁
  · simpa using (normalization_subsums hq b {i}).1

theorem residual_on_grid (hq : 3 ≤ q) (x : Fin (2^q) → Bool) (i : Fin (2^q)) (j : Fin 8) :
    OnGrid q (token (x i) j + writeMap j * row x) := by
  by_cases hj : j = 6
  · have hrow : row x = mean x := partial_sum x univ
    rw [hrow, hj]
    simpa [token, slopes, offsets, writeMap] using mean_on_grid x
  · have hz : writeMap j = 0 := by fin_cases j <;> first | rfl | contradiction
    rw [hz, zero_mul, add_zero]
    simpa using (normalization_subsums hq (x i) {j}).1


/-- A class of circuits can be identified by the traces it permits on the Boolean cube.
It suffices that every trace has the allowed gate types and that the specific word
addition circuit belongs to the class. The class need not contain all Boolean tests. -/
def meanCosts (q : ℕ)
    (accept : ∀ s : ℕ, ((Fin (2^q) → Bool) → Fin s → ℝ) → Prop) : Set ℕ :=
  {s | ∃ v, accept s v ∧ (∀ x i, OnGrid q (v x i)) ∧
    ((∃ i, ∀ x, v x i = mean x) ∨ (∃ j, ∀ x : Fin (2^q) → Bool, (bit (x j) : ℝ) = mean x))}

theorem minimum_bound (hq : 3 ≤ q)
    (accept : ∀ s : ℕ, ((Fin (2^q) → Bool) → Fin s → ℝ) → Prop)
    (lower : ∀ s v, accept s v → Admissible q v)
    (upper : accept (2*q+3) (wordValues q)) :
    ∃ s, IsLeast (meanCosts q accept) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) := by
  classical
  have hword : 2*q+3 ∈ meanCosts q accept := by
    exact ⟨wordValues q, upper, word_values_on_grid, Or.inl
      ⟨Fin.last (2*q+2), by intro x; simp [wordValues, decoder_exact]⟩⟩
  have hex : ∃ s, s ∈ meanCosts q accept := ⟨_, hword⟩
  let s := Nat.find hex
  have hmin : IsLeast (meanCosts q accept) s := ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  obtain ⟨v, hv, _, ho⟩ := hmin.1
  rcases ho with ⟨i, hi⟩ | ⟨j, hj⟩
  · have H := lower s v hv
    exact ⟨s, hmin, chain_bound H i hi, hmin.2 hword, near_linear_bound H i hi,
      linear_bound H i hi⟩
  · exact (no_raw_output (Nat.one_lt_two_pow (by omega)) j hj).elim


theorem minimum_admissible (hq : 3 ≤ q) :
    ∃ s, IsLeast (meanCosts q (fun _ => Admissible q)) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) :=
  minimum_bound hq _ (fun _ _ hv => hv) (program_valid q).admissible

theorem minimum_word_program (hq : 3 ≤ q) :
    ∃ s, IsLeast (meanCosts q (fun _ => WordProgram q)) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) :=
  minimum_bound hq _ (fun _ _ hv => hv.admissible) (program_valid q)

end
end Separation.Grid
