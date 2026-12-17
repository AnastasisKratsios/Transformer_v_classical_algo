import Separation.Wiring

/-!
Scalar gates on the Boolean promise. A topological list records one real
number per gate and input. A raw argument can occur several times, by using
fresh copies. A computed argument has to precede the gate and cannot be
repeated. The order of the slots is the order in which a gate reads them.
Unused gates are harmless for the lower bound. The explicit program has
a single final decoder using every other computed gate.

The argument below also works with a larger selection of Boolean tests
or different binary modular arithmetic. The separate theorem scalar_minimum
covers that enlargement.
-/

noncomputable section
open Finset
namespace Separation.Grid

variable {n s q : ℕ}

def wired {I : Type} (i : Fin s) (p : I → Parent n s) : Prop :=
  (∀ j, earlier i (p j)) ∧
  ∀ j k a, p j = .inr a → p k = .inr a → j = k

def isBit (t : ℝ) : Prop := t = 0 ∨ t = 1

def residue (q : ℕ) (t : ℝ) : ℝ :=
  let u : ℤ := if t < 0 then -⌊|t| * 2^q⌋ else ⌊|t| * 2^q⌋
  let b : ℤ := 2^(2*q)
  (((u + b) % (2*b) - b : ℤ) : ℝ) / 2^q

def ceiling (q : ℕ) (t : ℝ) : ℝ :=
  let b : ℝ := 2^(q+1) - 1/2^q
  min b (max (-b) (⌈t⌉ : ℤ))

def binaryDigit (t : ℝ) : ℕ := if t = 1 then 1 else 0

def unsigned {B : ℕ} (a : Fin B → ℝ) : ℕ :=
  ∑ j, 2^j.val * binaryDigit (a j)

inductive Logic where
  | both | either | nand | xor | implies

def Logic.test (op : Logic) (a b : ℝ) : Prop :=
  match op with
  | .both => a = 1 ∧ b = 1
  | .either => a = 1 ∨ b = 1
  | .nand => ¬(a = 1 ∧ b = 1)
  | .xor => a ≠ b
  | .implies => a = 1 → b = 1

/-- Each predicate supplies a single bit. Finite verification is expanded.
Shifts use zero outside the word. Bit encodings use sign and magnitude. -/
inductive Predicate (q : ℕ) : (m : ℕ) → ((Fin m → ℝ) → Prop) →
    ((Fin m → ℝ) → Prop) → Prop where
  | half (a : ℝ) : OnGrid q a → Predicate q 1 (fun _ => True) (fun u => a ≤ u 0)
  | interval (a b : ℝ) : OnGrid q a → OnGrid q b →
      Predicate q 1 (fun _ => True) (fun u => a ≤ u 0 ∧ u 0 ≤ b)
  | point {m : ℕ} (a : Fin m → ℝ) : (∀ j, OnGrid q (a j)) →
      Predicate q m (fun _ => True) (fun u => u = a)
  | equal : Predicate q 2 (fun _ => True) (fun u => u 0 = u 1)
  | neg : Predicate q 1 (fun u => isBit (u 0)) (fun u => u 0 = 0)
  | logical (op : Logic) : Predicate q 2 (fun u => ∀ j, isBit (u j))
      (fun u => op.test (u 0) (u 1))
  | majority (m : ℕ) : Predicate q m (fun u => ∀ j, isBit (u j))
      (fun u => m ≤ 2 * (∑ j, binaryDigit (u j)))
  | sign : Predicate q 1 (fun _ => True) (fun u => u 0 < 0)
  | magnitude (j : Fin (2*q+1)) : Predicate q 1 (fun _ => True)
      (fun u => digit ⌊|u 0| * 2^q⌋₊ j.val = 1)
  | left {m : ℕ} (j : Fin m) : Predicate q m (fun u => ∀ k, isBit (u k))
      (fun u => ∃ k, k.val + 1 = j.val ∧ u k = 1)
  | right {m : ℕ} (j : Fin m) : Predicate q m (fun u => ∀ k, isBit (u k))
      (fun u => ∃ k, j.val + 1 = k.val ∧ u k = 1)
  | product (B : ℕ) (j : Fin (2*B)) :
      Predicate q (B+B) (fun u => ∀ k, isBit (u k))
        (fun u => digit (unsigned (fun i : Fin B => u (Fin.castAdd B i)) *
                         unsigned (fun i : Fin B => u (Fin.natAdd B i))) j.val = 1)

def sumDigit {m : ℕ} (B j : ℕ) (a : Fin m → ℕ → ℝ) : ℕ :=
  digit ((∑ k, ∑ l ∈ range B, 2^l * binaryDigit (a k l)) % 2^B) j

def unpack (q : ℕ) (u : Fin (2*q+2) → ℝ) : ℝ :=
  decode q (fun j => if hj : j < 2*q+2 then u ⟨j,hj⟩ else 0)

/-- One constructor per scalar output. In an unsigned addition the inputs
above bit B-1 are ignored and need no wires. -/
inductive GridGate (q : ℕ) (v : Trace n s) (i : Fin s) : Prop where
  | const (a : ℝ) : OnGrid q a → (∀ x, v x i = a) → GridGate q v i
  | copy (p : Parent n s) : earlier i p → (∀ x, v x i = read v x p) → GridGate q v i
  | ceil (p : Parent n s) : earlier i p → (∀ x, v x i = ceiling q (read v x p)) → GridGate q v i
  | modular (p : Fin 2 → Parent n s) (mul : Bool) : wired i p →
      (∀ x, v x i = residue q (if mul then read v x (p 0) * read v x (p 1)
                                else read v x (p 0) + read v x (p 1))) → GridGate q v i
  | test {m : ℕ} (p : Fin m → Parent n s) (d f : (Fin m → ℝ) → Prop) :
      0 < m → wired i p → Predicate q m d f →
      (∀ x, let u := fun j => read v x (p j)
            d u ∧ ((v x i = 1 ∧ f u) ∨ (v x i = 0 ∧ ¬f u))) → GridGate q v i
  | addition {m B j : ℕ} (p : Fin m → ℕ → Parent n s) : 0 < m → j < B →
      wired i (fun a : Fin m × Fin B => p a.1 a.2.val) →
      (∀ x k l, l < B → isBit (read v x (p k l))) →
      (∀ x, v x i = (sumDigit B j (fun k l => read v x (p k l)) : ℝ)) → GridGate q v i
  | decoder (p : Fin (2*q+2) → Parent n s) : wired i p →
      (∀ x j, isBit (read v x (p j))) →
      (∀ x, v x i = unpack q (fun j => read v x (p j))) → GridGate q v i
  | order {m : ℕ} (raw : Fin m → Fin n) (P : Finset (Fin s)) (r : ℕ) :
      (r = m + P.card ∨ 2*r = m + P.card + 1) →
      RankGate v i raw P r → GridGate q v i

def GridProgram (q : ℕ) (v : Trace n s) : Prop := ∀ i, GridGate q v i

theorem GridProgram.scalar {v : Trace n s} (h : GridProgram q v) : ScalarTrace q v := by
  intro i
  cases h i with
  | const a _ he =>
    right; left
    exact ⟨0, by omega, Fin.elim0, fun _ => a, fun j => Fin.elim0 j, he⟩
  | copy p hp he =>
    right; left
    exact ⟨1, by omega, fun _ => p, fun u => u 0, fun _ => hp, he⟩
  | ceil p hp he =>
    right; left
    exact ⟨1, by omega, fun _ => p, fun u => ceiling q (u 0), fun _ => hp, he⟩
  | modular p mul hp he =>
    right; left
    exact ⟨2, by omega, p, fun u => residue q (if mul then u 0 * u 1 else u 0 + u 1), hp.1, he⟩
  | test p d f _ _ _ he =>
    left; intro x
    rcases (he x).2 with h1 | h0
    · exact Or.inr h1.1
    · exact Or.inl h0.1
  | addition p _ _ _ _ he =>
    left; intro x
    rw [he]
    unfold sumDigit digit
    have hmod := Nat.mod_two_eq_zero_or_one
    exact_mod_cast hmod _
  | decoder p hp _ he =>
    right; left
    exact ⟨_, le_rfl, p, unpack q, hp.1, he⟩
  | order raw P r _ hr =>
    exact Or.inr (Or.inr ⟨_,raw,P,r,hr⟩)

theorem words_grid_program {v : Trace n s} (h : WordProgram q v) : GridProgram q v := by
  intro i
  rcases h i with h0 | ⟨m,B,j,r,hm,hj,he⟩ | ⟨p,hp,hi,he⟩
  · exact .const 0 (by simpa using integer_on_grid (q:=q) (m:=0) (by simp)) h0
  · refine .addition (B:=B) (j:=j) (fun a b => .inl (r a b)) hm hj
        ⟨fun _ => trivial, fun _ _ _ h' => by cases h'⟩ ?_ ?_
    · intro x a b _
      simp only [read, isBit]
      cases x (r a b) <;> simp [bit]
    · intro x
      rw [he]
      have hbit (b : Bool) : binaryDigit (bit b : ℝ) = bit b := by
        cases b <;> simp [binaryDigit,bit]
      simp only [sumDigit, read, hbit, wordSum]
  · refine .decoder (fun j => .inr (p j)) ⟨hi, ?_⟩ (fun x => (he x).1) (fun x => (he x).2)
    intro j k a hj hk
    exact hp.injective (Sum.inr.inj (hj.trans hk.symm))


/-- In the attaining upper-bound construction the final decoder reads
the other 2*q+2 gates once each, in order. Every raw variable occurs
in a low bit and every stored gate output lies on the grid. -/
theorem decoder_wiring (q : ℕ) :
    GridProgram q (wordValues q) ∧
    (∀ x i, OnGrid q (wordValues q x i)) ∧
    (∀ i : Fin (2^q), copies q i 0 = i) ∧
    StrictMono (Fin.castSucc : Fin (2*q+2) → Fin (2*q+3)) ∧
    (∀ i : Fin (2*q+3), i ≠ Fin.last (2*q+2) → ∃ j : Fin (2*q+2), j.castSucc = i) ∧
    (∀ x, wordValues q x (Fin.last (2*q+2)) =
        unpack q (fun j => wordValues q x j.castSucc)) ∧
    (∀ x, wordValues q x (Fin.last (2*q+2)) = mean x) := by
  refine ⟨words_grid_program (program_valid q),word_values_on_grid,
    fun i => by simp [copies],Fin.strictMono_castSucc,?_,?_,?_⟩
  · intro i hi
    have hj : i.val ≠ 2*q+2 := fun h => hi (Fin.ext h)
    exact ⟨⟨i.val, by omega⟩,rfl⟩
  · intro x
    have hd (j : ℕ) (hj : j < 2*q+2) :
        (if h : j < 2*q+2 then wordValues q x (Fin.castSucc ⟨j,h⟩) else 0) =
        decoderInput q x j := by
      simp [hj,wordValues]
    rw [show wordValues q x (Fin.last (2*q+2)) = decode q (decoderInput q x) by
      simp [wordValues]]
    unfold unpack decode
    dsimp only
    rw [hd 0 (by omega)]
    have hs : ∑ j ∈ range (2*q+1), (2:ℝ)^j *
        decoderInput q x (2*q+1-j) =
        ∑ j ∈ range (2*q+1), (2:ℝ)^j *
        (if h : 2*q+1-j < 2*q+2 then
          wordValues q x (Fin.castSucc ⟨2*q+1-j,h⟩) else 0) := by
      apply sum_congr rfl
      intro j _
      rw [hd _ (by omega)]
    rw [hs]
  · intro x
    simp [wordValues, decoder_exact]

theorem dictionary_minimum (hq : 3 ≤ q) :
    ∃ s, IsLeast (meanCosts q (fun _ => GridProgram q)) s ∧
      2^q+1 ≤ (1+s*(2*q+2)+s*(s+1))*2^s ∧ s ≤ 2*q+3 ∧
      q ≤ s + Nat.log2 (1 + 3*q*(q+1)) ∧ (32 ≤ q → q < 2*s) :=
  restricted_minimum hq _ (fun _ _ h => h.scalar) (fun _ _ => words_grid_program)

end Separation.Grid
