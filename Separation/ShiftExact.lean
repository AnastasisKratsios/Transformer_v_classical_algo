import Separation.ShiftUpper
import Separation.Lift

/-! Exact scalar call counts and the explicit attention realization.
The two maps use, respectively, disjoint input coordinates for queries and
centres, and a single shared input vector. All identities are on the closed cube. -/

noncomputable section
namespace Separation.Shift

variable {n : ℕ}

/-- Agreement only on the cube is enough. All circuits may use arbitrary
real constants, with no limit on their magnitude or bit complexity. -/
def callCounts {δ κ : Type} (F : κ → (δ → ℝ) → ℝ) : Set ℕ :=
  {m | ∃ C : Set ℝ, C.Finite ∧ ∃ g : Fin m → (δ → ℝ) → ℝ, Program C g ∧
    ∃ out : κ → (δ → ℝ) → ℝ, (∀ k, Elementary C (Set.range g) (out k)) ∧
      ∀ k z, (∀ i, |z i| ≤ 1) → out k z = F k z}

theorem free_minimum [NeZero n] :
    IsLeast (callCounts (freeRow (n := n))) (n * (n - 1)) := by
  constructor
  · exact ⟨constants,constants_finite,freeCalls 0,free_program 0,freeRow,
      fun i => (free_readout 0 i).2,fun _ _ _ => rfl⟩
  · rintro m ⟨C,hC,g,hg,out,ho,he⟩
    exact free_lower hC.countable hg ho he

theorem tied_minimum [NeZero n] :
    IsLeast (callCounts (fun i : Fin n => fun z : Fin n → ℝ => row (z i) z)) (n.choose 2) := by
  constructor
  · exact ⟨constants,constants_finite,tiedCalls n,tied_program n,fun i z => row (z i) z,
      fun i => (tied_readout i).2,fun _ _ _ => rfl⟩
  · rintro m ⟨C,hC,g,hg,out,ho,he⟩
    exact tied_lower hC.countable hg ho he

/-- The charged operation is a scalar exp or log call, evaluated once and reused.
The bound r is the largest allowed radical order. -/
def admissibleCallCounts {δ κ : Type} (r : ℕ) (F : κ → (δ → ℝ) → ℝ) : Set ℕ :=
  {m | ∃ C : Set ℝ, C.Finite ∧ ∃ g : Fin m → (δ → ℝ) → ℝ, AdmissibleProgram r C g ∧
    ∃ out : κ → (δ → ℝ) → ℝ, (∀ k, Admissible r C (Set.range g) (out k)) ∧
      ∀ k z, (∀ i, |z i| ≤ 1) → out k z = F k z}

theorem admissible_subset {δ κ : Type} (r : ℕ) (F : κ → (δ → ℝ) → ℝ) :
    admissibleCallCounts r F ⊆ callCounts F := by
  rintro m ⟨C,hC,g,hg,out,ho,he⟩
  exact ⟨C,hC,g,hg.program,out,fun i => (ho i).elementary,he⟩

theorem free_admissible_minimum [NeZero n] (r : ℕ) :
    IsLeast (admissibleCallCounts r (freeRow (n := n))) (n * (n-1)) := by
  constructor
  · exact ⟨constants,constants_finite,freeCalls 0,free_admissible_program 0,freeRow,
      fun i => (free_admissible_readout 0 i).2,fun _ _ _ => rfl⟩
  · exact fun _ h => free_minimum.2 (admissible_subset r _ h)

theorem tied_admissible_minimum [NeZero n] (r : ℕ) :
    IsLeast (admissibleCallCounts r (fun i : Fin n => fun z : Fin n → ℝ => row (z i) z))
      (n.choose 2) := by
  constructor
  · exact ⟨constants,constants_finite,tiedCalls n,tied_admissible_program n,fun i z => row (z i) z,
      fun i => (tied_admissible_readout i).2,fun _ _ _ => rfl⟩
  · exact fun _ h => tied_minimum.2 (admissible_subset r _ h)

/-- Both exact minima hold even without radicals. The separate token lift uses
an order-two radical and therefore needs r ≥ 2 if implemented in the same language. -/
theorem exact_mean_shift (n r : ℕ) (hn : 2 ≤ n) (η : ℝ) (hη : 0 < η) :
    IsLeast (admissibleCallCounts r (freeRow (n := n))) (n * (n-1)) ∧
    IsLeast (admissibleCallCounts r (fun i : Fin n => fun z : Fin n → ℝ => row (z i) z))
      (n.choose 2) ∧
    ((∑ i, Lift.count (Lift.query η i)) + (∑ i, Lift.count (Lift.key η i)) +
      (∑ i, Lift.count (Lift.value η i)) + (∑ i, Lift.count (Lift.writeMap i)) +
      Lift.count Lift.readMap = 7) ∧
    ((∑ _i : Fin n, ∑ j, (Lift.liftExpr j).gates) = 26 * n) ∧
    ∀ x y : Fin n → ℝ, (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) → ∀ i,
      (fun k => (Lift.liftExpr k).eval (x i) (y i)) = Lift.token (x i) (y i) ∧
      Lift.block η x y i = row (x i) y ∧ Lift.block η y y i = row (y i) y := by
  haveI : NeZero n := ⟨by omega⟩
  exact ⟨free_admissible_minimum r,tied_admissible_minimum r,Lift.seven_coefficients hη,Lift.lift_cost n,
    fun _ _ hx hy i => ⟨Lift.lift_eval (hx i) (hy i), Lift.block_exact hη hx hy i,
      Lift.tied_exact hη hy i⟩⟩


namespace DenseEvaluation

/-! A dense evaluation schedule. Scalar arithmetic, reciprocal, square root
and exponential each cost one operation. Each sum starts from zero. Constants,
stored values and wiring are free. A computed vector can be reused. -/

structure Run (α : Type) where
  value : α
  cost : ℕ

def Run.pass {α β : Type} (a : Run α) (b : α → Run β) : Run β :=
  ⟨(b a.value).value, a.cost + (b a.value).cost⟩

def vector {α : Type} {k : ℕ} (f : Fin k → Run α) : Run (Fin k → α) :=
  ⟨fun i => (f i).value, ∑ i, (f i).cost⟩

def add (x y : ℝ) : Run ℝ := ⟨x+y,1⟩
def multiply (x y : ℝ) : Run ℝ := ⟨x*y,1⟩
def reciprocal (x : ℝ) : Run ℝ := ⟨x⁻¹,1⟩
def squareRoot (x : ℝ) : Run ℝ := ⟨Real.sqrt x,1⟩
def exponential (x : ℝ) : Run ℝ := ⟨Real.exp x,1⟩
def sum {d : ℕ} (v : Fin d → ℝ) : Run ℝ := ⟨∑ i, v i,d⟩

def dot {d : ℕ} (u v : Fin d → ℝ) : Run ℝ :=
  (vector fun i => multiply (u i) (v i)).pass sum

def normalize (η : ℝ) (u : Fin 12 → ℝ) : Run (Fin 12 → ℝ) :=
  (sum u).pass fun s =>
  (multiply s (12:ℝ)⁻¹).pass fun μ =>
  (multiply (-1) μ).pass fun negμ =>
  (vector fun i => add (u i) negμ).pass fun v =>
  (vector fun i => multiply (v i) (v i)).pass fun w =>
  (sum w).pass fun t =>
  (multiply t (12:ℝ)⁻¹).pass fun var =>
  (add η var).pass fun a =>
  (squareRoot a).pass fun b =>
  (reciprocal b).pass fun c =>
  vector fun i => multiply (v i) c

def project (W : Fin 2 → Fin 12 → ℝ) (u : Fin 12 → ℝ) : Run (Fin 2 → ℝ) :=
  vector fun k => dot (W k) u

def weights (q : Fin 2 → ℝ) (K : Fin n → Fin 2 → ℝ) : Run (Fin n → ℝ) :=
  vector fun j => (dot q (K j)).pass fun a =>
    (multiply a (Real.sqrt 2)⁻¹).pass exponential

def weightedValues (w : Fin n → ℝ) (V : Fin n → Fin 2 → ℝ) : Run (Fin 2 → ℝ) :=
  (sum w).pass fun s =>
  (reciprocal s).pass fun d =>
  vector fun k => (dot w (fun j => V j k)).pass fun a => multiply a d

def write (u : Fin 12 → ℝ) (v : Fin 2 → ℝ) : Run ℝ :=
  (vector fun i => (dot (Lift.writeMap i) v).pass (add (u i))).pass (dot Lift.readMap)

def sweep (η : ℝ) (x y : Fin n → ℝ) : Run (Fin n → ℝ) :=
  (vector fun i => normalize η (Lift.token (x i) (y i))).pass fun z =>
  (vector fun i => project (Lift.query η) (z i)).pass fun Q =>
  (vector fun i => project (Lift.key η) (z i)).pass fun K =>
  (vector fun i => project (Lift.value η) (z i)).pass fun V =>
  vector fun i => (weights (Q i) K).pass fun w =>
    (weightedValues w V).pass (write (Lift.token (x i) (y i)))

theorem normalize_value (η : ℝ) (u : Fin 12 → ℝ) :
    (normalize η u).value = Lift.normalize η u := by
  ext i
  simp only [normalize,Run.pass,add,multiply,vector,sum,squareRoot,reciprocal,
    Lift.normalize,Lift.center,neg_one_mul,sub_eq_add_neg,div_eq_mul_inv,pow_two]

theorem dot_value {d : ℕ} (u v : Fin d → ℝ) : (dot u v).value = Lift.dot u v := rfl

theorem sweep_value (η : ℝ) (x y : Fin n → ℝ) :
    (sweep η x y).value = Lift.block η x y := by
  ext i
  simp only [sweep,Run.pass,vector,normalize_value,project,weights,weightedValues,
    write,dot_value,sum,exponential,reciprocal,multiply,add,Lift.block,Lift.head,
    Lift.score,Lift.project,Lift.dot,div_eq_mul_inv]

theorem sweep_cost (η : ℝ) (x y : Fin n → ℝ) :
    (sweep η x y).cost = 11*n^2 + 297*n := by
  simp only [sweep,Run.pass,vector,normalize,project,weights,weightedValues,write,
    dot,sum,exponential,reciprocal,multiply,add,squareRoot,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem total_cost (η : ℝ) (x y : Fin n → ℝ) :
    (∑ _i : Fin n, ∑ j, (Lift.liftExpr j).gates) + (sweep η x y).cost = 11*n^2 + 323*n := by
  rw [Lift.lift_cost, sweep_cost]
  ring

theorem quadratic_cost (η : ℝ) (x y : Fin n → ℝ) :
    let c := (∑ _i : Fin n, ∑ j, (Lift.liftExpr j).gates) + (sweep η x y).cost
    n^2 ≤ c ∧ c ≤ 334*n^2 := by
  rw [total_cost]
  dsimp only
  have h : n ≤ n^2 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    · exact Nat.le_self_pow (by decide) _
  constructor <;> omega

end DenseEvaluation


theorem dense_realization {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    (∀ i, (DenseEvaluation.sweep η x y).value i = row (x i) y) ∧
    (let c := (∑ _i : Fin n, ∑ j, (Lift.liftExpr j).gates) +
        (DenseEvaluation.sweep η x y).cost
     n^2 ≤ c ∧ c ≤ 334*n^2) := by
  refine ⟨?_,DenseEvaluation.quadratic_cost η x y⟩
  rw [DenseEvaluation.sweep_value]
  exact fun i => Lift.block_exact hη hx hy i

end Separation.Shift
