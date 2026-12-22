import Separation.Connected
import Separation.Result

/-!
A connected upper witness with exactly H terminals, including the bit,
one shared constant and H final products. No gate reads an unrelated real
parameter for free. Its only Boolean wire has the constant value false.
-/
noncomputable section
namespace Separation.Layout
open Vertex Overview Dag Relation
variable {H n s : ℕ} {η : ℝ}

private theorem core_witness (hn : 2 ≤ n) (U : Finset (Fin H)) :
    ∃ s W, Core coordinates s W ∧ s ≤ U.card * (4 + 3 * Nat.log 2 n) ∧
      (∀ i : Fin H, (fun x => coordinates x i) ∈ W) ∧
      (∀ i ∈ U, (fun x => (1-coordinates x i)^n) ∈ W) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨0,_,⟨_,.input⟩,Nat.zero_le _,?_,by simp⟩
    exact fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨s,W,h,hs,hw,hu⟩ := ih
    obtain ⟨r,T,hT,hr,hsub,hf⟩ := h.complement_power (hw i) n (by omega)
    refine ⟨r,T,hT,?_,fun j => hsub (hw j),?_⟩
    · rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hf
      · exact hsub (hu j hj)

def testGate {m : ℕ} (_ : Fin m → ℝ) : Bool := false
def constantGate (_ : ℝ) : ℝ := 399/400

def value (W : Values (Inputs H)) (j : Fin H → Fin W.length) (x : Inputs H) :
    Vertex W.length H → ℝ
  | old a => W.get a x
  | test => if testGate (fun a => W.get a x) then 1 else 0
  | shared => constantGate (if testGate (fun a => W.get a x) then 1 else 0)
  | out i => constantGate (if testGate (fun a => W.get a x) then 1 else 0) * W.get (j i) x

/-- A feasible arithmetic core, its declared output positions, and the
relative error of the full connected graph. Cost counts H source entries,
the core, the shared constant, and H products. -/
def witnessed (H : ℕ) (η : ℝ) (n : ℕ) : Set ℕ :=
  {m | ∃ (s : ℕ) (W : Values (Inputs H)) (E : Edges W.length)
       (j : Fin H → Fin W.length), Arithmetic coordinates s W E ∧
       m = H + s + 1 + H ∧
       (∀ x i, |value W j x (out i) / S η n (x i) - 1| ≤ 1/20) ∧
       (∀ v, ¬ TransGen (Edge E j) v v) ∧ (∀ a b, EqvGen (Edge E j) a b) ∧
       (∃ hm : H ≤ W.length, ∀ v, (∀ u, ¬ Edge E j u v) ↔ ∃ i, v = sourceIndex hm i) ∧
       (∀ v, (∀ u, ¬ Edge E j v u) ↔ ∃ i, v = out i)}

theorem connected_upper (hH : 0 < H) (hη : 0 < η) (hn : 2 ≤ n) :
    ∃ m ∈ witnessed H η n, m ≤ H * (7 + 3 * Nat.log 2 n) := by
  obtain ⟨s,W,⟨E,he⟩,hs,_,hu⟩ := core_witness hn (Finset.univ : Finset (Fin H))
  rw [Finset.card_univ,Fintype.card_fin] at hs
  have hout (i : Fin H) : ∃ j : Fin W.length, W.get j = fun x => (1-coordinates x i)^n :=
    List.mem_iff_get.mp (hu i (Finset.mem_univ i))
  choose j hj using hout
  refine ⟨H+s+1+H,⟨s,W,E,j,he,rfl,?_,no_cycles he.order,connected E j,
    ⟨he.order.1,fun v => sources hH he.order v j⟩,fun v => sinks hH v E j⟩,?_⟩
  · intro x i
    change |((399/400) * W.get (j i) x) / S η n (x i) - 1| ≤ 1/20
    rw [hj i]
    exact Mixed.scaled_power ((realization hη hn).2.1 (x i))
  · rw [mul_add] at hs ⊢
    omega

end Separation.Layout
