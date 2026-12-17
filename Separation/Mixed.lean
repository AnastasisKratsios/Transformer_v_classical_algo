import Separation.Bounds
import Separation.Posterior

/-!
Free Boolean computation with charged real gates. An arbitrary Boolean wire may
be any function of the input. In particular a predicate of earlier real or bit
wires is allowed by composition. The arity parameter κ bounds only the number
of bits read by any one real instruction. The algebraic part uses Graph.Gate,
a relaxation of the printed dictionary. Useless slots may be padded by false.
-/
noncomputable section
namespace Separation.Mixed
open Graph Polynomial Real
variable {α : Type} {κ B s : ℕ} {t g : α → ℝ} {S : Set (α → ℝ)}

def wire (b : α → Bool) (x : α) : ℝ := if b x then 1 else 0

/-- An upper budget on the number of charged gates. The set S stores real
wires. Each append may read a new vector of arbitrary bit functions. -/
inductive Trace (t : α → ℝ) (B κ : ℕ) : ℕ → Set (α → ℝ) → Prop
  | input : Trace t B κ 0 {t}
  | skip {m W} : Trace t B κ m W → Trace t B κ (m+1) W
  | step {m W z} (b : Fin κ → α → Bool) :
      Trace t B κ m W → Gate (W ∪ Set.range (fun i => wire (b i))) B z →
      Trace t B κ (m+1) (insert z W)

/-- One final bit may be read for free. Even an affine combination of this
bit and all real registers is permitted in this lower-bound model. -/
def Computes (t : α → ℝ) (B κ s : ℕ) (g : α → ℝ) : Prop :=
  ∃ S, Trace t B κ s S ∧ ∃ b : α → Bool, Degree (insert (wire b) S) 1 g

theorem of_circuit (κ : ℕ) (hc : Circuit t B s S) (hg : Degree S 1 g) :
    Computes t B κ s g := by
  refine ⟨S,?_,fun _ => false,hg.monoSet (Set.subset_insert _ _)⟩
  clear hg
  induction hc with
  | input => exact .input
  | append _ h ih =>
    refine .step (fun _ _ => false) ih ?_
    exact h.compose id (fun _ hu => .wire (Or.inl hu))

/-- IF costs one real gate, independently of the complexity of its control. -/
theorem select (hB : 2 ≤ B) {u v : α → ℝ} (b : α → Bool)
    (hu : Degree S 1 u) (hv : Degree S 1 v) :
    Gate S B (fun x => if b x then u x else v x) := by
  apply Gate.select [u,v] hB
  · simp [hu,hv]
  · intro x
    by_cases h : b x = true
    · exact ⟨u,by simp,by simp [h]⟩
    · exact ⟨v,by simp,by simp [h]⟩

abbrev Tags (κ s : ℕ) := Fin s → Fin κ → Bool
abbrev Label (κ s : ℕ) := Tags κ s × Bool

/-- For every map into a fibre of the bit vector we construct a genuine
algebraic trace. No equations have to hold outside that fibre. -/
theorem Trace.freeze (h : Trace t B κ s S) :
    ∃ tag : α → Tags κ s, ∀ {δ : Type} (φ : δ → α) (a : Tags κ s),
      (∀ x, tag (φ x) = a) → ∃ r ≤ s, ∃ W, Circuit (t ∘ φ) B r W ∧
        ∀ u ∈ S, Degree W 1 (u ∘ φ) := by
  induction h with
  | input =>
    refine ⟨fun _ => Fin.elim0, fun φ _ _ => ⟨0,le_rfl,_,.input,?_⟩⟩
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst u
    exact .wire (Set.mem_singleton _)
  | @skip m W _ ih =>
    obtain ⟨tag,ht⟩ := ih
    refine ⟨fun x => Fin.cons (fun _ => false) (tag x), ?_⟩
    intro δ φ a ha
    obtain ⟨r,hr,T,hc,hw⟩ := ht φ (fun i => a i.succ) (fun x => by
      funext i
      simpa using congrFun (ha x) i.succ)
    exact ⟨r,by omega,T,hc,hw⟩
  | @step m W z b _ hz ih =>
    obtain ⟨tag,ht⟩ := ih
    refine ⟨fun x => Fin.cons (fun i => b i x) (tag x), ?_⟩
    intro δ φ a ha
    obtain ⟨r,hr,T,hc,hw⟩ := ht φ (fun i => a i.succ) (fun x => by
      funext i
      simpa using congrFun (ha x) i.succ)
    have hb (i : Fin κ) : wire (b i) ∘ φ = fun _ => if a 0 i then (1:ℝ) else 0 := by
      funext x
      have he : b i (φ x) = a 0 i := by simpa using congrFun (congrFun (ha x) 0) i
      simp [wire,he]
    have hg : Gate T B (z ∘ φ) := by
      apply hz.compose
      intro u hu
      rcases hu with hu | ⟨i,rfl⟩
      · exact hw _ hu
      · rw [hb]
        exact .const _ _
    refine ⟨r+1,by omega,_,hc.append hg,?_⟩
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact .wire (Set.mem_insert _ _)
    · exact (hw u hu).monoSet (Set.subset_insert _ _)

theorem Computes.freeze (h : Computes t B κ s g) :
    ∃ tag : α → Label κ s, ∀ {δ : Type} (φ : δ → α) (a : Label κ s),
      (∀ x, tag (φ x) = a) → ∃ r ≤ s, ∃ W, Circuit (t ∘ φ) B r W ∧
        Degree W 1 (g ∘ φ) := by
  obtain ⟨S,hc,b,hg⟩ := h
  obtain ⟨tag,ht⟩ := hc.freeze
  refine ⟨fun x => (tag x,b x),?_⟩
  intro δ φ a ha
  obtain ⟨r,hr,T,hT,hw⟩ := ht φ a.1 (fun x => congrArg Prod.fst (ha x))
  refine ⟨r,hr,T,hT,hg.compose φ ?_⟩
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · have he : wire b ∘ φ = fun _ => if a.2 then (1:ℝ) else 0 := by
      funext x
      have hb : b (φ x) = a.2 := congrArg Prod.snd (ha x)
      simp [wire,hb]
    rw [he]
    exact .const _ _
  · exact hw _ hu

theorem label_card (κ s : ℕ) : Fintype.card (Label κ s) = 2^(κ*s+1) := by
  simp [Label,Tags,pow_succ,pow_mul]

/-- Sharp graph estimate for the fixed circuit, with no branch tests charged. -/
theorem Computes.graph (hB : 2 ≤ B) (h : Computes t B κ s g)
    {D : ℕ} (hd : D = 4 * (2^κ * B^2)^s) :
    ∃ p : Fin (D+1) → ℝ[X], p ≠ 0 ∧ (∀ j, (p j).natDegree ≤ D) ∧
      ∀ x, ∑ j, (p j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  obtain ⟨tag,ht⟩ := h.freeze
  let U : Label κ s → Set α := fun a => {x | tag x = a}
  apply graph_cover (s:=s) (R:=2^(κ*s+1)) hB _ U (fun x => ⟨tag x,rfl⟩)
    (label_card κ s).le
  · intro a
    exact ht (fun x : U a => x.val) a (fun x => x.property)
  · rw [hd,mul_pow,pow_succ 2 (κ*s),pow_mul]
    ring

/-- The path cover relaxes a charged tree. Even s ternary tests AND s
real instructions per path are allowed here. -/
def Paths (t : α → ℝ) (B κ s : ℕ) (g : α → ℝ) : Prop :=
  ∃ U : Fin (3^s) → Set α, (∀ x, ∃ i, x ∈ U i) ∧
    ∀ i, Computes (fun x : U i => t x) B κ s (fun x : U i => g x)

theorem Computes.paths (h : Computes t B κ s g) : Paths t B κ s g := by
  obtain ⟨S,hc,b,hg⟩ := h
  refine ⟨fun _ => Set.univ,fun _ => ⟨⟨0,by positivity⟩,Set.mem_univ _⟩,?_⟩
  intro idx
  change Computes (fun x : ↥(Set.univ : Set α) => t x) B κ s (fun x => g x)
  clear idx
  let φ : ↥(Set.univ : Set α) → α := Subtype.val
  have hh : Trace (t ∘ φ) B κ s ((fun u => u ∘ φ) '' S) := by
    clear hg
    induction hc with
    | input => rw [Set.image_singleton]; exact .input
    | skip _ ih => exact ih.skip
    | @step _ _ _ d _ hd ih =>
      rw [Set.image_insert_eq]
      refine .step (fun i => d i ∘ φ) ih (hd.compose φ ?_)
      intro u hu
      rcases hu with hu | ⟨i,rfl⟩
      · exact .wire (Or.inl ⟨u,hu,rfl⟩)
      · exact .wire (Or.inr ⟨i,rfl⟩)
  refine ⟨_,hh,b ∘ φ,hg.compose φ ?_⟩
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact .wire (Set.mem_insert _ _)
  · exact .wire (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩)

/-- A uniform path budget for reuse of the original one-variable estimates. -/
def budget (κ s : ℕ) := (κ+1)*s+1

theorem Paths.reduce (h : Paths t B κ s g) :
    Power.Computes t B (budget κ s) g := by
  obtain ⟨U,hcov,hc⟩ := h
  choose tag ht using fun i => (hc i).freeze
  let I := Fin (3^s) × Label κ s
  let V (a : I) : Set α := {x | ∃ hx : x ∈ U a.1, tag a.1 ⟨x,hx⟩ = a.2}
  have hcard : Fintype.card I ≤ 3^(budget κ s) := by
    rw [Fintype.card_prod, Fintype.card_fin, label_card, budget, Nat.add_mul, Nat.one_mul,
      show κ*s+s+1 = s+(κ*s+1) by omega, pow_add 3 s]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  let e := Fintype.equivFin I
  refine Or.inr ⟨_,hcard,fun i => V (e.symm i),?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hcov x
    let a : I := (i,tag i ⟨x,hi⟩)
    exact ⟨e a,by change x ∈ V (e.symm (e a)); rw [e.symm_apply_apply]; exact ⟨hi,rfl⟩⟩
  · intro i
    let a := e.symm i
    let φ : V a → U a.1 := fun x => ⟨x.val,x.property.choose⟩
    obtain ⟨r,hr,T,hT,hg⟩ := ht a.1 φ a.2 (fun x => x.property.choose_spec)
    exact ⟨r,by unfold budget; rw [Nat.add_mul,Nat.one_mul]; omega,T,hT,hg⟩

end Separation.Mixed
