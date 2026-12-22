import Separation.Layout

/-!
All old vertices feed one free predicate. Its bit feeds the unary constant
399/400. Each final product reads that shared constant and its own power.
-/
noncomputable section
namespace Separation.Layout
open Relation
variable {m H : ℕ}

inductive Vertex (m H : ℕ) where
  | old (i : Fin m)
  | test
  | shared
  | out (i : Fin H)

open Vertex

def number : Vertex m H → Fin (m + H + 2)
  | old i => ⟨m-1-i.val,by omega⟩
  | test => ⟨m,by omega⟩
  | shared => ⟨m+1,by omega⟩
  | out i => ⟨m+2+i.val,by omega⟩

theorem number_injective : Function.Injective (number : Vertex m H → _) := by
  intro a b
  cases a <;> cases b <;> simp [number,Fin.ext_iff] <;> omega

inductive Edge (E : Edges m) (j : Fin H → Fin m) : Vertex m H → Vertex m H → Prop where
  | internal {a b} : E a b → Edge E j (old a) (old b)
  | read (a : Fin m) : Edge E j (old a) test
  | constant : Edge E j test shared
  | scale (i : Fin H) : Edge E j shared (out i)
  | power (i : Fin H) : Edge E j (old (j i)) (out i)

variable {E : Edges m} {j : Fin H → Fin m}

theorem topological (he : Ordered H E) {a b : Vertex m H} (h : Edge E j a b) :
    (number a).val < (number b).val := by
  cases h with
  | internal hab =>
    have := he.2.1 _ _ hab
    simp [number]
    omega
  | _ => simp [number] <;> omega

theorem no_cycles (he : Ordered H E) (v : Vertex m H) : ¬ TransGen (Edge E j) v v := by
  have hgen (a b : Vertex m H) (h : TransGen (Edge E j) a b) :
      (number a).val < (number b).val := by
    induction h with
    | single h => exact topological he h
    | tail _ h ih => exact lt_trans ih (topological he h)
  exact fun h => (lt_irrefl _) (hgen v v h)

theorem connected (E : Edges m) (j : Fin H → Fin m) (a b : Vertex m H) :
    EqvGen (Edge E j) a b := by
  have h (v : Vertex m H) : EqvGen (Edge E j) v shared := by
    cases v with
    | old i => exact .trans _ _ _ (.rel _ _ (.read i)) (.rel _ _ .constant)
    | test => exact .rel _ _ .constant
    | shared => exact .refl _
    | out i => exact .symm _ _ (.rel _ _ (.scale i))
  exact .trans _ _ _ (h a) (.symm _ _ (h b))

def sourceIndex (hm : H ≤ m) (i : Fin H) : Vertex m H :=
  old ⟨m-H+i.val, by omega⟩

theorem source_injective (hm : H ≤ m) : Function.Injective (sourceIndex hm) := by
  intro a b
  simp [sourceIndex,Fin.ext_iff]

theorem sources (hh : 0 < H) (he : Ordered H E) (v : Vertex m H) (j : Fin H → Fin m) :
    (∀ u, ¬ Edge E j u v) ↔ ∃ i, v = sourceIndex he.1 i := by
  cases v with
  | old a =>
    have hm := he.1
    constructor
    · intro h
      have hno : ¬ ∃ u, E u a := fun ⟨u,hu⟩ => h _ (.internal hu)
      rw [he.2.2 a] at hno
      refine ⟨⟨a.val-(m-H), by omega⟩,?_⟩
      simp [sourceIndex,Fin.ext_iff]
      omega
    · rintro ⟨i,hi⟩ _ hu
      cases hu with
      | internal hb =>
        have ha := (he.2.2 a).mp ⟨_,hb⟩
        simp [sourceIndex,Fin.ext_iff] at hi
        omega
  | test =>
    constructor
    · intro h
      exact False.elim (h _ (.read (j ⟨0,hh⟩)))
    · rintro ⟨i,hi⟩; cases hi
  | shared =>
    constructor
    · intro h; exact False.elim (h _ .constant)
    · rintro ⟨i,hi⟩; cases hi
  | out i =>
    constructor
    · intro h; exact False.elim (h _ (.scale i))
    · rintro ⟨i,hi⟩; cases hi

theorem sinks (hH : 0 < H) (v : Vertex m H) (E : Edges m) (j : Fin H → Fin m) :
    (∀ u, ¬ Edge E j v u) ↔ ∃ i, v = out i := by
  constructor
  · intro h
    cases v with
    | old a => exact False.elim (h _ (.read a))
    | test => exact False.elim (h _ .constant)
    | shared => exact False.elim (h _ (.scale ⟨0,hH⟩))
    | out i => exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩ _ hu
    cases hu
end Separation.Layout
