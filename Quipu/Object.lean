import Quipu.Reading

/-! A typed presentation of a Neo Quipu and its message under source loss.
Names include their owner in the dictionary. An address is a nonempty
path of positive child indices, ordered by child index. -/
namespace Quipu
open Reading

structure Support where
  nodes : List (List Nat)
  unique : nodes.Nodup
  nonempty : ∀ a ∈ nodes, a ≠ []
  positive : ∀ a ∈ nodes, ∀ i ∈ a, 0 < i
  parent_exists : ∀ p i, p ++ [i] ∈ nodes → p = [] ∨ p ∈ nodes

variable {X G : Type} {D : X → Type}

/-- A structural rule (none) or a constraint from a named source (some g).
Its evaluator is certified to depend only on the listed coordinates. -/
structure Knot (D : X → Type) (G : Type) where
  source : Option G
  scope : List X
  test : Record D
  local_test : uses (fun x => x ∈ scope) test

/-- X supplies distinct names, D their types, and G the source dictionary. -/
structure NeoQuipu (D : X → Type) (G : Type) where
  forest : Support
  names : List X
  once : names.Nodup
  complete : ∀ x, x ∈ names
  values : (x : X) → List (D x)
  inhabited : ∀ x, values x ≠ []
  exhaustive : ∀ x (v : D x), v ∈ values x
  address : X → Option (List Nat)
  located : ∀ x a, address x = some a → a ∈ forest.nodes
  constraints : List (Knot D G)
  boundary : X → Prop

namespace NeoQuipu

def active (lost : G → Prop) : Option G → Prop
  | none => True
  | some g => ¬ lost g

def histories (q : NeoQuipu D G) (lost : G → Prop) : Record D :=
  fun v => ∀ k ∈ q.constraints, active lost k.source → k.test v

def message (q : NeoQuipu D G) (lost : G → Prop) : Record D :=
  keep q.boundary (q.histories lost)

theorem loss_mono (q : NeoQuipu D G) {s t : G → Prop} (sub : ∀ g, s g → t g)
    {v : Values D} (ok : q.histories s v) : q.histories t v := by
  intro k hk on
  apply ok k hk
  cases e : k.source with
  | none => trivial
  | some g =>
    rw [e] at on
    exact fun hs => on (sub g hs)

/-- Same declared interface, same public source names, arbitrary permitted losses. -/
theorem substitute_iff (q r : NeoQuipu D G) (same : q.boundary = r.boundary)
    (allowed : (G → Prop) → Prop) :
    (∀ loss, allowed loss → q.message loss = r.message loss) ↔
    (∀ loss, allowed loss → ∀ test : Record D, uses q.boundary test →
      ((∃ v, join (q.histories loss) test v) ↔
       (∃ v, join (r.histories loss) test v))) := by
  unfold message
  rw [← same]
  exact ⟨fun h d hd => (observer_iff _ _ _).mp (h d hd),
         fun h d hd => (observer_iff _ _ _).mpr (h d hd)⟩

end NeoQuipu
end Quipu
