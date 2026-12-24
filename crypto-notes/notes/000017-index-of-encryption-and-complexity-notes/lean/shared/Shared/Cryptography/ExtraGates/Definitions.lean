import Shared.Cryptography.Definitions.Attackers

/-!
# Attackers with extra gates

A reduction that only runs its attacker works just as well if all attackers may use gates for some fixed functions,
however hard these are to compute. A theorem that is proved for every such set of gates covers ordinary circuits, with
the empty set, and it is the first step toward quantum attackers.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- `G w k g` says that the function `g` of `k` bits is available as a gate, at the cost `w + k`. -/
abbrev GateSet : Type := (w k : ℕ) → (Str k → F2) → Prop

/-- No extra gates. -/
def noGates : GateSet := fun _ _ _ => False

/-- The set of wires `S` arises from the wires `A` by adding gates of total cost `n`. A gate of fan-in two costs 1. An
extra gate reads `k` wires, each negated or not at no cost. -/
inductive AddGatesWith (G : GateSet) {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : AddGatesWith G A 0 A
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      AddGatesWith G A n S → a ∈ S → b ∈ S → AddGatesWith G A (n + 1) (insert (fun x => op (a x) (b x)) S)
  | extra {n : ℕ} {S : Set (X → F2)} (w k : ℕ) (g : Str k → F2) (a : Fin k → X → F2) (neg : Str k) :
      AddGatesWith G A n S → G w k g → (∀ i, a i ∈ S) →
      AddGatesWith G A (n + (w + k)) (insert (fun x => g fun i => a i x + neg i) S)

variable (G : GateSet) {X Y : Type} [Bits X] [Bits Y]

/-- A circuit with extra gates from `G` computes `f` at a cost of at most `s`. -/
def HasCircWith (f : X → Y) (s : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, AddGatesWith G (inputs X) n S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

/-- No circuit with extra gates from `G` and cost `S` tells `μ` from `ν` with advantage above `ε`. -/
def IndistWith (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ D : X → F2, HasCircWith G D S → |(μ.pr fun x => D x = 1) - ν.pr fun x => D x = 1| ≤ ε

@[inherit_doc] scoped notation:50 μ:51 " ≈[" G "; " S ", " ε "] " ν:51 => IndistWith G S ε μ ν

end Cryptography
