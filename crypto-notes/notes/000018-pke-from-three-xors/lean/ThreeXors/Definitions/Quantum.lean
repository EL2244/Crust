import ThreeXors.Definitions

/-! # Circuits with extra gates

These are working definitions of the proof against quantum attackers, whose answers become extra gates of a classical circuit. The
theorems about quantum circuits are stated in the folder `Paper`, and do not mention them. -/

namespace ExtraGates
open ThreeXors

/-- `G w k g` says that the function g of k bits is available as a gate at the cost w + k. -/
abbrev Gates : Type := (w k : Nat) → (Bits (Fin k) → Fin 2) → Prop
/-- Circuits with s gates and total cost c. Gates of fan-in two and oracle queries cost 1. An extra gate reads k wires,
each negated or not. -/
inductive Circuit (G : Gates) (ι Q R : Type) : (s c : Nat) → Type
  | nil : Circuit G ι Q R 0 0
  | gate {s c : Nat} (C : Circuit G ι Q R s c) (op : Fin 2 → Fin 2 → Fin 2) (a b : Wire ι s) :
      Circuit G ι Q R (s + 1) (c + 1)
  | query {s c : Nat} (C : Circuit G ι Q R s c) (q : Q → Wire ι s) (j : R) : Circuit G ι Q R (s + 1) (c + 1)
  | extra {s c : Nat} (C : Circuit G ι Q R s c) (w k : Nat) (g : Bits (Fin k) → Fin 2) (h : G w k g)
      (a : Fin k → Wire ι s) (neg : Bits (Fin k)) : Circuit G ι Q R (s + 1) (c + (w + k))
def Circuit.gates {G : Gates} {ι Q R : Type} (O : Bits Q → Bits R) (x : Bits ι) :
    {s c : Nat} → Circuit G ι Q R s c → Bits (Fin s)
  | _, _, .nil => nofun
  | _, _, .gate C op a b => snoc (C.gates O x) (op (a.val x (C.gates O x)) (b.val x (C.gates O x)))
  | _, _, .query C q j => snoc (C.gates O x) (O (fun i => (q i).val x (C.gates O x)) j)
  | _, _, .extra C _ _ g _ a neg => snoc (C.gates O x) (g fun i => (a i).val x (C.gates O x) + neg i)
def HasOracleCircuit (G : Gates) {ι κ Q R : Type} (A : (Bits Q → Bits R) → Bits ι → Bits κ) (S : Nat) : Prop :=
  ∃ s c, c ≤ S ∧ ∃ (C : Circuit G ι Q R s c) (out : κ → Wire ι s), ∀ O x k, A O x k = (out k).val x (C.gates O x)
/-- Circuits without an oracle: the type of answers is empty. -/
def HasCircuit (G : Gates) {ι κ : Type} (f : Bits ι → Bits κ) (S : Nat) : Prop :=
  HasOracleCircuit G (Q := Empty) (R := Empty) (fun _ => f) S
/-- The hint problem is solved with extra gates. -/
def HintSolved (G : Gates) (n s Z : Nat) : Prop :=
  ∃ (r : Nat) (S : Fin (r + 1) → Bits (Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n) → Bits Unit),
    (∀ ω, HasCircuit G (S ω) Z) ∧ ∀ c x, 1 / 2 + 1 / (Z : Rat) ≤
      prob (pairs (List.finRange (r + 1)) (tuples (tuples (bits n) 2) n)) fun (ω, z) =>
        S ω (Sum.elim c fun (a, b, j) =>
          if b = x a then wire (n + s + n * n) c x (n + s + (a * n + j)) else z a b j) () = nth x 0

end ExtraGates

namespace Quantum
open ThreeXors Classical

/-- The mean of F over the equally likely outcomes in l. -/
noncomputable def avg {Ω : Type} (l : List Ω) (F : Ω → Rat) : Rat := (l.map F).sum / (l.length : Rat)

end Quantum
