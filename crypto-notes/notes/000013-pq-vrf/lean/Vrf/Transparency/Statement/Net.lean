import Mathlib
import Vrf.Transparency.Statement.Circuit
/-! # Circuits written as in circuits.py

A wire is a sum of inputs, constants and AND gates, and sums that are written alike are one wire. Each AND gate has a name. A *net*
gives the operands of each AND gate and the outputs. A net can be used inside another. -/
noncomputable section
namespace Vrf.Transparency
open Classical

/-- Inputs `I`, and AND gates named by `T`. -/
inductive Wire (I T : Type) | input (i : I) | zero | one | and (τ : T) | add (a b : Wire I T)

namespace Wire
variable {I I' T T' : Type}
instance : Add (Wire I T) := ⟨add⟩
instance : Zero (Wire I T) := ⟨zero⟩
instance : One (Wire I T) := ⟨one⟩
/-- A public constant. -/
def bit (b : ZMod 2) : Wire I T := if b = 1 then 1 else 0
/-- The depth, when inputs have the depths `din` and AND gates the depths `level`. -/
def depth (din : I → ℕ) (level : T → ℕ) : Wire I T → ℕ
  | input i => din i | zero | one => 0 | and τ => level τ | add a b => max (a.depth din level) (b.depth din level)
/-- The wire with its inputs fed by `x`, and its AND gates renamed by `ι`. -/
def feed (x : I' → Wire I T) (ι : T' → T) : Wire I' T' → Wire I T
  | input i => x i | zero => 0 | one => 1 | and τ => and (ι τ) | add a b => a.feed x ι + b.feed x ι
/-- The wire and all that it sums. -/
def parts : Wire I T → List (Wire I T) | add a b => add a b :: (a.parts ++ b.parts) | w => [w]
/-- The longest path of XOR gates. -/
def height : Wire I T → ℕ | add a b => max a.height b.height + 1 | _ => 0
/-- A public linear map applied to wires: output `o` sums the inputs whose column has a one at `o`. -/
def linear {A B : Type} [Fintype A] (f : (A → ZMod 2) →ₗ[ZMod 2] B → ZMod 2) (x : A → Wire I T) (o : B) : Wire I T :=
  ((Finset.univ.filter fun a => f (Pi.single a 1) o = 1).toList.map x).foldr (· + ·) 0
theorem self_mem (w : Wire I T) : w ∈ w.parts := by cases w <;> simp [parts]
theorem closed {w a b : Wire I T} (h : add a b ∈ w.parts) : a ∈ w.parts ∧ b ∈ w.parts := by
  induction w <;> simp only [parts, List.mem_cons, List.mem_append, reduceCtorEq, List.not_mem_nil, or_self, add.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | h | h <;> simp_all [self_mem]
end Wire

/-- The operands of the AND gates, and the outputs. -/
structure Net (I T O : Type) where
  ops : T → Wire I T × Wire I T
  out : O → Wire I T

namespace Net
variable {I I' T T' O O' P R J : Type}
/-- The outputs of a copy of `N` inside a larger net, on the inputs `x`, with AND gates named through `ι`. -/
def use (N : Net I' T' O') (ι : T' → T) (x : I' → Wire I T) (o : O') : Wire I T := (N.out o).feed x ι
/-- The operands of the copy's AND gates. -/
def place (N : Net I' T' O') (ι : T' → T) (x : I' → Wire I T) (τ : T') : Wire I T × Wire I T :=
  ((N.ops τ).1.feed x ι, (N.ops τ).2.feed x ι)
/-- Each AND gate is deeper than its operands. -/
def Layered (N : Net I T O) (din : I → ℕ) (level : T → ℕ) : Prop :=
  ∀ τ, (N.ops τ).1.depth din level < level τ ∧ (N.ops τ).2.depth din level < level τ

/-! A family of nets, one for each value of the public constants, on one set of wires. -/
variable [Fintype P] [Fintype T] [Fintype O] (N : P → Net (R ⊕ J) T O) (level : T → ℕ)
/-- The AND gates, their operands and the outputs. -/
def roots : Finset (Wire (R ⊕ J) T) :=
  Finset.univ.image .and ∪ Finset.univ.biUnion fun p => Finset.univ.image (N p).out ∪
    Finset.univ.biUnion fun τ => {((N p).ops τ).1, ((N p).ops τ).2}
/-- The wires that occur. -/
abbrev Used : Type := {w // w ∈ (roots N).biUnion fun r => r.parts.toFinset}
/-- A root as a wire. -/
def root (w : Wire (R ⊕ J) T) (h : w ∈ roots N := by simp [roots]) : Used N :=
  ⟨w, Finset.mem_biUnion.2 ⟨w, h, List.mem_toFinset.2 w.self_mem⟩⟩
theorem closed {a b : Wire (R ⊕ J) T} (h : Wire.add a b ∈ (roots N).biUnion fun r => r.parts.toFinset) :
    (a ∈ (roots N).biUnion fun r => r.parts.toFinset) ∧ b ∈ (roots N).biUnion fun r => r.parts.toFinset := by
  simp only [Finset.mem_biUnion, List.mem_toFinset] at h ⊢
  exact h.elim fun r h => ⟨⟨r, h.1, (Wire.closed h.2).1⟩, r, h.1, (Wire.closed h.2).2⟩
/-- What drives each wire in the net of `p`. -/
def gate (p : P) : Used N → Gate R J (Used N)
  | ⟨.input (.inl i), _⟩ => .row i
  | ⟨.input (.inr j), _⟩ => .key j
  | ⟨.zero, _⟩ => .xor []
  | ⟨.one, _⟩ => .one
  | ⟨.and τ, _⟩ => .and (root N ((N p).ops τ).1 (by simp [roots]; grind)) (root N ((N p).ops τ).2 (by simp [roots]; grind))
  | ⟨.add a b, h⟩ => .xor [⟨a, (closed N h).1⟩, ⟨b, (closed N h).2⟩]
theorem gate_xor {p n l} (e : gate N p n = .xor l) : ∀ a ∈ l, ∃ b, n.1 = .add a.1 b ∨ n.1 = .add b a.1 := by
  rcases n with ⟨(_ | _) | _ | _ | _ | ⟨a, b⟩, _⟩ <;> cases e
  · simp
  · exact List.forall_mem_cons.2 ⟨⟨b, .inl rfl⟩, List.forall_mem_singleton.2 ⟨a, .inr rfl⟩⟩
theorem gate_and {p n a b} (e : gate N p n = .and a b) : ∃ τ, n.1 = .and τ ∧ (N p).ops τ = (a.1, b.1) := by
  rcases n with ⟨(_ | _) | _ | _ | τ | _, _⟩ <;> cases e; exact ⟨τ, rfl, rfl⟩
/-- Depth first, then the path of XOR gates. -/
def rank (n : Used N) : ℕ := n.1.depth 0 level * (Finset.univ.sup (fun n : Used N => n.1.height) + 1) + n.1.height
/-- The circuit of the net of `p`. -/
def circuit (h : ∀ p, (N p).Layered 0 level) (p : P) : Circuit R J (Used N) where
  gate := gate N p
  rank := rank N level
  rank_xor n l e a ha := by
    obtain ⟨b, h | h⟩ := gate_xor N e a ha <;> simp only [rank, h, Wire.depth, Wire.height] <;>
      exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by simp)) (by omega)
  rank_and n a b e := by
    obtain ⟨τ, hn, ho⟩ := gate_and N e
    have := h p τ
    have ha := Finset.le_sup (f := fun n : Used N => n.1.height) (Finset.mem_univ a)
    have hb := Finset.le_sup (f := fun n : Used N => n.1.height) (Finset.mem_univ b)
    simp only [rank, hn, ho, Wire.depth, Wire.height] at *
    constructor <;> nlinarith
  depth n := n.1.depth 0 level
  top := Finset.univ.sup level
  depth_le n := by
    induction n.1 <;> simp_all only [Wire.depth, Pi.zero_apply, zero_le, max_le_iff, and_self]
    exact Finset.le_sup (Finset.mem_univ _)
  depth_xor n l e a ha := by obtain ⟨b, h | h⟩ := gate_xor N e a ha <;> simp [h, Wire.depth]
  depth_and n a b e := by obtain ⟨τ, hn, ho⟩ := gate_and N e; simpa [hn, ho, Wire.depth] using h p τ
  ands d := (Finset.univ.filter fun τ => level τ = d).toList.map fun τ => root N (.and τ)
  ands_nodup d := (Finset.nodup_toList _).map fun _ _ e => by simpa [root] using congrArg Subtype.val e
  mem_ands d n := by
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨τ, h, e⟩ => e ▸ ⟨⟨_, _, rfl⟩, h⟩, fun ⟨⟨a, b, e⟩, h⟩ => ?_⟩
    obtain ⟨τ, hn, _⟩ := gate_and N e
    exact ⟨τ, by simpa [hn, Wire.depth] using h, Subtype.ext hn.symm⟩
  out := Finset.univ.toList.map fun o => root N ((N p).out o) (by simp [roots]; grind)
end Net

/-- The number of messages of the list proof on `2^ν` rows: a depth with `G` AND gates takes `2ν + 2⌈log₂ G⌉ + 3`. -/
def Circuit.messages {R J W : Type} (C : Circuit R J W) (ν : ℕ) : ℕ :=
  ∑ d : Fin C.top, (2 * ν + 2 * Nat.clog 2 (C.ands (d + 1)).length + 3)
/-- The number of AND gates. -/
def Circuit.total {R J W : Type} (C : Circuit R J W) : ℕ := ∑ d : Fin C.top, (C.ands (d + 1)).length
/-- The circuit has the depth and the AND gates by depth of the list `l`, which starts at depth 1. -/
def Circuit.Shape {R J W : Type} (C : Circuit R J W) (l : List ℕ) : Prop :=
  C.top = l.length ∧ ∀ d, (C.ands d).length = (0 :: l).getD d 0

end Vrf.Transparency
