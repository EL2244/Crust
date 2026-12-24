import Superlinear.Gates.Reads
import Superlinear.Sums.ArraySums

/-! # Invariant networks (Sections 10.1 and 10.2)

A tensor network is a graph with a number on each wire and an arbitrary function, its *tensor*, at each node. Its
value, the *contraction*, is the product of the tensors, summed over all numbers on the wires. We ignore how hard a
tensor is to compute, and count only the bits on the wires.

In an invariant network every site has the same nodes and wires. The site `a` sees the data translated by `a`, and its
tensors and the numbers of bits on its wires may depend on a little of what it sees.

The paper's networks also carry auxiliary bits, linear constraints and an exponent. Ours do not. The data may be of any
type, so auxiliary bits are just more data, and the rules of `Easy` do the work of the constraints and the exponent. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- **Definition 10.3.** An invariant network with the sites `G` and the data `Δ`. A wire `e` has the two ends
`(e, false)` and `(e, true)`. -/
structure Network (G Δ : Type) : Type 1 where
  /-- The nodes of one site. -/
  Node : Type
  /-- The wires of one site. -/
  Wire : Type
  [finiteNode : Fintype Node] [finiteWire : Fintype Wire] [decNode : DecidableEq Node] [decWire : DecidableEq Wire]
  /-- The node at which a wire end is attached. -/
  node : Wire × Bool → Node
  /-- The paper's label. At the site `a`, the node `node i` holds the end `i` of the wire of the site `a + offset i`. -/
  offset : Wire × Bool → G
  /-- The number of bits on a wire. -/
  load : Wire → Δ → ℕ
  /-- The value of a node, given the data and the numbers at the wire ends. In a tame network it is an integer. -/
  tensor : Node → Δ → (Wire × Bool → ℕ) → ℝ
  /-- A node sees only its own wire ends. -/
  tensor_local : ∀ u δ z z', (∀ i, node i = u → z i = z' i) → tensor u δ z = tensor u δ z'

attribute [instance] Network.finiteNode Network.finiteWire Network.decNode Network.decWire

variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

namespace Network
variable (N : Network G Δ) (A : Translations G Δ)

/-! ## The value -/

/-- All ways to put a number on every wire at every site. -/
def assignments (δ : Δ) : Finset (N.Wire × G → ℕ) := Fintype.piFinset fun e => range (2 ^ N.load e.1 (A.act e.2 δ))

/-- The value of the network, when the sites act on the data by `A`. -/
def contraction (δ : Δ) : ℝ :=
  ∑ z ∈ N.assignments A δ, ∏ a, ∏ u, N.tensor u (A.act a δ) fun i => z (i.1, a + N.offset i)

/-- The product of all tensors, when the wire of the site `b` has the number `Z i b` at its end `i`. The terms of the
contraction are of this form, with the same number at both ends of each wire. -/
def term (δ : Δ) (Z : N.Wire × Bool → G → ℕ) : ℝ := ∏ a, ∏ u, N.tensor u (A.act a δ) fun i => Z i (a + N.offset i)

/-! ## Degrees, loads and energy -/

/-- The wire ends at a node. -/
def ends (u : N.Node) : Finset (N.Wire × Bool) := univ.filter fun i => N.node i = u

/-- No node has more than `D` wire ends. -/
def DegreeAtMost (D : ℕ) : Prop := ∀ u, (N.ends u).card ≤ D

/-- Every wire always has `l` bits (Definition 10.5). -/
def IsStatic (l : ℕ) : Prop := ∀ e δ, N.load e δ = l

/-- The number of bits that the node `N.node i` of site 0 finds at the wire end `i`. -/
abbrev loadAtEnd (i : N.Wire × Bool) (δ : Δ) : ℕ := N.load i.1 (A.act (N.offset i) δ)

/-- The number of bits on all wires at all sites. -/
def totalLoad (δ : Δ) : ℕ := ∑ a, ∑ e, N.load e (A.act a δ)

/-- The sum of the squares of the loads of all wires at all sites. -/
def energy (δ : Δ) : ℕ := ∑ a, ∑ e, N.load e (A.act a δ) ^ 2

/-- By the inequality of Cauchy and Schwarz, few wires with little energy have few bits. -/
theorem totalLoad_sq_le (δ : Δ) : N.totalLoad A δ ^ 2 ≤ Fintype.card N.Wire * Fintype.card G * N.energy A δ := by
  have schwarz := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : G × N.Wire => N.load x.2 (A.act x.1 δ))
  rwa [Fintype.sum_prod_type, Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.mul_comm (Fintype.card G)]
    at schwarz

/-- The counterpart of **Definition 10.4**: its bound on the bits that are read, together with bounds on the degree, the
loads and the height. `HasHeight h t` says that `t` is an integer of absolute value at most `2 ^ h`.

These are the bounds whose constant `c` does not matter, within a stage that began with wires of `l` bits and with
nodes that read `r` bits of the data. A load reads only a bounded number of bits, so a few gates compute it. -/
structure Tame (l r c : ℕ) : Prop where
  degree : N.DegreeAtMost c
  load_le : ∀ e δ, N.load e δ ≤ c * l
  load_reads : ∀ e, Reads c (N.load e)
  tensor_reads : ∀ u, Reads (c * r) (N.tensor u)
  height : ∀ u δ z, HasHeight (c * l ^ 2) (N.tensor u δ z)

variable {N} {l r c c' D D' : ℕ}

@[simp] theorem mem_ends {u : N.Node} {i : N.Wire × Bool} : i ∈ N.ends u ↔ N.node i = u := by simp [ends]

theorem DegreeAtMost.mono (h : N.DegreeAtMost D) (le : D ≤ D') : N.DegreeAtMost D' := fun u => (h u).trans le

/-- Count the wire ends in two ways. -/
theorem DegreeAtMost.card_wire (h : N.DegreeAtMost D) : 2 * Fintype.card N.Wire ≤ Fintype.card N.Node * D :=
  calc 2 * Fintype.card N.Wire = (univ : Finset (N.Wire × Bool)).card := by simp [Nat.mul_comm 2]
    _ = ∑ u, (N.ends u).card := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ Fintype.card N.Node * D := sum_le_card_nsmul _ _ _ fun u _ => h u

/-- If each item has a wire end of its own, then at most `D` items are at one node. -/
theorem DegreeAtMost.card_at_node (h : N.DegreeAtMost D) {X : Type} [Fintype X] {place : X → N.Wire × Bool}
    (injective : Function.Injective place) (u : N.Node) : (univ.filter fun x => N.node (place x) = u).card ≤ D :=
  (card_le_card_of_injOn place (fun _ here => mem_ends.2 (mem_filter.1 here).2) injective.injOn).trans (h u)

theorem Tame.mono (h : N.Tame l r c) (le : c ≤ c') : N.Tame l r c' where
  degree := h.degree.mono le
  load_le e δ := (h.load_le e δ).trans (by gcongr)
  load_reads e := (h.load_reads e).mono le
  tensor_reads u := (h.tensor_reads u).mono (by gcongr)
  height u δ z := (h.height u δ z).mono (by gcongr)

/-- In place of **operation O2**: a node can afford to read whatever is determined by its tensor and the loads of its
wires. -/
theorem Tame.reads_nearby (h : N.Tame l r c) (r_pos : 0 < r) (u : N.Node) {β : Type} {f : Δ → β}
    (determined : ∀ δ δ', N.tensor u δ = N.tensor u δ' →
      (∀ i, N.node i = u → N.loadAtEnd A i δ = N.loadAtEnd A i δ') → f δ = f δ') :
    Reads ((c + c * c) * r) f := by
  have loads : Reads ((N.ends u).card * c) fun δ (i : N.ends u) => N.loadAtEnd A i δ :=
    .of_family (N.ends u) (fun i => (h.load_reads i.1).comp (A.wiring (N.offset i)))
      fun δ δ' same => funext fun i => same i.1 i.2
  have few : c * r + (N.ends u).card * c ≤ (c + c * c) * r := by
    linarith [Nat.mul_le_mul_right c (h.degree u), Nat.le_mul_of_pos_right (c * c) r_pos]
  refine (((h.tensor_reads u).pair loads).mono few).determines fun δ δ' same => ?_
  obtain ⟨sameTensor, sameLoads⟩ := Prod.mk.inj same
  exact determined δ δ' sameTensor fun i here => congrFun sameLoads ⟨i, mem_ends.2 here⟩

/-! ## Naming the wire ends at a node -/

/-- Distinct names for the wire ends at each node. -/
structure Ports (N : Network G Δ) (Port : Type) where
  port : N.Wire × Bool → Port
  distinct : ∀ i i', N.node i = N.node i' → port i = port i' → i = i'

/-- As many names as the degree are enough. -/
theorem DegreeAtMost.nonempty_ports (Port : Type) [Fintype Port] [Nonempty Port]
    (h : N.DegreeAtMost (Fintype.card Port)) : Nonempty (N.Ports Port) := by
  have atOneNode (u : N.Node) : ∃ port : N.Wire × Bool → Port, Set.InjOn port (N.ends u) := by
    obtain ⟨name⟩ : Nonempty (N.ends u ↪ Port) :=
      Function.Embedding.nonempty_of_card_le ((Fintype.card_coe _).trans_le (h u))
    exact Set.exists_injOn_iff_injective.2 ⟨name, name.injective⟩
  choose port distinct using atOneNode
  refine ⟨fun i => port (N.node i) i, fun i i' sameNode same => ?_⟩
  rw [sameNode] at same
  exact distinct (N.node i') (mem_ends.2 sameNode) (mem_ends.2 rfl) same

end Network

/-! ## The number on a wire as a string of bits -/

section
variable {B : Type} [Fintype B]

variable (B) in
/-- The bits of the number on a wire, under the names `B`. -/
def wireBits (z : ℕ) : B → F2 := recode _ (bin (Fintype.card B) z)

/-- The number that has the given bits. -/
def wireNumber (y : B → F2) : ℕ := num (recode (Word (Fintype.card B)) y)

@[simp] theorem wireBits_wireNumber (y : B → F2) : wireBits B (wireNumber y) = y := by
  rw [wireBits, wireNumber, Complexity.bin_num, recode_recode (by simp)]

theorem wireNumber_lt (y : B → F2) : wireNumber y < 2 ^ Fintype.card B := num_lt _

theorem wireNumber_wireBits {z : ℕ} (fits : z < 2 ^ Fintype.card B) : wireNumber (wireBits B z) = z := by
  rw [wireBits, wireNumber, recode_recode (by simp), num_bin fits]

attribute [irreducible] wireBits wireNumber

end

/-- The contraction of a static network is a sum over strings of bits, one for each wire at each site. -/
theorem Network.contraction_static (N : Network G Δ) (A : Translations G Δ) (B : Type) [Fintype B] [DecidableEq B]
    (static : N.IsStatic (Fintype.card B)) (δ : Δ) :
    N.contraction A δ =
      ∑ Z : N.Wire × G → B → F2, ∏ a, ∏ u, N.tensor u (A.act a δ) fun i => wireNumber (Z (i.1, a + N.offset i)) := by
  have member (z : N.Wire × G → ℕ) : z ∈ N.assignments A δ ↔ ∀ e, z e < 2 ^ Fintype.card B := by
    simp only [assignments, Fintype.mem_piFinset, mem_range, static _ _]
  symm
  refine sum_nbij' (fun Z e => wireNumber (Z e)) (fun z e => wireBits B (z e))
    (fun Z _ => (member _).2 fun e => wireNumber_lt _) (fun _ _ => mem_univ _) (fun Z _ => by simp) (fun z fits => ?_)
    fun _ _ => rfl
  exact funext fun e => wireNumber_wireBits ((member z).1 fits e)

/-! ## Bundled sums -/

/-- What stands between two stages, in place of the paper's static networks of degree 128. It is such a network, split
into gates and tables.

The gates are an array count `Φ` of size `n`, with `l` sites `H` over each site of `G`. Lay these `l` sites on top of
one another, so that each of the variables `J` becomes a *bundle* of `l` bits. Every bundle contributes one more factor
0, 1 or -1, its table, which is an arbitrary function of the bundle and of `r` bits of the data. -/
def IsBundledSum (A : Translations G Δ) (l n r : ℕ) (F : Δ → ℝ) : Prop :=
  ∃ (H J : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype J) (_ : DecidableEq J)
    (Φ : (H × G → J → F2) → ℝ) (table : J → Δ → (H → F2) → ℝ),
    Fintype.card H = l ∧ Fintype.card J ≤ n ∧ IsArrayCount (arrays _ _) Φ n ∧
    (∀ j, Reads r (table j)) ∧ (∀ j δ y, HasHeight 0 (table j δ y)) ∧
    ∀ δ, F δ = ∑ Y, Φ Y * ∏ a, ∏ j, table j (A.act a δ) fun f => Y (f, a) j

theorem IsBundledSum.mono {A : Translations G Δ} {l n n' r r' : ℕ} {F : Δ → ℝ} (h : IsBundledSum A l n r F)
    (hn : n ≤ n') (hr : r ≤ r') : IsBundledSum A l n' r' F := by
  obtain ⟨H, J, _, _, _, _, _, Φ, table, thickness, few, count, reads, rest⟩ := h
  exact ⟨H, J, _, _, _, _, _, Φ, table, thickness, few.trans hn, count.mono hn, fun j => (reads j).mono hr, rest⟩

end Superlinear
