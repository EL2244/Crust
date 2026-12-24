import VrfRefine.Rotatable.Statement
import VrfRefine.Primitives.Steps
import Vrf.Vole.Proof.Val
import Rust.Std.Spec
/-! # How the layers of the proof meet -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)

/-- A word as an element of K, and five words as an element of the labels' field. -/
abbrev fe (x : U128) : K := Primitives.el x
abbrev e320 (a : Array U64 5#usize) : F320 := el (num a.val)
/-- b is the bit v. -/
def IsBit (b : U64) (v : F2) : Prop := b.val = v.val
/-- s has the words of a string of len bits, and a whole string has no bit beyond len. -/
def Sized (len : ℕ) (s : List U64) : Prop := s.length = (len + 63) / 64
def Whole (len : ℕ) (s : List U64) : Prop := Sized len s ∧ num s < 2 ^ len

/-- The laws of the trait Ring. val reads a value in K, and deg bounds its degree. A degree above 9 marks a value as unusable. -/
structure Graded {R : Type} (I : vole.ring.Ring R) (val : R → K) (deg : R → ℕ) : Prop where
  copy : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x
  constant : ∀ c, I.constant c ⦃ r => val r = fe c ∧ deg r = 0 ⦄
  plus : ∀ a b, deg a ≤ 9 → deg b ≤ 9 → I.plus a b ⦃ r => val r = val a + val b ∧ deg r ≤ max (deg a) (deg b) ⦄
  times : ∀ a b, deg a + deg b ≤ 9 → I.times a b ⦃ r => val r = val a * val b ∧ deg r ≤ deg a + deg b ⦄
  scale : ∀ a c, deg a ≤ 9 → I.scale a c ⦃ r => val r = val a * fe c ∧ deg r ≤ deg a ⦄
section
variable {R : Type} (val : R → K) (deg : R → ℕ)
/-- The list l holds f 0, …, f (n - 1), with degrees up to d. -/
def Vals (d n : ℕ) (l : List R) (f : ℕ → K) : Prop := l.map val = (List.range n).map f ∧ ∀ a ∈ l, deg a ≤ d
/-- The list l' is l with f 0, …, f (n - 1) appended. -/
def Appends (n : ℕ) (l l' : List R) (f : ℕ → K) : Prop := ∃ m, l' = l ++ m ∧ Vals val deg 9 n m f
/-- Entry i of a list of values. -/
def nth (l : List R) (i : ℕ) : K := (l.map val).getD i 0
end
abbrev FieldRing := arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing
abbrev PolyRing := vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing
/-- A polynomial's value at t, and its degree if the coefficients above it are zero. -/
def polyVal (t : K) (p : vole.ring.Polynomial) : K := ∑ i ∈ Finset.range 10, fe p.coefficients.val[i]! * t ^ i
open Classical in
def polyDeg (p : vole.ring.Polynomial) : ℕ :=
  if p.degree.val ≤ 9 ∧ ∀ i, p.degree.val < i → i < 10 → fe p.coefficients.val[i]! = 0 then p.degree.val else 10

/-! ## Relations -/
variable {cap : ℕ} (g : Table cap) {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
/-- The message of step t in the list of all elements sent. -/
def msgAt (z : Size) (sent : List K) (t : ℕ) : Fin 2 → K := fun i =>
  (z.steps[t]?).elim 0 fun s => if h : i.val < s.size then sent.getD (padNo ⟨s, i, h⟩) 0 else 0
/-- The digest with its challenge, and the transcript (the newest first), after j challenges from the second digest h. -/
def talk (z : Size) (h : ℕ) (m : ℕ → Fin 2 → K) : ℕ → (ℕ × K) × List (K × (Fin 2 → K))
  | 0 => (val g (Form.step (z := z) z.steps.length h (m 0)), [(0, m 0)])
  | j + 1 => let x := talk z h m j
    (val g (Form.step (z := z) (z.steps.length - (j + 1)) x.1.1 (m (j + 1))), (x.1.2, m (j + 1)) :: x.2)
/-- The point of the model for a witness and pads, by their places. -/
def point (F : Form cap L) (w u : ℕ → K) : (Empty ⊕ T) ⊕ z.Pad → K :=
  Sum.elim (Sum.elim nofun fun k => w (F.at' k)) fun a => u (padNo a)
/-- The sizes that the code handles, and the numbering: N constraints of the relation, then w² + w for each bit, where
any further requirement is met on each transcript that the messages give. -/
structure Numbered (F : Form cap L) (N : ℕ) : Prop where
  (bytes : F.ℓ % 8 = 0) (short : F.ℓ ≤ 2 ^ 24 + 2 ^ 22 + 2 ^ 10) (few : pads z ≤ 2 ^ 11) (count : N ≤ 2 ^ 26)
  nq : IsEmpty L.NQ
  sum : ∀ s (sent : List K) h x (χ : ℕ → K) (f : ℕ → K),
    let l := (talk g z h (msgAt z sent) z.steps.length).2
    (∀ k, F.con k < N → f (F.con k) = L.rel.high s () l k x) →
    ∑ k, χ (F.con k) * L.rel.high s () l k x = ∑ i ∈ Finset.range N, χ i * f i +
      ∑ k : T, χ (N + F.at' k) * (x (.inl (.inr k)) * x (.inl (.inr k)) + x (.inl (.inr k)))
/-- The value x of the code, with the instance I, is the statement s. -/
structure Implements {Q R : Type} (I : vole.Relation Q R) (val' : R → K) (deg : R → ℕ) (x : Q) (F : Form cap L) (N : ℕ)
    (s : L.St) : Prop where
  shape : I.shape x ⦃ h => h.witness_bits.val = F.ℓ ∧ h.pads.val = pads z ⦄
  first : ∀ f, Fits f → I.first_hash x f ⦃ d => dig d = out g (first (val g (F.stmt s)) f) 0 256 ⦄
  constraints : ∀ (w : Slice R) (rc : vole.channel.Receiver R), w.val.length = F.ℓ → (∀ a ∈ w.val, deg a ≤ 1) →
    rc.read.val = 0 → rc.sent.val.length = pads z → rc.pads.val.length = pads z → (∀ a ∈ rc.pads.val, deg a ≤ 1) →
    I.constraints x w rc ⦃ c rc' =>
      let t := talk g z (dig rc.transcript) (msgAt z (rc.sent.val.map fe)) z.steps.length
      dig rc'.transcript = t.1.1 ∧ c.val.length = N ∧ (∀ a ∈ c.val, deg a ≤ 9) ∧ ∀ k, F.con k < N →
        nth val' c.val (F.con k) = L.rel.high s () t.2 k (point F (nth val' w.val) (nth val' rc.pads.val)) ⦄

/-! ## Proofs as numbers -/
/-- The fields of p are those of the number x in the layout of F. -/
structure Spells (F : Form cap L) (p : vole.proof.Proof) (x : ℕ) : Prop where
  shape : p.shape.witness_bits.val = F.ℓ ∧ p.shape.pads.val = pads z
  fix : p.corrections.val.map (num ·.val) = (List.range 11).map (F.item x 0) ∧ ∀ s ∈ p.corrections.val, Sized F.ℓ s.val
  garbled : p.garbled.val.map (num ·.val) = (List.range 312).map (F.item x 1) ∧ ∀ s ∈ p.garbled.val, Sized (masks z) s.val
  slopes : nats p.line_slopes.val = (List.range 4).map (F.item x 2)
  messages : nats p.messages.val = (List.range (pads z)).map (F.item x 3)
  coefficients : nats p.coefficients.val = (List.range 8).map (F.item x 4)
  seeds : nats p.seeds.val = (List.range 106).map (F.item x 5)
  hidden : p.hidden_commitments.val.map dig = (List.range 11).map (F.item x 6)
  last : p.challenge.val = F.item x 7 0 ∧ p.salt.val = F.item x 7 1 ∧ p.counter.val = F.item x 8 0

/-! ## Circuits and rows -/
def nodeOf (n : list.circuit.Node) : Node := ⟨n.kind.val, n.left.val, n.right.val, n.depth.val⟩
/-- The nodes start with the inputs, and each gate has earlier operands and its true depth. -/
structure Formed (rows keys : ℕ) (ns : List Node) : Prop where
  (start : inputs rows keys <+: ns) (small : ns.length ≤ 2 ^ 18)
  gates : ∀ i, rows + keys < i → i < ns.length → (ns[i]!.kind = 2 ∨ ns[i]!.kind = 3) ∧ ns[i]!.left ≤ ns[i]!.right ∧
    ns[i]!.right < i ∧ ns[i]!.depth = max ns[ns[i]!.left]!.depth ns[ns[i]!.right]!.depth + (ns[i]!.kind - 2)
/-- The numbers of the gates of one kind and depth. -/
def gatesAt (ns : List Node) (kind d : ℕ) : List ℕ := (List.range ns.length).filter fun i => ns[i]!.kind = kind ∧ ns[i]!.depth = d
/-- The code's circuit holds the built list x, whose greatest depth is top. -/
structure Holds (c : list.circuit.Circuit) (rows keys top : ℕ) (x : Built) : Prop where
  (formed : Formed rows keys x.1) (nodes : c.nodes.val.map nodeOf = x.1) (outputs : nats c.outputs.val = x.2)
  (outs : ∀ o ∈ x.2, o < x.1.length) (rowBits : c.row_bits.val = rows) (keyBits : c.key_bits.val = keys)
  (depth : ∀ n ∈ x.1, n.depth ≤ top) (layers : c.layers.val.length = top + 1)
  gates : ∀ d (h : d < c.layers.val.length),
    nats c.layers.val[d].ands.val = gatesAt x.1 3 d ∧ nats c.layers.val[d].xors.val = gatesAt x.1 2 d
/-- Bit r of a block, for a row r below 512. -/
def blockBit (b : arch.block.Block) (r : ℕ) : F2 := Vrf.Math.bit (num b.val) r
/-- The code's rows hold the table t (row, column) with 2^(15 + e) rows of the given width. -/
structure Sliced (r : list.rows.Rows) (e width : ℕ) (t : ℕ → ℕ → F2) : Prop where
  (log : r.log_len.val = 15 + e) (small : e ≤ 5) (width_eq : r.width.val = width) (narrow : width ≤ 1024)
  (length : r.columns.val.length = 2 ^ (6 + e) * width)
  bits : ∀ b j i, b < 2 ^ (6 + e) → j < width → i < 512 → blockBit r.columns.val[b * width + j]! i = t (512 * b + i) j
end VrfRefine.Rotatable
