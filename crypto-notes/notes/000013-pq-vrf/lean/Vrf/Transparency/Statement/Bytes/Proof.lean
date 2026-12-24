import Vrf.Transparency.Statement.Bytes.Text
import Vrf.Transparency.Statement.ListProof
import Vrf.Vole.Statement.Trees
import Vrf.Vole.Gadget.Statement
/-! # The wrapper on bytes

The class Padded of ref.py and rust/src/vole, as an instance of Vrf.Vole.Ops: 11 groups of 2^11 leaves on one tree, degree 9,
four lines, 9 bits of work and room for 106 seeds. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Math Finset

abbrev K := Gf 128
abbrev G : Gadget := Crt.even 11 121
abbrev Word (n : ℕ) := Fin (2 ^ n)
def word (n x : ℕ) : Word n := .ofNat _ x
/-- The bits of x at the places that pos names, and the number with these bits. -/
def bits {ι : Type} (pos : ι → ℕ) (x : ℕ) : Bits ι := fun k => Math.bit x (pos k)
def numb {ι : Type} [Fintype ι] (pos : ι → ℕ) (b : Bits ι) : ℕ := ∑ k, (b k).val * 2 ^ pos k
/-- The place of a bit of the challenge, the number of a product, and that of a leaf in its group. -/
def spotNo (p : {p : G.Pos // G.lead p.1}) : ℕ := 11 * p.1.1 + p.1.2
def prodNo (e : G.E) : ℕ := finSigmaFinEquiv e
def index {n : ℕ} (j : Idx n) : ℕ := numb Fin.val j
/-- A table over the products, in their order. -/
def byProduct {β : Type} (f : G.E → β) : List β := List.ofFn fun n => f (finSigmaFinEquiv.symm n)

/-! ## The tree: node p has the children 2p and 2p + 1, and the leaves are dealt in turn to the groups -/
def leafNode (i : Fin 11) (j : ℕ) : ℕ := 22528 + 11 * j + i
def heap (p : ℕ) : Tr ℕ (Σ i, Idx (G.n i)) :=
  if 0 < p ∧ p < 22528 then .node p (heap (2 * p)) (heap (2 * p + 1))
  else .leaf ⟨.ofNat 11 (p - 22528), bits Fin.val ((p - 22528) / 11)⟩
termination_by 22528 - p
/-- The node lies above a hidden leaf, or is one. -/
def OnPath (c : G.Chal) (p : ℕ) : Prop := ∃ i k, leafNode i (index (part c i)) / 2 ^ k = p
/-- The nodes of an opening, in ascending order as they are sent, and those below p from left to right. -/
def copath (c : G.Chal) : List ℕ := (List.range' 2 45054).filter fun p => OnPath c (p / 2) ∧ ¬ OnPath c p
def tops (c : G.Chal) (p : ℕ) : List ℕ :=
  if ¬ OnPath c p then [p] else if 0 < p ∧ p < 22528 then tops c (2 * p) ++ tops c (2 * p + 1) else []
termination_by 22528 - p

/-- How a family of statements is written: the places of the ℓ witness bits, of the pads and of the constraints. -/
structure Form (cap : ℕ) {T R J W : Type} [Fintype T] {z : Size} (L : Lists K (Empty ⊕ T) R J W z) where
  (ℓ : ℕ) (wit : T ≃ Fin ℓ) (con : L.Req → ℕ) (stmt : L.St → Run cap Stmt)
variable {cap : ℕ} {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z}
abbrev shape (T : Type) [Fintype T] (z : Size) : Shape := G.whole T z.Pad (Word 128) (Word 256) 8 4
/-- The number of pads, and the place of a pad: those of earlier steps come first. -/
def pads (z : Size) : ℕ := (z.steps.map (·.size)).sum
def padNo (a : z.Pad) : ℕ := ((z.steps.take (z.steps.idxOf a.1)).map (·.size)).sum + a.2
/-- The masks of the degree check, then the pads, then the masks of the lines. -/
def maskNo : (shape T z).Mask → ℕ | .inl (.inl m) => m | .inr a => 8 + padNo a | .inl (.inr r) => 8 + pads z + r
def masks (z : Size) : ℕ := 8 + pads z + 4
/-- What is sent of the message of step t. -/
def sent (z : Size) (t : ℕ) (m : Fin 2 → K) : List ℕ := ((List.ofFn m).take ((z.steps[t]?).elim 0 (·.size))).map Gf.word
def words {n : ℕ} (a : Fin n → K) : List ℕ := List.ofFn fun i => (a i).word
namespace Form
variable (F : Form cap L)
def at' (k : T) : ℕ := F.wit k
def tape : ℕ := F.ℓ + 11 * masks z
def layout : List (ℕ × ℕ) :=
  [(F.ℓ, 11), (masks z, 312), (128, 4), (128, pads z), (128, 8), (128, 106), (256, 11), (128, 2), (32, 1)]
/-- The place of a committed value in the line check. -/
def column : Rel.Col (S := shape T z) L.rel → ℕ
  | .inl (.inl (.inr k)) => F.at' k | .inl (.inr a) => F.ℓ + 8 + padNo a | .inr (.inl m) => F.ℓ + m | _ => 0
/-- One call on the digest and a message gives the next challenge and the next digest. k challenges are still to come. -/
def step (k : ℕ) (h : ℕ) (m : Fin 2 → K) : Run cap (ℕ × K) := if k = 0 then pure (h, 0) else
  (fun x => (field x 128 256, .ofWord (field x 0 128))) <$> H 384 (.inner h (sent z (z.steps.length - k) m))
/-- A counter is the 32 bits that are hashed, times 128, plus the 7 bits that are sent above the challenge. -/
@[reducible] def chain : Chain (S := shape T z) L.rel (Ans cap) (Word 128) (shape T z).First where
  D := ℕ × K
  counters := 2 ^ 39
  first s σ f _ := do
    let coms := (List.finRange 11).flatMap fun i => (List.range 2048).map fun j => (f.1 i (bits Fin.val j)).val
    let fix := List.ofFn fun i : Fin 11 => numb F.at' (f.2.1.1 ⟨i, trivial⟩)
    (·, 0) <$> H 256 (.first (← F.stmt s) σ F.layout coms fix (byProduct fun e => numb maskNo (f.2.2 e)))
  one h := (fun M => (fun r k => M (r, k), (0 : K))) <$>
    all fun x : Fin 4 × Rel.Col (S := shape T z) L.rel => Gf.ofWord <$> H 128 (.line h.1 x.1 (F.column x.2))
  second h α β m := do step (z := z) z.steps.length (← H 256 (.second h.1 (words α) (words β))) m
  ask _ h := pure h.2
  next k h m := step (z := z) k h.1 m
  chi h := all fun k => Gf.ofWord <$> H 128 (.weight h.1 (F.con k))
  third h a a0 := (·, 0) <$> H 256 (.third h.1 (a0.word :: words a))
  last h i := (fun x => if field x 128 9 = 0 ∧ field x 121 7 = i % 128 then some (bits spotNo x) else none) <$>
    H 137 (.last h.1 (i / 128))
def children (σ : Word 128) (p : ℕ) (s : Word 128) : Run cap (Word 128 × Word 128) :=
  (fun x => (word 128 x, word 128 (x / 2 ^ 128))) <$> H 256 (.tree σ p s)
/-- The prover's coins are the salt, the root, and one word for each mask, whose top seven bits count. -/
@[reducible] def ops (coins : ℕ → Word 128) : Ops (S := shape T z) L.rel Pt (Ans cap) where
  Salt := Word 128
  Sent := Word 128
  T := wholeTree G (heap 2, heap 3) 106 children
  C := F.chain
  nonce := pure (coins 0)
  salt _ r := pure r
  coins _ σ _ := (·, fun m => bits (121 + ·.val) (coins (2 + maskNo m))) <$> children σ 1 (coins 1)
  leaf σ i j s := (fun x => (word 256 x, bits (256 + F.at' ·) x, fun m => bits (256 + F.ℓ + 11 * maskNo m + ·.val) x)) <$>
    H (256 + F.tape) (.leaf σ (leafNode i (index j)) s)
  hash σ _ e l := bits maskNo <$> H (masks z) (.label σ (prodNo e) (numb F.at' l))

/-! ## The encoding: fields in the order of the layout, little-endian and without gaps -/
def length : ℕ := (F.layout.map fun x => x.1 * x.2).sum / 8
/-- Item i of field n. -/
def item (x n i : ℕ) : ℕ := field x (((F.layout.take n).map fun y => y.1 * y.2).sum + i * (F.layout.getD n 0).1) (F.layout.getD n 0).1
/-- The message of step t, with zero in the places that are not sent. -/
def message (x t : ℕ) : Fin 2 → K := fun i =>
  (z.steps[t]?).elim 0 fun s => if h : i.val < s.size then .ofWord (F.item x 3 (padNo ⟨s, i, h⟩)) else 0
/-- The length is exact, the opening fits, and unused seeds are zero. -/
def decode (b : Bytes) : Option (Proof (F.ops 0)) :=
  let x := number b
  let c : G.Chal := bits spotNo (F.item x 7 0)
  if b.length = F.length ∧ (copath c).length ≤ 106 ∧ ∀ i < 106, (copath c).length ≤ i → F.item x 5 i = 0 then some
    { sent := word 128 (F.item x 7 1)
      fix := (fun i => bits F.at' (F.item x 0 i.1.val), 0)
      garbled e := bits maskNo (F.item x 1 (prodNo e))
      opening := (tops c 1).map fun p => word 128 (F.item x 5 ((copath c).idxOf p))
      hidden i := word 256 (F.item x 6 i.val)
      later := ⟨(), fun r => .ofWord (F.item x 2 r.val), F.message x 0, fun r => F.message x (r.val + 1),
        fun k => .ofWord (F.item x 4 k.val), c, word 39 (128 * F.item x 8 0 + F.item x 7 0 / 2 ^ 121)⟩ }
  else none
def encode {coins : ℕ → Word 128} (π : Proof (F.ops coins)) : Bytes :=
  let c : G.Chal := π.later.c
  let fields : List (List ℕ) := [List.ofFn fun i : Fin 11 => numb F.at' (π.fix.1 ⟨i, trivial⟩),
    byProduct fun e => numb maskNo (π.garbled e), words π.later.α,
    ((π.later.m1 :: List.ofFn π.later.msgs).zipIdx.flatMap fun m => sent z m.2 m.1), words π.later.a,
    (copath c).map fun p => (π.opening.getD ((tops c 1).idxOf p) 0).val, List.ofFn fun i : Fin 11 => (π.hidden i).val,
    [numb spotNo c + 2 ^ 121 * (π.later.ctr % 128), π.sent.val], [π.later.ctr / 128]]
  le F.length ((F.layout.zip fields).foldr (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0)
def verify (s : L.St) (b : Bytes) : Run cap Bool := (F.decode b).elim (pure false) ((F.ops 0).verify s)
def prove (coins : ℕ → Word 128) (s : L.St) (w : Bits T) : Run cap (Option Bytes) :=
  Option.map F.encode <$> (F.ops coins).prove (s, L.say s (Sum.elim 0 w)) (Sum.elim 0 w)
end Form
end Vrf.Transparency.Bytes
