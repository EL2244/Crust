import VrfRefine.AsconRingHash.Statement.Crate
import VrfRefine.AsconRing.Statement
import Vrf.Ring.Statement.Called
/-! # The module oracle of ascon-ring-vrf computes SHAKE128 and AES on named strings

`table` answers the oracles of Vrf.Ring.Setup.digests from a function F of strings, and in the suite Aes from AES where the code
expands seeds and challenges. Joins says that the translated module computes these tables for F = SHAKE128. Separates says
that in the suite Shake each answer is a string of bits of F, and that no bit serves twice. So the answers are uniform and
independent when the bits of F are. Cuts says the same at the calls of Vrf.Ring.Setup.called, where the games are played. -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_vrf.params (Suite)

abbrev Stream := ℕ → Fin 256
abbrev Dig := BitVec 256
abbrev Seed := BitVec 128

/-! ## Strings -/
def enc {n : ℕ} (x : BitVec n) : Bytes := le (n / 8) x.toNat
/-- n bytes that hold the bit x i at the place p i, and zeros elsewhere. -/
def pack {ι : Type} (n : ℕ) (p : ι → ℕ) (x : ι → ZMod 2) : Bytes :=
  le n (Nat.ofBits fun t : Fin (8 * n) => decide (∃ i, p i = t ∧ x i = 1))
def ofBlock (v : Block) : Bytes := pack 40 (fun p : Fin 5 × ZMod 64 => 64 * p.1 + p.2.val) fun p => v p.1 p.2
def ofField {n : ℕ} (a : Fin n → Gf 128) : Bytes := (List.ofFn a).flatMap fun x => le 16 x.word
/-- The start of a string that is hashed in a batch: the domain, an index of seven bytes and a digest. -/
def head (d : Fin 256) (i : ℕ) (h : Dig) : Bytes := d :: le 7 i ++ enc h
/-- The uses of SHAKE128, with their inputs. -/
inductive Use
  | statement (u : Suite) (d : Dig) (x : In) (m : Bytes) (v : Block) (r : Seed)
  | first (σ : Dig) (d : Fin 8 → Dig) (c : W.S.Fix) (γ : G.E → Vrf.Vole.Bits W.S.Mask)
  | second (h : Dig) (α β : Fin 4 → Gf 128)
  | third (h : Dig) (a : Fin 8 → Gf 128) (c : Gf 128)
  | grind (h : Dig) (c : Fin (2 ^ 32))
  | point (x : Option In)
  | output (x : In) (v : Block)
  | ring (R : Fin 1024 → Block)
  /-- A node or a leaf, by its place in the tree. -/
  | seed (σ : Dig) (p : Fin 45056) (s : Seed)
  | lane (j : Fin 8) (σ : Dig) (l : Fin 11264 → BitVec 64)
  | label (σ : Dig) (e : G.E) (l : Vrf.Vole.Bits (Wire c10))
  /-- Stream j of the matrix R, or of the weights χ. -/
  | challenge (χ : Bool) (j : Fin 8) (h : Dig)
def Use.string : Use → Bytes
  | statement u d x m v r => 0 :: [1024, 0, if u = .Aes then 0 else 1, 9, 11, 121, 9, 106].flatMap (le 4) ++
      enc d ++ ofBlock v ++ enc r ++ le 8 x.1.length ++ x.1 ++ m
  | first σ d c γ => 1 :: enc σ ++ (List.range 4).flatMap (fun k => (List.ofFn d).flatMap fun x => le 8 (x.toNat >>> (64 * k))) ++
      pack 1644 (fun p : {i // G.lead i} × Wire c10 => 1195 * p.1.1 + wire p.2) (fun p => c.1 p.1 p.2) ++
      pack 468 (fun p : G.E × W.S.Mask => 12 * Crt.index p.1 + mask p.2) fun p => γ p.1 p.2
  | second h α β => 2 :: enc h ++ ofField α ++ ofField β
  | third h a c => 3 :: enc h ++ ofField (fun k => a k.rev) ++ le 16 c.word
  | grind h c => head 4 c h
  | point none => [5]
  | point (some x) => 6 :: x.1
  | output x v => 7 :: ofBlock v ++ x.1
  | ring R => 8 :: (List.ofFn R).flatMap ofBlock
  | seed σ p s => head 9 p σ ++ enc s
  | lane j σ l => head 10 j σ ++ (List.ofFn l).flatMap enc
  | label σ e l => head 11 (Crt.index e) σ ++ pack 152 wire l
  | challenge χ j h => head (if χ then 13 else 12) j h

/-! ## Streams -/
variable (F : Bytes → Stream) (u : Suite)
/-- The blocks E(x), E(x + 1), …, where + is XOR. -/
def counter (E : Seed → Seed) (x : Seed) : Stream := fun i => .ofNat 256 ((E (x ^^^ .ofNat 128 (i / 16))).toNat >>> (8 * (i % 16)))
/-- The expansion of a seed. AES reads the lower half of σ alone. -/
def expand (σ : Dig) (p : Fin 45056) (s : Seed) : Stream := match u with
  | .Shake => F (Use.seed σ p s).string
  | .Aes => counter (Faest.aes 128 s) (σ.setWidth 128 ^^^ .ofNat 128 (p.val <<< 64))
/-- The expansion of a digest. In the suite Shake, eight streams give words of eight bytes in turn. -/
def spread (χ : Bool) (h : Dig) : Stream := match u with
  | .Shake => fun i => F (Use.challenge χ (.ofNat 8 (i / 8)) h).string (8 * (i / 64) + i % 8)
  | .Aes => counter (Faest.aes 256 h) (.ofNat 128 ((if χ then 13 else 12) <<< 56))
/-- The first n bytes as a number. -/
def lead (f : Stream) (n : ℕ) : ℕ := Code.number (read f 0 n)
def Use.digest (x : Use) : Dig := word (lead (F x.string) 32) 0 256

/-! ## Tables -/
abbrev δ := setup.digests lanes In Bytes
/-- The unmarked points that the code calls. -/
def Called : Point → Prop
  | .node _ p _ => p < 22528
  | .label _ t .. => t = none
  | .leaf .. | .second .. | .third .. | .one _ | .chi _ | .grind .. | .delta .. => True
  | _ => False
variable (fill : (z : Point) → z.Ans)
/-- Their answers. One string gives the challenge in 121 bits and the answer at grind in the next 16. -/
def plain : (z : Point) → z.Ans
  | .node σ p s => if h : p < 22528 then let n := lead (expand F u σ ⟨p, h.trans (by decide)⟩ s) 32; (word n 0 128, word n 128 128)
      else fill (.node σ p s)
  | .leaf σ i j s => let n := lead (expand F u σ ⟨spotOf ⟨i, j⟩, (spotOf_bounds _).2⟩ s) 208
      (word n 0 256, fun w => bit n (256 + wire w), fun m t => bit n (256 + (1195 + 11 * mask m + t)))
  | .label σ none e l => fun m => bit (lead (F (Use.label σ e l).string) 8) (mask m)
  | .second h α β _ => (Use.second h α β).digest F
  | .third h a c => (Use.third h a c).digest F
  | .one h => (fun r k => element (lead (spread F u false h) (16 * 4812)) (128 * (1203 * r + column k)), ())
  | .chi h => fun k => element (lead (spread F u true h) (16 * 2544)) (128 * check k)
  | .delta h c => chal (lead (F (Use.grind h c).string) 24) 0
  | .grind h c => (word (lead (F (Use.grind h c).string) 24) 121 16).toFin
  | z => fill z
def table : (y : δ.Pt) → δ.Ans y
  | .inner (.inl R) => (Use.ring R).digest F
  | .inner (.inr (j, σ, l)) => (Use.lane j σ l).digest F
  | .outer (.inl (x, m, v, r)) d => (Use.statement u (d (0 : Fin 1)) x m v r).digest F
  | .outer (.inr (σ, c, γ)) d => (Use.first σ d c γ).digest F
  | .rest y => plain F u fill y.1
/-- The tables of the scheme. The points and the outer hash are the same in both suites. -/
def tables : Tables where
  H x := block (lead (F (Use.point x).string) 40) 0
  g z := Vrf.Vole.val (table F u fill) (δ.run z)
  out x v i := F (Use.output x v).string i

/-! ## Claims -/
/-- What the two steps give. -/
def Unfolds : Prop := ∀ F u fill, let g := (tables F u fill).g
  (∀ R x m v p r, g (.salt (⟨R, x, m, v⟩, p) r) = (Use.statement u ((Use.ring R).digest F) x m v r).digest F) ∧
  (∀ σ l c γ, g (.first none σ (l, c, γ) ()) =
    (Use.first σ (fun j => (Use.lane j σ (lanes.lane j l)).digest F) c γ).digest F) ∧
  ∀ z, Called z → g z = plain F u fill z
/-- **The crate's hashes compute the tables of SHAKE128,** in each suite, and a loaded ring holds the hash of its keys. -/
def Joins : Prop := (∀ u fill, Computes crate u (tables Fips204.Keccak.shake128 u fill)) ∧
  ∀ r R, Loaded crate r R → AsconRing.digest r.hash = (Use.ring R).digest Fips204.Keccak.shake128
/-- All oracles that the code calls: the hash to points, the outer hash, and those of the proof system. -/
abbrev Call := Option In ⊕ In × Block ⊕ {y : δ.Pt // ∀ z, y = .rest z → Called z.1}
abbrev Call.Ans : Call → Type | .inl _ => Block | .inr (.inl _) => Out | .inr (.inr y) => δ.Ans y.1
def Call.answer : (c : Call) → c.Ans
  | .inl x => (tables F .Shake fill).H x | .inr (.inl x) => (tables F .Shake fill).out x.1 x.2 | .inr (.inr y) => table F .Shake fill y.1
/-- **Separation.** Distinct uses and inputs give distinct strings. Each answer is, one to one, a list of bits of F at places
that no other bit of any answer has. The other points take the filling. -/
def Separates : Prop := Function.Injective Use.string ∧
  (∃ (B : Call → Type) (e : ∀ c, (B c → Bool) ≃ c.Ans) (place : (Σ c, B c) → Use × ℕ), Function.Injective place ∧ ∀ F fill c,
    c.answer F fill = e c fun b => let p := place ⟨c, b⟩; (F p.1.string (p.2 / 8)).val.testBit (p.2 % 8)) ∧
  ∀ F u fill z, ¬ Called z → plain F u fill z = fill z

/-! ## The calls of Setup.called -/
abbrev Hash := setup.Hash lanes In Bytes
/-- The use behind a call in the suite Shake, if the code makes it. -/
def use : (b : Hash) → Fin b.calls → Option Use
  | .inner (.inl R), _ => some (.ring R)
  | .inner (.inr (j, σ, l)), _ => some (.lane j σ l)
  | .outer (.inl (x, m, v, r)) d, _ => some (.statement .Shake (d (0 : Fin 1)) x m v r)
  | .outer (.inr (σ, c, γ)) d, _ => some (.first σ d c γ)
  | .rest ⟨.node σ p s, _⟩, _ => if h : p < 22528 then some (.seed σ ⟨p, h.trans (by decide)⟩ s) else none
  | .rest ⟨.leaf σ i j s, _⟩, _ => some (.seed σ ⟨spotOf ⟨i, j⟩, (spotOf_bounds _).2⟩ s)
  | .rest ⟨.label σ none e l, _⟩, _ => some (.label σ e l)
  | .rest ⟨.second h α β _, _⟩, _ => some (.second h α β)
  | .rest ⟨.third h a c, _⟩, _ => some (.third h a c)
  | .rest ⟨.one h, _⟩, j => some (.challenge false j h)
  | .rest ⟨.chi h, _⟩, j => some (.challenge true j h)
  | .rest ⟨.grind h c, _⟩, _ => some (.grind h c)
  | _, _ => none
/-- **Each call has a use of its own,** apart from the points and the outer hash. For some way ω to cut outputs, the tables are
those of the calls t whose outputs are the first 76,992 bits of F on their strings, the most that the code reads. -/
def Cuts : Prop := (∀ (c c' : Σ b : Hash, Fin b.calls) x, use c.1 c.2 = some x → use c'.1 c'.2 = some x → c = c') ∧
  (∀ b j x v, use b j ≠ some (.point x) ∧ ∀ x, use b j ≠ some (.output x v)) ∧
  ∃ (ω : setup.Outputs lanes In Bytes) (e : ∀ b j x, use b j = some x → (Fin 76992 → Bool) ≃ ω.U b), let β := setup.blocks lanes In Bytes ω
    ∀ (F : Bytes → Stream) (t : (c : β.Call) → β.Ans c),
      (∀ b j x h, t ⟨b, j⟩ = e b j x h fun i => (F x.string (i / 8)).val.testBit (i % 8)) →
      ∃ fill, (tables F .Shake fill).g = fun z => Vrf.Vole.val (fun y => Vrf.Vole.val t (β.run y)) (δ.run z)
end VrfRefine.AsconRingHash
