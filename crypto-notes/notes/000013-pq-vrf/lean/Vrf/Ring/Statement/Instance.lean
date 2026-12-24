import Vrf.Ring.Statement.Maps
import Vrf.Ring.Statement.Point
import Vrf.Ring.Statement.Tree
import Vrf.Vole.Statement.Claims
/-! # The Ascon ring VRF for a verifier that reads the ring (README, section 3; proofs.md, section 1)

The scheme of Theorem 1 with Ascon's own permutation, the table and the proof system of designs/d-symmetric on one seed tree,
with digests, a hashed salt and fresh coins. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal

instance (c : Fin 9 → ℕ) : Fintype (Check c) := derive_fintype% _
instance (c : Fin 9 → ℕ) : Fintype (Wire c) := derive_fintype% _
abbrev Block := State (ZMod 2)

/-- What is left open: the tables of the residue masks with their field, the seed tree, the sizes of hashes, the basis that
packs keys, the selector's lengths, and the place of the ring behind each place of the table. -/
structure Setup where
  (G : Gadget) (z : Sizes) (Seed Com P : Type)
  [finS : Fintype Seed] [zeroS : Inhabited Seed] [finC : Fintype Com] [zeroC : Inhabited Com]
  (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) (formed : Tr.Formed tree)
  (β : Fin 128 → G.K) (c : Fin 9 → ℕ) (N : ℕ) (place : Digits c → Fin N) (digits : Fin N → Digits c)
  onto : ∀ i, place (digits i) = i
attribute [instance] Setup.finS Setup.zeroS Setup.finC Setup.zeroC
namespace Setup
variable (S : Setup) (X M : Type)
/-- The statement with its two hashed points. The first hash covers all of it. -/
abbrev St := Stm (Fin S.N → Block) X M Block × Block × Block
variable {X M}
def data (s : S.St X M) : Public S.c (ZMod 2) := ⟨fun i => s.1.root (S.place i), s.1.v, s.2.1, s.2.2⟩
variable (X M)
/-- Degree 9, four lines, and up to four proofs with one salt. -/
@[reducible] def whole : Whole where
  G := S.G
  Tail := Wire S.c
  Pad := Empty
  Com := S.Com
  dm := 8
  ln := 4
  z := S.z
  co := .fresh
  t := 4
  Seed := S.Seed
  P := S.P
  R := plain (St := S.St X M) (NQ := Empty) (fun _ => Empty.elim) fun s n x => constraint S.β (S.data s) n (x ∘ .inr)
  sa := .hashed
  tree := S.tree
  cap := S.cap
  formed := S.formed
variable {X M}
/-- The key in a string of witness bits. -/
def keyBits (w : Wire S.c → ZMod 2) : KeyBits := (fun j => w (.k1 j), fun j => w (.k2 j), fun j => w (.k3 j))
variable (X M)
/-- A witness is a key and a place. The prover commits to the honest wires, and the extractor reads key and place back. -/
def outer : Outer (S := (S.whole X M).S) (S.whole X M).R (S.St X M) (KeyBits × Fin S.N) KeyBits where
  st := id
  rel s w := s.1.root w.2 = asconF w.1.key s.2.1 ∧ asconF w.1.key s.2.2 = s.1.v
  wit s w := pure (Sum.elim 0 (Wires.honest s.2.1 s.2.2 w.1.key (S.digits w.2)).write, (), fun _ _ => ())
  fake _ := pure ((), fun _ _ => ())
  secret := Prod.fst
  proj l := some (S.keyBits l)
  read _ _ _ _ _ w := if h : ∃ i, (Wires.read (w ∘ .inr)).s = selector i then some (S.keyBits (w ∘ .inr), S.place h.choose) else none
def system := (S.whole X M).system (S.outer X M)
variable [Fintype X] (W₀ : Ideal.World)
/-- F(k, H(a)) with Ascon's permutation. -/
def F : Fn (hashed W₀ (Option X) Block) KeyBits (Option X) Block := atPoint fun _ k h => asconF k.key h
/-- **The Ascon ring VRF.** -/
def scheme : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block where
  F := F X W₀
  T := table _ Block S.N
  C := Block × Block
  Wit := KeyBits × Fin S.N
  inst s := (Calc.ask (W := hashed W₀ (Option X) Block) (.inl none)).bind fun h =>
    (Calc.ask (W := hashed W₀ (Option X) Block) (.inl (some s.x))).map (h, ·)
  rel := (S.outer X M).rel
  key := Prod.fst
  path := Prod.snd
  wit _ k p := .pure (k, p)
  sound _ _ _ h := h
  complete _ _ _ _ h h' := ⟨⟨h, h'⟩, rfl⟩
  Z := _
  Pf := _
  G := KeyBits
  RZ := _
  ν := Pt.law
  Γ := S.system X M
  fresh := id
  unset _ := rfl
  apart _ _ h := congrArg Prod.fst (h.elim id And.left)
  keyOf := id
  guessed _ := rfl

/-- The page's presets: K has 2^128 elements, the last challenge and the work before it have 130 bits together (121 and 9 at
the "small" preset), seeds and the fresh salt have 128 bits, digests and commitments 256. -/
structure Small : Prop where
  (exact : S.G.Exact) (basis : LinearIndependent (ZMod 2) S.β)
  (field : Fintype.card S.G.K = 2 ^ 128) (work : 9 * S.z.num * 2 ^ 128 ≤ 3 * Fintype.card S.G.Chal * S.z.den)
  (seed : Fintype.card S.Seed = 2 ^ 128) (sent : Fintype.card S.z.Sent = 2 ^ 128) (salt : Fintype.card S.z.Salt = 2 ^ 256)
  (digest : Fintype.card S.z.D = 2 ^ 256) (com : Fintype.card S.Com = 2 ^ 256) (groups : 0 < S.G.τ)
/-- The calls of one verification or simulation, and of one proof at worst. -/
abbrev nv : ℕ := Vole.nv (S.whole X M).S (S.whole X M).R
abbrev np : ℕ := Vole.np (S.whole X M).S (S.whole X M).R S.z
end Setup

/-- **Lemma 2:** ε_ext ≤ 3N/2^128 + 7N²/2^256, where N counts all calls of the proof system's hashes. -/
def AsconExtracts : Prop := ∀ (S : Setup) (X M : Type), S.Small → (S.system X M).Extracts Pt.law fun q n m =>
  let N : ℝ := q + (n + m) * S.nv X M; 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
/-- **Lemma 1,** for up to 2^94 proofs: ε_zk ≤ 5(q + n)/2^128 + 4N²/2^256, beside the chance that one of at
most four guesses a call is an honest key. The last term is the chance that no counter serves. -/
def AsconHides : Prop := ∀ (S : Setup) (X M : Type), S.Small →
  (S.system X M).Lawful 4 (S.np X M) (S.nv X M) (S.nv X M) ∧
  (S.system X M).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * S.nv X M
    if n ≤ 2 ^ 94 then 5 * (q + n) / 2 ^ 128 + 4 * N ^ 2 / 2 ^ 256 + n * (S.whole X M).faker.stuck else 1

end Vrf.Ring
