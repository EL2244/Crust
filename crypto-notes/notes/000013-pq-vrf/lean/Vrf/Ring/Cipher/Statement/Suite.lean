import Vrf.Ring.Statement.Called
import Vrf.Ring.Statement.Code
import Vrf.Core.Statement.Work
/-! # The suite Aes: seed trees and challenges from ideal ciphers

AES-128 under a seed gives its node or leaf, and AES-256 under a digest gives the matrix R or the weights χ. All other calls
are those of `Setup.called`. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk

/-- The scheme with the proof system's oracles computed by `run`, and with `tag` in its proofs, as in `Scheme.recut`. The games
name their environment, so ν is not read. -/
@[reducible] def Scheme.routed {W : Ideal.World} {K X M V T Z : Type} (S : Scheme W K X M V) {R : Z → Type} [∀ z, Fintype (R z)]
    [∀ z, Nonempty (R z)] (run : (z : S.Z) → Prog Z R (S.RZ z)) (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) : Scheme W K X M V :=
  { S with
    Z := Z, Pf := S.Pf × T, RZ := R, ν := fun _ => unif _
    Γ := {
      prove s w := (S.Γ.prove s w >>= fun π => π.elim (pure none) fun π => (fun t => some (π, t)) <$> tag s π).via run
      verify s π := (do let ok ← S.Γ.verify s π.1; let t ← tag s π.1; pure (ok && decide (t = π.2))).via run
      once := False, same := S.Γ.same, σ := Unit, start := (), set _ _ := none, simulate _ u := pure (none, u)
      secret := S.Γ.secret, guess _ _ := [], extract _ _ _ := none }
    fresh := id, unset _ := rfl }

namespace Setup
variable (S : Setup) (X M : Type)
abbrev Leaf := Σ i, Idx (S.G.n i)
/-- The blocks that are encrypted, and how the results are read. Blocks are strings of the length of a seed. -/
structure Aes where
  (nb : ℕ) (node : S.z.Salt → S.P → Fin 2 → S.Seed) (leaf : S.z.Salt → S.Leaf → Fin (nb + 2) → S.Seed)
  (cut : (i : Fin S.G.τ) → (Fin (nb + 2) → S.Seed) → (S.whole X M).S.Tape i)
  (line : Fin 4 × Rel.Col (S := (S.whole X M).S) (S.whole X M).R → S.Seed) (weight : (S.whole X M).R.NH → S.Seed) (toK : S.Seed ≃ S.G.K)
/-- Both ciphers, in both directions. -/
abbrev Ciphers := (S.Seed × Bool × S.Seed) ⊕ S.z.D × Bool × S.Seed
abbrev Ciphers.Ans : S.Ciphers → Type := Two (fun _ => S.Seed) fun _ => S.Seed
variable {S X M} {ℓ : S.Lanes} (u : S.Outputs ℓ X M) (a : S.Aes X M)
abbrev Aes.Ans (u : S.Outputs ℓ X M) : (S.blocks ℓ X M u).Call ⊕ S.Ciphers → Type := Two (S.blocks ℓ X M u).Ans (Ciphers.Ans S)
instance (z) : Fintype (Aes.Ans u z) := by rcases z with z | z | z <;> infer_instance
instance (z) : Nonempty (Aes.Ans u z) := by rcases z with z | z | z <;> infer_instance
def aes128 (k x : S.Seed) : Prog _ (Aes.Ans u) S.Seed := call (R := Aes.Ans u) (.inr (.inl (k, true, x)))
def aes256 (k : S.z.D) (x : S.Seed) : Prog _ (Aes.Ans u) S.Seed := call (R := Aes.Ans u) (.inr (.inr (k, true, x)))
/-- An answer of `Setup.coded`, from the hashes and the ciphers. -/
def Aes.run : (y : S.Hash ℓ X M) → Prog _ (Aes.Ans u) ((S.digests ℓ X M).Ans y)
  | .rest ⟨.node σ p s, _⟩ => do pure (← aes128 u s (a.node σ p 0), ← aes128 u s (a.node σ p 1))
  | .rest ⟨.leaf σ i j s, _⟩ => a.cut i <$> all fun n => aes128 u s (a.leaf σ ⟨i, j⟩ n)
  | .rest ⟨.one h, _⟩ => (fun y => (fun r k => a.toK (y (r, k)), ())) <$> all fun x => aes256 u h (a.line x)
  | .rest ⟨.chi h, _⟩ => all fun k => a.toK <$> aes256 u h (a.weight k)
  | y => up ((S.blocks ℓ X M u).run y)
/-- Random oracles and ideal ciphers. -/
def Aes.ideal : Env _ (Aes.Ans u) :=
  Core.beside (.random fun _ => unif _) (Core.beside (Core.idealCipher S.Seed S.Seed) (Core.idealCipher S.z.D S.Seed))
/-- **The Ascon ring VRF in the suite Aes.** -/
abbrev Aes.scheme [Fintype X] (W₀ : Ideal.World) := (S.coded ℓ X M W₀).routed (a.run u) (S.tag ℓ X M W₀)
/-- What soundness asks. The commitment fixes the first two blocks of a leaf, whose inputs are x and `flip` x. The inputs for R
and for χ are distinct. -/
structure Aes.Binds : Prop where
  commits : ∀ i y y', (a.cut i y).1 = (a.cut i y').1 → y 0 = y' 0 ∧ y 1 = y' 1
  pair : ∃ flip : S.Seed → S.Seed, Function.Involutive flip ∧ (∀ x, flip x ≠ x) ∧ ∀ σ x, a.leaf σ x 1 = flip (a.leaf σ x 0)
  (line : Function.Injective a.line) (weight : Function.Injective a.weight)
/-- What hiding asks as well. A tape is uniform if its blocks are. The salt has a part in `B`, and an input is that part with
a counter that names the node or leaf and the block. The rest of the salt may rename the counters. -/
structure Aes.Counts (B : Type) : Prop where
  even : ∀ i, (unif _).map (a.cut i) = unif _
  counters : ∃ (Rest Ctr : Type) (part : S.z.Salt ≃ B × Rest) (blk : B × Ctr ↪ S.Seed)
    (ctr : Rest → {p // p ∈ S.tree.1.nodes ++ S.tree.2.nodes} × Fin 2 ⊕ S.Leaf × Fin (a.nb + 2) ↪ Ctr), ∀ σ,
    (∀ p b, a.node σ p.1 b = blk ((part σ).1, ctr (part σ).2 (.inl (p, b)))) ∧
    ∀ x n, a.leaf σ x n = blk ((part σ).1, ctr (part σ).2 (.inr (x, n)))
/-- `Setup.Small` for a fresh salt of any length. As in the code, h1 reads the statement through h0 alone. -/
structure Sized (S : Setup) : Prop where
  (exact : S.G.Exact) (basis : LinearIndependent (ZMod 2) S.β)
  (field : Fintype.card S.G.K = 2 ^ 128) (work : 9 * S.z.num * 2 ^ 128 ≤ 3 * Fintype.card S.G.Chal * S.z.den)
  (seed : Fintype.card S.Seed = 2 ^ 128) (salt : Fintype.card S.z.Salt = 2 ^ 256)
  (digest : Fintype.card S.z.D = 2 ^ 256) (com : Fintype.card S.Com = 2 ^ 256) (groups : 0 < S.G.τ) (loose : S.z.binds = false)
end Setup

namespace Code
open Vrf.Math
/-- The code's parameters with a fresh salt of `s` bits. The code has s = 128. -/
abbrev salted (s : ℕ) : Setup := { setup with z := { sizes with Sent := BitVec s, finSent := inferInstance, neSent := inferInstance } }
def saltedLanes (s : ℕ) : (salted s).Lanes := { lanes with }
/-- Block i of the place p: the low half of the salt, plus p in the high word and i in the low one. -/
def input (σ : BitVec 256) (p i : ℕ) : BitVec 128 := σ.setWidth 128 ^^^ .ofNat 128 (p <<< 64) ^^^ .ofNat 128 i
/-- The blocks as one number, the first lowest. -/
def joined {n : ℕ} (y : Fin n → BitVec 128) : ℕ := ∑ i, (y i).toNat <<< (128 * i.val)
/-- **The suite Aes** (rust/src/oracle.rs). -/
def aes (s : ℕ) (X M : Type) : (salted s).Aes X M where
  nb := 11
  node σ p b := input σ p b
  leaf σ x n := input σ (spotOf x) n
  cut _ y := let n := joined y
    (word n 0 256, fun w => bit n (256 + wire w), fun m t => bit n (256 + (1195 + 11 * Code.mask m + t)))
  line x := .ofNat 128 (12 <<< 56) ^^^ .ofNat 128 (1203 * x.1 + column x.2)
  weight k := .ofNat 128 (13 <<< 56) ^^^ .ofNat 128 (check k)
  toK := ⟨fun x => (⟨x⟩ : Gf 128), fun x => x.val, fun _ => rfl, fun _ => rfl⟩
end Code

end Vrf.Ring
