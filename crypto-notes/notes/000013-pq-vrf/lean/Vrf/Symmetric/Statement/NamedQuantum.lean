import Vrf.Symmetric.Statement.AsconQuantum
import Vrf.Symmetric.Statement.Named
/-! # Hashes that see the name (pk, x, y) of a statement, against quantum queries

The simulator and the reduction read the hashes of a named proof at whole statements. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Qrom
open Quantum (Code)
open Nizk (rom)
variable {G Z : Type} {RG : G → Type} {V : Z → Type}

/-- A second proof for the frame of D, whose prover hashes names. -/
structure Told.Named (D : Told RG V) where
  (P : Type) (rel : D.F.St → Bits D.S.Wit → Prop) (Γ : Nizk.System rel V P (Bits D.S.Label))
  (prove : D.SK → D.F.St → Bits D.S.Wit → Prog Z V (Option P)) (J : Subjects V D.F.St) (rc : Proof D.O → P)
namespace Told.Named
variable {D : Told RG V} (N : D.Named)
abbrev scheme := D.F.owned N.Γ D.SK D.gen D.key N.prove
abbrev user := N.scheme.lasting 1 false true
abbrev values := N.scheme.system N.user
abbrev outputs (Y : Type) := (N.scheme.hashed Y).system N.user
variable [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X]
/-- The oracles, with names and statements swapped for the data d of the key. -/
abbrev world (d : D.F.D) := N.J.world (D.F.flips fun _ => pure d)
/-- The swap makes c calls at most, and keeps the laws of answers. Behind it, the prover is that of D. -/
structure Ok (ν : (z : Z) → PMF (V z)) (c : ℕ) : Prop where
  law : ∀ z s, (ν (N.J.put z s)).map (N.J.back z s) = ν z
  swap : ∀ d s, Law.Plain all (D.F.flips (fun _ => pure d) s) c
  renames : ∀ k (σ : D.F.St → D.F.St) s w, σ s.name = s →
    ((N.prove k s w).via (N.J.relay (fun s => pure (σ s)) call)).Same (Option.map N.rc <$> D.prove k s w)
/-- **The renamer** reads the data of pk once, and swaps names with the statements that have these data. -/
def renamer : Code N.values.Pub (Two (Two RG V) N.values.Reply) Prop D.values.Pub (Two (Two RG V) D.values.Reply) Prop :=
  let ask (c : D.values.Ask) := right (R := Two RG V) (call c)
  { σ := D.F.D
    first k := (k, ·) <$> left (D.F.read (k 0))
    host
      | .inl c, d => (·, d) <$> left (N.world d c)
      | .inr (.output e), d => (·, d) <$> ask (.output e)
      | .inr (.act (.prove i x a)), d => (fun r => ((r.1.map (Prod.map id N.rc), ()), d)) <$> ask (.act (.prove i x a))
      | .inr (.act (.corrupt i)), d => (·, d) <$> ask (.act (.corrupt i))
      | .inr (.peek p), _ => p.elim
    last a _ := pure a }
/-- **The simulator** of D, behind the swap. -/
def sim (ω : PMF D.F.PK) : N.values.Sim :=
  { τ := (D.sim ω).τ, Z := Empty, V := Nothing, ν := fun _ => pure (), start := (D.sim ω).start
    oracle c s := (·, s) <$> (N.world s.2.1 c).via fun c => Prod.fst <$> (D.sim ω).oracle c s
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove i x a, b, s => (fun r => ((r.1.1.map (Prod.map id N.rc), ()), r.2)) <$> (D.sim ω).act (.prove i x a) b s
      | .corrupt _, _, s => pure (none, s)
    keeps | .prove .., _ => Hop.leaves_map _ fun _ => Bool.or_true _ | .corrupt _, _ => rfl }
def simulator (Y : Type) (ω : PMF D.F.PK) (η : PMF D.F.Val) : (N.outputs Y).Sim :=
  Normal.toScheme (Normal.simulator id Normal.named (N.sim ω) fun _ => η)
def reduce {Y : Type} (μ : PMF Y) (A : (N.outputs Y).Player Prop) : D.F.keyed.tested.Player Prop :=
  D.teller.run (N.renamer.run ((Normal.toValues id Normal.named μ).run A))
end Told.Named
/-- **Names cost nothing.** The renamer keeps δ and the counts. A call at a statement makes at most k calls that o marks. -/
def NamedValues : Prop := EachTold fun D E ν => ∀ [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) c ω η,
  N.Ok ν c → (N.sim ω).Still (fun _ => η) (c + 1) ∧
  ∀ A : N.values.Player Prop, let B := N.renamer.run A
    (N.sim ω).delta (rom E ν) (fun _ => η) A = (D.sim ω).delta (rom E ν) (fun _ => η) B ∧ ∀ n, Sends Sum.isLeft A n → Sends Sum.isLeft B n ∧
    ∀ j q d h, ((∀ k, Counted Sum.isLeft onZ j q d h (A k)) → ∀ k, Counted Sum.isLeft onZ j q d h (B k)) ∧
      ∀ o r, (∀ k, Counted Sum.isLeft Sum.isLeft j q d h (A k)) → (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) →
        (∀ b s, Law.Calls o (D.F.flips (fun _ => pure b) s) 1) → ∀ k, Counted Sum.isLeft (onG o) j q d (r + h) (B k)
/-- **Outputs, with named hashes.** -/
def NamedOutputs : Prop := EachTold fun D E ν => ∀ [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) c (Y : Type) (μ : PMF Y) ω η (ρ : ℝ),
  N.Ok ν c → 0 ≤ ρ → Spread η ρ →
  (N.simulator Y ω η).Still (fun _ => μ) (max (c + 1) 3) ∧ ∀ ε (A : (N.outputs Y).Player Prop) j j' q d h h' n, D.Hides ν ε →
  (∀ k, Counted Sum.isLeft (belowOuter onZ) j q d h (A k)) → (∀ k, Counted Sum.isLeft Normal.onHash j' q d h' (A k)) → Sends Sum.isLeft A n →
  (N.simulator Y ω η).delta (Normal.world (rom E ν) _ μ) (fun _ => μ) A ≤
    ε j q d h n + D.bad (rom E ν) + D.F.keyed.telling (rom E ν) ω η (N.reduce μ A) + √(work (j' * q) d h' * ρ)

namespace AsconVrf
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent)
abbrev whole := noKey In G c z co .hashed (digests (S := (lean In G c z co 0).S) _ _) id rfl
/-- The proof of AsconVrf.hashed. -/
@[reducible] def named : (whole In G c z co).Named :=
  let Γ := hashSystem (lean In G c z co 0) ((), fun _ _ => ()) Stmt.name
  { P := _, rel := _, Γ, prove := fun _ => Γ.prove, J := hashedSubjects, rc := dress }
/-- The reduction, with the calls of the permutation passed on. -/
def passedNamed (μ : PMF Cipher.Dg) (A : Calling ((named In G c z co).outputs Cipher.Dg)) : Calling (whole In G c z co).F.keyed.tested :=
  (passing _ (whole In G c z co).teller).run ((passing _ (named In G c z co).renamer).run
    ((passingLayer _ (Normal.toValues id Normal.named μ)).run A))
/-- δ for a player that computes Ascon's permutation, with the error ε of hiding. -/
def NamedReduces (ε : (W n W' : ℝ) → ℝ) : Prop := let N := named In G c z co
  ∀ (μ : PMF Cipher.Dg) (A : Calling (N.outputs Cipher.Dg)) q d h n, A.Meets q d h n → let E := hashWorld In G c z; let W := work q d h
    (N.simulator _ (unif _) (unif _)).delta (Normal.world E _ μ) (fun _ => μ) A.real ≤ ε W n (work q d (h + n + 1)) + 1 / 2 ^ 128 +
      (hashFrame In _).keyed.telling E (unif _) (unif _) (N.reduce μ A.real) + √(W / 2 ^ 320)
/-- **The Ascon VRF with hashed trees and hashes of (pk, x, y).** Both theorems hold, with one more hash of the seed. The error of hiding
is proved for fresh coins. This simulator does not hide coins derived from the offset, as in lean.py,
from a player that knows the witness. -/
def Named : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent), co.Unkeyed →
  let N := named In G c z co; let L := lean In G c z co 0
  N.scheme.hashed Cipher.Dg = hashed In G c z co ∧ (∀ μ : PMF Cipher.Dg, (N.simulator _ (unif _) (unif _)).Still (fun _ => μ) 3) ∧
  (∀ μ (A : Calling (N.outputs Cipher.Dg)) q d h n, A.Meets q d h n →
    Lands Pt.law (N.reduce μ A.real) (passedNamed In G c z co μ A) q d (h + 1) n) ∧
  (∀ one ε, L.QHides (digests (S := L.S) _ _) id rfl one ε → NamedReduces In G c z co (ε L.faker.stuck)) ∧
  (co = .fresh → G.Exact → Finite (Pt (S := L.S) L.R L.X) → z.covers → 128 ≤ c → ∀ B, NamedReduces In G c z co fun W n W' =>
    salted (2 ^ 128) (L.spread B) (L.fibre B) 0 L.faker.stuck W n (meet L.sa co n W') + chained 3 (Fintype.card z.D) W n)
end AsconVrf
end Vrf.Symmetric
