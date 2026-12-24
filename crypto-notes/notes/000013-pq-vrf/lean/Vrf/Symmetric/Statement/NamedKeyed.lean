import Vrf.Symmetric.Statement.NamedQuantum
/-! # Hashes that see (pk, x, y), with a key for the coins

The salt and the coins hash the name of the statement, the coins under a key of their own, and no
salt need be sent. The messages are chained by digests. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Qrom

/-- The prover whose hashes see names, with its coins under the key κ. -/
def namedUnder (L : LeanForm) (name : L.R.St → L.R.St) (κ : L.z.Key) (x : L.R.St × L.R.Say) (w : Bits L.S.Wit) :
    Run L.X L.R (Option (Proof (naming (S := L.S) L.ops name))) :=
  Option.map (fun π => ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩) <$>
    (naming (S := L.S) (LeanForm.ops { L with co := L.co.rekey κ }) name).prove x w

namespace AsconVrf
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent)
abbrev wholeKeyed := withKey In G c z co .hashed (digests (S := (lean In G c z co 0).S) _ _) id rfl
/-- The verifier of AsconVrf.hashed, and its prover under the owner's key for coins. -/
@[reducible] def namedKeyed : (wholeKeyed In G c z co).Named :=
  { P := _, rel := _, Γ := hashSystem (lean In G c z co 0) ((), fun _ _ => ()) Stmt.name, J := hashedSubjects, rc := dress
    prove := fun k s => namedUnder (lean In G c z co 0) Stmt.name k.2 (s, (), fun _ _ => ()) }
/-- The reduction, with the calls of the permutation passed on. -/
def passedKeyed (μ : PMF Cipher.Dg) (A : Calling ((namedKeyed In G c z co).outputs Cipher.Dg)) :
    Calling (wholeKeyed In G c z co).F.keyed.tested :=
  (passing _ (wholeKeyed In G c z co).teller).run ((passing _ (namedKeyed In G c z co).renamer).run
    ((passingLayer _ (Normal.toValues id Normal.named μ)).run A))
/-- **The Ascon VRF with hashed trees, hashes of (pk, x, y) and a key for the coins.** The simulator is still, the reduction lands
in the game of the mode with one more hash of the seed, and δ has the error of hiding of Digests. -/
def NamedKeyed : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (μ : PMF Cipher.Dg),
  let N := namedKeyed In G c z co; let L := lean In G c z co 0
  (N.simulator _ (unif _) (unif _)).Still (fun _ => μ) 3 ∧ ∀ (A : Calling (N.outputs Cipher.Dg)) q d h n, A.Meets q d h n →
    Lands Pt.law (N.reduce μ A.real) (passedKeyed In G c z co μ A) q d (h + 1) n ∧
    (co.Underived → G.Exact → Finite (Pt (S := L.S) L.R L.X) → z.covers → 128 ≤ c → ∀ B, let E := hashWorld In G c z; let W := work q d h
      (N.simulator _ (unif _) (unif _)).delta (Normal.world E _ μ) (fun _ => μ) A.real ≤
        salted (2 ^ 128) (L.spread B) (L.fibre B) co.load L.faker.stuck W n (meet L.sa co n (work q d (h + n + 1))) +
          chained 3 (Fintype.card z.D) W n + 1 / 2 ^ 128 +
          (hashFrame In _).keyed.telling E (unif _) (unif _) (N.reduce μ A.real) + √(W / 2 ^ 320))
end AsconVrf
end Vrf.Symmetric
