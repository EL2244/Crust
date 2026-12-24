import Vrf.Symmetric.Rows.Statement.Quantum
import Vrf.Symmetric.Rows.Statement.Games
import Vrf.Symmetric.AesSum.Statement.Keyed
/-! # The AES-sum VRF against quantum queries (designs/d-symmetric/proofs.md, section 8) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Qrom
open Nizk (rom)
variable {G Z M α : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type}

def shift : (c : (G ⊕ Z) ⊕ M) → Prog ((G ⊕ M) ⊕ Z) (Two (Two RG RM) V) (Two (Two RG V) RM c)
  | .inl (.inl g) => left (left (call g)) | .inl (.inr z) => right (call z) | .inr m => left (right (call m))
/-- **The player that holds the random oracles on Z.** -/
def apart (ν : (z : Z) → PMF (V z)) (p : Prog ((G ⊕ Z) ⊕ M) (Two (Two RG V) RM) α) : Prog (G ⊕ M) (Two RG RM) α := aside ν (p.via shift)
/-- It has the same advantage in the telling game. -/
def Apart : Prop := ∀ (G Z O : Type) (RG : G → Type) (V : Z → Type) (C : Keyed G RG O) (E : Env G RG) (ν : (z : Z) → PMF (V z)) ω η
  (B : (beneath C V).tested.Player Prop), (beneath C V).telling (rom E ν) ω η B = C.telling E ω η fun pk => apart ν (B pk)
/-- **The AES-sum VRF with hashed trees,** for one user, down to AES-128 as a pseudorandom permutation. A makes q queries in l layers
and h classical calls, to any oracles, and n ≤ 2^64 requests. The player B keeps q and l, and makes one test for a query of the proof's
hashes. The distinguisher calls its permutation 2 n + 2 times, classically. -/
def SumQuantum : Prop := ∀ (In : Type) Γ c z co sa H dg n₀ one ε, let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K
  Nonempty (Blk ≃ₗ[F2] Γ.K) → (R.form Γ C 15 c z co sa).QHides H dg n₀ one ε → let D := R.told Γ C 15 c z co sa H dg n₀ (0 : Blk)
  ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
  n ≤ 2 ^ 64 → let W := work q l (h + 3 * n + 1); W ≤ 2 ^ 128 / 16 → let S := sumSetting In
  let B : S.keyed.tested.Player Prop := fun pk => apart Pt.law (D.reduce μ A pk)
  (D.simulator Y (unif _) (unif _)).delta (Normal.world (rom (.random (sumLaw In)) Pt.law) _ μ) (fun _ => μ) A ≤
    ε D.M.stuck (work q l h) n (work q l (h + n + 1)) + |prp S.world S.aes (S.prober.run B ())| + S.second +
      √(W / 2 ^ 128) + (3 * W + 1) / 2 ^ 128 + 1 / 2 ^ 54 ∧
  S.Probes B q l (h + 2 * n) n ∧ (∀ pk, Counted S.keyed.tested.mark (· matches .inr (.peek _)) 1 q l h (B pk)) ∧
  Law.Calls Sum.isRight (S.prober.run B ()) (2 * n + 2)
end Vrf.Symmetric.Rows
