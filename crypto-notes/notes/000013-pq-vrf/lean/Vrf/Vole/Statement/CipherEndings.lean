import Vrf.Vole.Statement.QuantumCipher
import Vrf.Vole.Statement.EndingsQuantumHide
/-! # Zero knowledge on a tree from an ideal cipher, with digests and for each ending

The game is that of Statement/QuantumCipher.lean, for any chain of challenges. Digests add the term that they add for hash trees. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom
namespace CipherTree
variable (F : CipherTree) (ζ : Ending F.X) {C : F.X.Chain F.R} (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co))
/-- The bound of CipherHides, where no counter serves with the chance stuck. -/
def boundAt (stuck : ℝ) (μ n : ℕ) (W crowd : ℝ) : ℝ :=
  √(W * F.load μ) + 2 * (√(W * (16 / card F.Seed ^ 2)) + F.classes) + √(W * F.co.load) +
  n * (F.clash μ + 2 * stuck) + (F.h * n).choose (μ + 1) / card F.Seed ^ μ + crowd
/-- The gap between the prover of the ending ζ, with a uniform key for each user, and the simulator K, both on the cipher. The chain C
adds the term more. -/
def HidesAt (keep : Bool) (j μ : ℕ) (crowd : (q d h n : ℕ) → ℝ) (more : (W n : ℝ) → ℝ) : Prop :=
  ∀ (G U : Type) [Fintype U] (RG : G → Type) (E : Env G RG) (wit : Wits (S := F.S) F.R RG) (owner : F.R.St → U)
    (p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit (Proof (wholeOps F.G F.z F.tree F.cap C F.sa F.co)) Prop)
    (q d h n : ℕ), Math.Steady E → wit.Valid → Plays j q d h n p →
    let p' := p.via F.split
    let wit' : Wits (S := F.S) F.R (Two RG F.MoreAns) := fun s => Core.left (wit s)
    |(F.world E).Pr ((do
        let κ ← sample (unif (U → F.z.Key))
        (if keep then Prod.fst <$> p'.serve remember [] else p').via (proving wit' fun x => ζ.rekeyed (κ (owner x.1)) x)).via F.route) -
      (F.world E).Pr ((((hashedTells K (.none K)).simulate True p').via wit'.answer).via F.route)| ≤
      F.boundAt K.stuck μ n (Core.work (j * q) d h) (crowd q d h n) + more (Core.work (j * q) d h) n
/-- On a running transcript, and with digests. -/
def HidesBoth (keep : Bool) (j μ : ℕ) (crowd : (q d h n : ℕ) → ℝ) : Prop :=
  (∀ e, F.HidesAt ζ (F.runFakerAt ζ e) keep j μ crowd fun _ _ => 0) ∧
  F.HidesAt ζ (F.fakerAt ζ) keep j μ crowd (chained (F.R.more + 3) (card F.z.D))
end CipherTree
/-- With the plain ending on a running transcript this is the game of Statement/QuantumCipher.lean. -/
def CipherPlain : Prop := ∀ (F : Ciphered) keep j μ crowd,
  F.HidesAt .plain (F.runFakerAt .plain F.script) keep j μ crowd (fun _ _ => 0) ↔ F.Hides keep j μ crowd
/-- **CipherHides, with digests and for each ending.** -/
def CipherEndHides : Prop := ∀ (F : CipherTree) (ζ : Ending F.X) (μ : ℕ), F.Fine → ζ.Ok (S := F.S) F.R → F.blocks < card F.Seed →
  F.co matches .keyed .. → F.sent = none →
  F.HidesBoth ζ false 1 μ fun q d h n => Core.work q d (h + n + 1) ^ (μ + 1) / card (F.A × F.B) ^ μ
/-- The same for a short salt that is drawn and sent. -/
def SentEndHides : Prop := ∀ (F : CipherTree) (ζ : Ending F.X) (j μ : ℕ), F.Fine → ζ.Ok (S := F.S) F.R → F.blocks < card F.Seed →
  F.co = .fresh → F.sent.isSome → F.HidesBoth ζ true j μ fun _ _ _ n => n.choose (μ + 1) / card (F.A × F.B) ^ μ
end Vrf.Vole
