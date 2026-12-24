import Vrf.Vole.Statement.QuantumCipher
/-! # The simulator on the cipher lifts -/
noncomputable section
namespace Vrf.Vole
open Classical Common Nizk Qrom

/-- The player's calls keep their counts, so Lifts counts tests and requests. With its nodes and leaves computed from the cipher, the
simulator makes one call to the cipher, the hash for short salts or another hash for each call of the player. If a request costs k
hashes, it costs 2 max(2, nb) k such calls, and on a running transcript k is nv. -/
def CipherLifts : Prop := (∀ (F : CipherTree) (C : F.X.Chain F.R) (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co))
    (T : (wholeOps F.G F.z F.tree F.cap C F.sa F.co).Tells K) (G α : Type) (RG : G → Type) [∀ g, Nonempty (RG g)]
    (wit : Wits (S := F.S) F.R RG) (p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit _ α) (j q d h n k : ℕ),
    wit.Valid → Plays j q d h n p → Plays j q d h n (p.via F.split) ∧ ((∀ x, Law.Calls Qrom.all (Ops.keep _ K x) k) →
      Counted Qrom.all (Sum.elim Sum.isRight Qrom.all) j q d (h + n * (2 * max 2 F.nb * k))
        (((T.simulate True (p.via F.split)).via (Wits.answer fun s => Core.left (wit s))).via F.route))) ∧
  ∀ (F : Ciphered) x, Law.Calls Qrom.all (F.ops.keep F.faker x) (nv F.S F.R)
end Vrf.Vole
