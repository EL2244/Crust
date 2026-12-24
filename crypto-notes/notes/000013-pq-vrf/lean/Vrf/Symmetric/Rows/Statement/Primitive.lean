import Vrf.Symmetric.Rows.Statement.Games
import Vrf.Symmetric.Keys.Statement.Calls
import Vrf.Symmetric.Statement.Secrecy
/-! # Keys that a cipher or a permutation binds (designs/d-symmetric/proofs.md, section 4)

The game of naming a public key with two openings, with the primitive as an oracle. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Qrom Aes
open Quantum (Tabled)
variable {G Z Y U P D K : Type} {RG : G → Type} {V : Z → Type} {T : Y → Type}

/-- The primitive u is drawn, and p calls it through the table t u. The chance that a listed key has two openings under u. -/
def twoKeys (μ : PMF U) (t : U → (y : Y) → T y) (read : P → Prog G RG D) (opens : U → P → D → K → Prop) (E : Env _ (Two RG V))
    (p : Prog ((G ⊕ Z) ⊕ Y) (Two (Two RG V) T) (List P)) : ℝ := E.Pr do
  let u ← sample μ; let l ← p.via fun | .inl c => call c | .inr y => pure (t u y)
  anyOf l fun pk => (fun d => Keys.Twice (opens u pk d)) <$> left (read pk)
/-- At a fixed primitive the game bounds the term that uniqueness leaves, for an owner that computes what p asks of the primitive. -/
def AtPrimitive : Prop := ∀ (G Z Y W O P : Type) (RG : G → Type) (V : Z → Type) (T : Y → Type) ℓ (R : Row RG ℓ) (offset : R.Key → O)
  (wit : R.St → R.Key → W) rel (Γ : Nizk.System rel V P O) E (p : Prog _ (Two _ T) _) (t : (y : Y) → T y), Math.Steady E →
  (R.frame V offset wit).ambiguous Γ E (fun _ => p.via fun | .inl c => call c | .inr y => pure (t y)) ≤
    twoKeys (.pure ()) (fun _ => t) R.read (fun _ => R.opens) E (List.map (·.1) <$> p)

def sumOpens (E : Blk → Blk → Blk) (pk : Aes.PK) (c k : Blk) : Prop := E k c = pk.2.1 ∧ E k (c + one) = pk.2.2
def modeOpens (E : Blk → Blk → Blk) (pk : Aes.PK) (d : (Blk × Blk) × Blk × Blk) (k : Blk) : Prop :=
  E d.1.1 (k + d.1.2) + k = pk.2.1 ∧ E d.2.1 (k + d.2.2) + k = pk.2.2
open Ascon128 Ascon in
def shortOpens (P : Block → Block) (pk : Blk × Block) (d : Block) (k : Blk) : Prop := P (d + put 1 (key k)) + lin (put 3 (key k)) = pk.2
/-- The mark of the hashes of seeds and of the primitive. -/
def seeds {S X : Type} : ((S ⊕ X) ⊕ Z) ⊕ Y → Bool | .inl (.inl (.inl _)) | .inr _ => true | _ => false
/-- **The three keys bind for an ideal primitive,** against quantum owners that list m keys, beside any side world. With the primitives
themselves, the openings are those of the rows. -/
def IdealBinds : Prop := ∀ In : Type,
  (sumOpens (aes 128) = (aesSum In).opens ∧ modeOpens (aes 128) = (aesMode In).opens ∧ shortOpens Ascon.perm = (Ascon128.short In).opens) ∧
  ∀ (Z : Type) (V : Z → Type) (E : Env Z V) (j q d h m : ℕ), Tabled E all →
  (∀ p, Counted all Sum.isRight j q d h p → Leaves (·.length ≤ m) p →
    twoKeys (Keys.ciphers _ _) Keys.cipher (aesSum In).read (fun u => sumOpens fun k => u k) (beside (.random (sumLaw In)) E) p ≤
      work (j * q) d (h + 3 * m : ℕ) / 2 ^ 128) ∧
  (∀ p, Counted all seeds j q d h p →
    twoKeys (Keys.ciphers _ _) Keys.cipher (aesMode In).read (fun u => modeOpens fun k => u k) (beside (.random (modeLaw In)) E) (([·]) <$> p) ≤
      work (j * q) d (h + 4 : ℕ) * (44 / (2 ^ 128 - 1))) ∧
  ∀ p, Counted all Sum.isRight j q d h p → Leaves (·.length ≤ m) p →
    twoKeys (Keys.ciphers Unit _) (fun u => both (u ())) (Ascon128.short In).read (fun u => shortOpens (u ()))
      (beside (.random fun _ => unif _) E) p ≤ work (j * q) d (h + 3 * m : ℕ) / 2 ^ 190
/-- **The bounds of section 4,** for a classical owner that names one key after h calls. -/
def ClassicalBinds : Prop := ∀ (In Z : Type) (V : Z → Type) (E : Env Z V) (h : ℕ), Tabled E all → h < 2 ^ 128 - 1 →
  (∀ p, Law.Calls Sum.isRight p h →
    twoKeys (Keys.ciphers _ _) Keys.cipher (aesSum In).read (fun u => sumOpens fun k => u k) (beside (.random (sumLaw In)) E) (([·]) <$> p) ≤
      (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2) ∧
  (∀ p, Law.Calls seeds p h →
    twoKeys (Keys.ciphers _ _) Keys.cipher (aesMode In).read (fun u => modeOpens fun k => u k) (beside (.random (modeLaw In)) E) (([·]) <$> p) ≤
      (22 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 + (h + 1) / 2 ^ 128) ∧
  ∀ p, Law.Calls Sum.isRight p h →
    twoKeys (Keys.ciphers Unit _) (fun u => both (u ())) (Ascon128.short In).read (fun u => shortOpens (u ()))
      (beside (.random fun _ => unif _) E) (([·]) <$> p) ≤ (h ^ 2 / 2 + 2 ^ 128) / (2 ^ 320 - h)
end Vrf.Symmetric.Rows
