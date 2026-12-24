import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.PublicKeys.Encryption.RepresentationOnStrings
import Foundations.Bits.Blocks
import Foundations.Bits.Field
import Foundations.Bridge.Written
import Foundations.Circuit.Local
import Foundations.Circuit.MajoritySize
import Foundations.Math.Diagonal
import Foundations.Math.Fold
import Foundations.Math.Loss
import Foundations.Math.MvPolyFun
import Foundations.Math.Rank
import Foundations.Notions.EveryLength
import Foundations.PolyTime.Bits.Compare
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Calculus.Budget
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.Prob.Beside
import Foundations.Prob.Exceptional
import Foundations.Prob.Hash
import Foundations.Prob.Keeps
import Foundations.Prob.Plant
import Foundations.Prob.ShiftedCopies
import Foundations.Prob.Stream
import Foundations.Prob.Tree
import Foundations.Prob.Wrapped
import Foundations.Prob.XorLemma
import Foundations.Machines

/-! # Turing machines for a scheme

Suppose that all lengths of a polynomial-time family of schemes are given by one expression in the security parameter.
Then it is a scheme on strings whose three maps are computed by polynomial-time machines
(`UCca.exists_stringEncryption`), with the same correctness and security. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif

/-- A polynomial-time family whose lengths are all `P` is a polynomial-time scheme on strings. It is CCA-secure at `S`
whenever the family is. -/
theorem UCca.exists_stringEncryption {P : Crypto.LenExpr}
    {E : ∀ t, Cca.System (V (P.eval t)) (V (P.eval t)) (V (P.eval t)) F2 (V (P.eval t))} (h : UCca Coded.enc E) :
    ∃ E' : StringEncryption 1, (PolyTime E'.key ∧ PolyTime E'.enc ∧ PolyTime E'.dec) ∧
      ∀ t S : ℕ, (E t).Correct (1 / S) → (E t).Secure S (1 / S) → E'.CCAAt t S := by
  obtain ⟨hP, -, -, -, key, encrypt, decrypt⟩ := h
  -- Only the message has to be renamed, from a bit to a string of length one.
  let φ : F2 ≃ V 1 := (Equiv.funUnique (Fin 1) F2).symm
  have hφ : IsRenaming φ := ⟨IsProj.pi fun _ => .id, IsProj.apply _, by simp⟩
  refine ⟨Cca.onStrings E (fun _ => .refl _) (fun _ => .refl _) (fun _ => .refl _) (fun _ => φ) fun _ => .refl _,
    ⟨polyTime_of_ptime key, polyTime_of_ptime (la := (P.add (.const 1)).add P) ?_,
      polyTime_of_ptime (la := P.add P) (lb := .add (.const 1) (.const 1)) ?_⟩, fun t S correct secure =>
    ⟨Cca.onStrings_correct _ _ _ _ _ _ correct, Cca.onStrings_secure _ _ _ _ _ _ (.refl _) hφ (.refl _) secure⟩⟩
  · change PTime (ext Coded.enc fun t => V (P.eval t + 1 + P.eval t)) fun p =>
      (E p.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  · change PTime (ext Coded.enc fun t => V (P.eval t + P.eval t)) fun p => Fin.append
      (fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).1) fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).2
    ptime

/-- Polynomial time is preserved by a change of the index `φ` that takes polynomial time. -/
theorem UCca.pull {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {ω k r c : α → ℕ}
    {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))} (h : UCca e E) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : UCca e' fun a => E (φ a) :=
  ⟨h.secret.pull φ hφ, h.key_len.pull φ hφ, h.coins.pull φ hφ, h.text.pull φ hφ, h.key.pull _ (hφ.ext_map _),
    h.enc.pull _ (hφ.ext_map _), h.dec.pull _ (hφ.ext_map _)⟩

end Pke.IndependentFactors
