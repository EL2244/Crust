import EKEM.Definitions.KEM
import EKEM.Background.Parameters

/-! # The random choices of the scheme, and when they succeed -/

noncomputable section
namespace EKEM
open Finset

/-- A uniform matrix among those that `expand` can give. -/
def uniformMatrix : Law (Matrix (Fin R) (Fin R) F) := (unif (Matrix (Fin R) (Fin R) F)).cond Admissible

/-- A uniform half of the positions. -/
def uniformHalf : Law (Finset (Fin n)) := (unif (Finset (Fin n))).cond (#· = half)

/-- With the matrix `T`, the mask `g` and the halves `J` and `I`, neither key generation nor encryption aborts, whatever
the pad and the message, and their results satisfy `P`. -/
def Completes (T : Matrix (Fin R) (Fin R) F) (g : Mask n) (J I : Finset (Fin n))
    (P : SecretKey → Message → Spaces → Prop) : Prop :=
  ∀ seed t K, seed.length = 512 → ∃ sk S, makeKey seed (graph T t) g = some sk ∧
    makeSpaces (graph T t) (graph sk.pk.T sk.pk.t) J I K = some S ∧ P sk K S

/-- Something aborts, for some pad and message. -/
def Aborts (T : Matrix (Fin R) (Fin R) F) (g : Mask n) (J I : Finset (Fin n)) : Prop :=
  ¬ Completes T g J I fun _ _ _ => True

/-- The event `Fail` of Proposition 10.3: for some pad and message, something aborts or the message is no candidate. -/
def Fails (T : Matrix (Fin R) (Fin R) F) (g : Mask n) (J I : Finset (Fin n)) : Prop :=
  ¬ Completes T g J I fun sk K S => K ∈ S.candidates sk.a

end EKEM
