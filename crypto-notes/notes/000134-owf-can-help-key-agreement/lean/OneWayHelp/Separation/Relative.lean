import OneWayHelp.Machines.Random

/-! # Security relative to different oracles, and security of a pair -/

noncomputable section
namespace OneWayHelp.Primitive.SecureRelativeTo
open Complexity Cryptography

variable {Ω Ω' : Type} [Oracle Ω] [Oracle Ω'] {P Q : Primitive} {O : Ω} {x : P.Candidate} {y : Q.Candidate}

/-- An oracle that the adversary could compute for itself does not help it. -/
theorem computed (h : P.SecureRelativeTo O x) (short : ShortAnswers Ω fun r => r)
    (presentable : Presentable P.Adversary) {F : Ω → Ω'}
    (hF : Offers (fun p : Ω × ℕ => enc p.2) (fun p => F p.1) fun p => ask p.1) :
    P.SecureRelativeTo (F O) x := fun A hA =>
  h (fun O => A (F O)) (short.blackBoxPPT presentable (hA.offersRandom (i := Prod.snd) hF PTree.self))

/-- A pair is secure if both components are. -/
theorem joint (hx : P.SecureRelativeTo O x) (hy : Q.SecureRelativeTo O y) (short : ShortAnswers Ω fun r => r)
    (hP : Presentable P.Adversary) (hQ : Presentable Q.Adversary) :
    (P.joint Q).SecureRelativeTo O (x, y) := fun A hA d =>
  have both := hA.offersRandom (i := Prod.snd) (short.offers (fun p : Ω × ℕ => enc p.2) Prod.fst) PTree.self
  not_or.2 ⟨hx (fun O n => (A O n).map Prod.fst) (short.blackBoxPPT hP both.fst) d,
    hy (fun O n => (A O n).map Prod.snd) (short.blackBoxPPT hQ both.snd) d⟩

end OneWayHelp.Primitive.SecureRelativeTo
