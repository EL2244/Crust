import ManyRounds.Cipher.LookUniform

/-! # A bit of the ciphertext is somewhat hard to predict -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {Key X : Type} [Finite Key] [Nonempty Key] [Fintype X] [AddCommGroup X] [Bits X] {M q Z : ℕ}

/-- The chance that P, given M random examples of f, errs on a fresh input. -/
def predictionError (P : ((Fin M → X) × (Fin M → F2)) × X → F2) (f : X → F2) : ℝ :=
  (unif ((Fin M → X) × X)).pr fun x => P ((x.1, fun i => f (x.1 i)), x.2) ≠ f x.2

/-- If the cipher is secure, then a predictor that has seen M pairs often errs on a new plaintext. -/
theorem PairsLookUniform.mispredicts [LinearBits X] {E : Key → X → X} (secure : PairsLookUniform E q (Z + 1)) (enough : M + 1 ≤ q)
    (birthday : 200 * (M + 1) ^ 2 ≤ Fintype.card X) (o : Idx X) {P : ((Fin M → X) × (Fin M → F2)) × X → F2}
    (small : HasCirc P Z) : 3 / 20 ≤ (unif Key).ex fun key => predictionError P fun x => bit o (E key x) := by
  -- The test predicts one pair from the others, and accepts if it is wrong.
  let wrong (z : Option (Fin M) → X × X) : F2 :=
    P ((fun i => (z (some i)).1, fun i => bit o (z (some i)).2), (z none).1) + bit o (z none).2
  have close := secure.pseudorandom (Option (Fin M)) (by simpa using enough) (by simpa using birthday) wrong
    (HasCirc.op (· + ·) (small.comp_proj (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))
  -- On uniform pairs it accepts half of the time, since we can flip the last ciphertext.
  have ideal : ((unif _).pr fun z => wrong z = 1) = (unif _).pr fun z => ¬wrong z = 1 := by
    obtain ⟨δ, ones⟩ := LinearBits.surj (α := X) fun _ => 1
    have one : bit o δ = 1 := congrFun ones o
    have flips (z) : wrong (z + fun i : Option (Fin M) => (0, i.elim δ fun _ => 0)) = wrong z + 1 := by
      simp [wrong, LinearBits.bit_add, one, add_assoc]
    conv => lhs; rw [← law_add_right fun i : Option (Fin M) => ((0, i.elim δ fun _ => 0) : X × X), pr_law]
    simp only [flips, F2.add_one_eq_one_iff]
  have split : (law fun x : Option (Fin M) → X => (fun i => x (some i), x none)) = unif ((Fin M → X) × X) :=
    law_bijective ((Equiv.piOptionEquivProd (β := fun _ => X)).trans (.prodComm ..)).bijective
  have real : ((law fun (ω : Key × (Option (Fin M) → X)) i => (ω.2 i, E ω.1 (ω.2 i))).pr fun z => wrong z = 1) =
      (unif Key).ex fun key => predictionError P fun x => bit o (E key x) := by
    rw [pr_law, pr_unif_prod]
    simp only [predictionError, ← split, pr_law, wrong, F2.add_eq_one_iff]
  rw [Law.pr_not] at ideal
  linarith [(abs_sub_le_iff.1 close).2]

end ManyRounds
