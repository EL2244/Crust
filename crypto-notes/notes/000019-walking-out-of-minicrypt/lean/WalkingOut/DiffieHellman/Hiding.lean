import WalkingOut.Definitions.Pairs
import Shared.Cryptography.Indist

/-!
# Decisional Diffie–Hellman says that a mask hides a pair

Map a challenge `(z₁, z₂, z₃)` to the two pairs `(xt, z₁t)` and `(z₂, z₃)`, with `t` uniform. The challenge
`(xg, xh, xgh)` gives a uniform pair and a masked copy of it, and the challenge `(xg, xh, xr)` gives four independent
points.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped RightActions
variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] (x : X) {D L S action : ℕ} {ε : ℝ}

/-- The two pairs that the reduction makes from the challenge `z`. -/
def pairsOfChallenge (t : G) (z : X × X × X) : (X × X) × X × X := ((x <• t, z.1 <• t), z.2)

variable [Finite G]

variable (G) in
/-- A uniform pair and a masked copy of it. -/
def maskedPairs : Law ((X × X) × X × X) :=
  law fun ((g, g', h) : G × G × G) => ((x <• g, x <• g'), (x <• g <• h, x <• g' <• h))

variable (G) in
/-- Two independent uniform pairs. -/
def unrelatedPairs : Law ((X × X) × X × X) :=
  law fun ((g, g', r, r') : G × G × G × G) => ((x <• g, x <• g'), (x <• r, x <• r'))

/-- The challenge `(xg, xh, xgh)` gives the uniform pair `(xt, xgt)` and its image under the uniform mask `t⁻¹ h`. -/
theorem real_challenge : maskedPairs G x = (unif G).bind fun t =>
    (law fun ((g, h) : G × G) => (x <• g, x <• h, x <• (g * h))).map (pairsOfChallenge x t) := by
  rw [maskedPairs, law_prod]
  refine (unif G).bind_congr fun t => ?_
  rw [← law_equiv ((Equiv.mulRight t).prodCongr (.mulLeft t⁻¹)), law_map]
  exact law_congr fun (g, h) => by simp [pairsOfChallenge, mul_smul]

/-- The challenge `(xg, xh, xr)` gives two independent pairs. -/
theorem random_challenge : unrelatedPairs G x = (unif G).bind fun t =>
    (law fun ((g, h, r) : G × G × G) => (x <• g, x <• h, x <• r)).map (pairsOfChallenge x t) := by
  rw [unrelatedPairs, law_prod]
  refine (unif G).bind_congr fun t => ?_
  rw [← law_equiv ((Equiv.mulRight t).prodCongr (.refl (G × G))), law_map]
  exact law_congr fun (g, h, r) => by simp [pairsOfChallenge, mul_smul]

variable {x} [Bits X]

/-- **A mask hides a pair.** The reduction acts on one point. -/
theorem mask_hides_pair (acts : ∀ g : G, HasCirc (fun y : X => y <• g) action) (ddh : DDH G x (S + action) ε) :
    maskedPairs G x ≈[S, ε] unrelatedPairs G x := by
  have reduction (t : G) : HasCirc (pairsOfChallenge x t) (0 + action + 0) :=
    ((IsProj.const (x <• t)).hasCirc.prodMk ((acts t).comp_proj IsProj.id.fst)).prodMk IsProj.id.snd.hasCirc
  rw [real_challenge, random_challenge]
  exact .bind _ fun t => Indist.map ddh (reduction t) (by omega)

omit [Bits X] in
/-- A uniform mask on pairs is `(h, h)` for a uniform `h`. -/
theorem Descent.unif_masks [DecidableEq X] (R : Descent G D) :
    unif (R.onPairs L x).H = law fun h : G => ⟨(h, h), rfl⟩ :=
  (law_bijective ⟨fun _ _ e => congrArg (·.val.1) e, fun h => ⟨h.val.1, Subtype.ext (Prod.ext rfl h.property)⟩⟩).symm

/-- **So the staircase on pairs is hiding.** -/
theorem hiding_of_ddh [DecidableEq X] (R : Descent G D) (acts : ∀ g : G, HasCirc (fun y : X => y <• g) action)
    (ddh : DDH G x (S + action) ε) : (R.onPairs L x).Hiding S ε := by
  have on_both (g : G × G) : (R.onPairs L x).x <• g = (x <• g.1, x <• g.2) := rfl
  unfold Staircase.Hiding
  convert mask_hides_pair acts ddh using 1 <;> ext φ
  · simp only [maskedPairs, ex_law, ex_unif_pair, R.unif_masks, on_both, Prod.mk_mul_mk, op_smul_mul]
  · simp only [unrelatedPairs, ex_law, ex_unif_pair, on_both]

end WalkingOut
