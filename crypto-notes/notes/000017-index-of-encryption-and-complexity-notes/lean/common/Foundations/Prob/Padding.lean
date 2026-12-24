import Mathlib
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Part

/-! Uniform strings under truncation, padding with fresh coins, and interpretation as elements of a space. -/

noncomputable section

namespace Pke

variable {c k P : ℕ}

theorem isPart_overwrite (h : k ≤ P) : IsPart (resize P k) fun r κ => overwrite κ r :=
  ⟨fun r κ => resize_overwrite h κ r, overwrite_resize, fun _ _ _ => funext fun j => by
    unfold overwrite
    split_ifs <;> rfl⟩

/-- The strings obtained from the two halves of the coins are uniform and independent. -/
theorem law_halves (h : c ≤ P) : (law fun ω : V (P + P) => (right ω, resize P c (left ω))) = unif (V P × V c) :=
  law_of_surjective (AddMonoidHom.mk' (fun ω : V (P + P) => (right ω, resize P c (left ω)))
      fun ω ω' => Prod.ext rfl ((resize P c).map_add (left ω) (left ω')))
    fun q => ⟨Fin.append (resize c P q.2) q.1, by simp [resize_resize h]⟩

/-- The same statement in the presence of another independent sample, with the second half sampled first. -/
theorem law_halves_prod {Z W : Type} [Finite Z] [Nonempty Z] (h : c ≤ P) (Φ : V P → V c × Z → W) :
    (law fun p : V (P + P) × Z => Φ (right p.1) (resize P c (left p.1), p.2)) = (unif (V P)).bind fun r => law (Φ r) :=
  have coins : (law fun q : V (P + P) × Z => (right q.1, resize P c (left q.1), q.2)) = unif (V P × V c × Z) :=
    (law_comp (law_pair_unif (law_halves h) fun _ => law_id) (Equiv.prodAssoc _ _ _)).trans
      (law_bijective (Equiv.prodAssoc _ _ _).bijective)
  (law_comp coins fun q => Φ q.1 q.2).trans (law_prod _)

theorem law_ofBits {R I : Type} [Bits R] [AddCommGroup R] [LinearBits R] [Finite R] [Finite I] {e : Idx R → I}
    (he : Function.Injective e) : law (ofBits R e) = unif R :=
  (law_comp (law_restrict he) (bitsEquiv R).symm).trans (law_bijective (bitsEquiv R).symm.bijective)

end Pke
