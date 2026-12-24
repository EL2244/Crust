import MinRankToLPN.Reduction
import MinRankToLPN.Circuits
import Shared.Cryptography.Asymptotics

/-! # The reduction for real circuits, at one size and at the three levels of hardness -/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter Shared

/-- LPN with `k` unknowns is hard over every field of degree up to `k ^ b`, with up to `k ^ b` equations, however it is written in bits. -/
def AllFieldsAreHard (𝒞 : Circuits) (b : ℕ) (π : ℝ) (k S : ℕ) (ε : ℝ) : Prop :=
  ∀ K : BinaryField, K.degree ≤ k ^ b → ∀ D ≤ k ^ b, ∀ (X : Type) [AddCommGroup X] [Bits X] [LinearBits X] [Finite X]
    (write : (Fin D → Fin k → K) × (Fin D → K) ≃+ X), 𝒞.LooksUniform ((fieldLPN K k D π).map write) S ε

/-- The length of an instance. -/
theorem len_instance {K : BinaryField} {k D : ℕ} {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] [Finite X]
    (write : (Fin D → Fin k → K) × (Fin D → K) ≃+ X) : len X = K.degree * D * (k + 1) := by
  have := Fintype.ofFinite X
  refine Nat.pow_right_injective le_rfl ?_
  simp only [← card_eq_two_pow_len, ← Fintype.card_congr write.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr K.bits.toEquiv, ZMod.card]
  ring

/-- **Support learning implies LPN.** The hardness falls to its fourth root, and loses a power of `k`. -/
theorem allFields_of_allShapes (𝒞 : Circuits) (b : ℕ) {π : ℝ} (pos : 0 < π) (lt : π < 1) :
    ∃ c, ∃ e > 0, ∃ C, ∀ᶠ k : ℕ in atTop, ∀ S > 0, Nat.log 2 S ^ C ≤ k →
      𝒞.AllShapesAreHard c e k (k ^ c * S ^ 4) (1 / (k ^ c * S ^ 4 : ℕ)) → AllFieldsAreHard 𝒞 b π k S (1 / S) := by
  have := isRegime 𝒞 (p := 4) le_rfl
  have := isRegime 𝒞 (p := 2) (by omega)
  have := isRegime 𝒞 (p := 1) (by omega)
  obtain ⟨a, ha, reduction⟩ := fieldLPN_of_supportLearning (l := regime 𝒞 4) (l' := regime 𝒞 2) (squareRoot 𝒞 2) (squareRoot 𝒞 1)
    (supportLearningIsHard 𝒞) (2 * b) pos lt
  obtain ⟨c, reduction, hc⟩ := ((reduction (a * (2 * b) + a * (2 * b) + (2 * a + 1) + 3)).and (eventually_ge_atTop 10)).exists
  obtain ⟨e, he, C, standing⟩ := exists_standing 𝒞 c ha
  refine ⟨c, e, he, C, standing.mono fun k standing S hS rare shapes K hK D hD X _ _ _ _ write => ?_⟩
  obtain ⟨q, standing, below, above⟩ := standing S hS rare shapes
  have large : 10 ≤ q := hc.trans standing.large
  have range : k ^ b ≤ q ^ (a * (2 * b)) := (Nat.pow_le_pow_left above b).trans_eq (by ring)
  have short : len X ≤ q ^ (a * (2 * b) + a * (2 * b) + (2 * a + 1)) := by
    rw [len_instance write, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hK.trans range) (hD.trans range)) (above.trans_lt (Nat.pow_lt_pow_succ (by omega)))
  refine indist_of_near hS large short fun 𝒟 costs => ?_
  have near := reduction ⟨𝒟, q, 1 / S⟩ S standing costs ((standing.inv_le (Nat.zero_le _) le_rfl).trans (by simp))
    K (hK.trans range) k below D (hD.trans range)
  exact (near.map write ((AffineIn.refl _).additive write (map_add write))).congr rfl (law_bijective write.bijective)

theorem monotonic_allFields (𝒞 : Circuits) (b : ℕ) (π : ℝ) : Monotonic (AllFieldsAreHard 𝒞 b π) :=
  fun _ _ _ _ _ h hS hε K hK D hD X _ _ _ _ write => Circuits.Indist.mono (h K hK D hD X write) hS hε

/-- No level of hardness notices this loss. -/
theorem allFields_at_level {𝒞 : Circuits} {L : Level} [L.IsStandard] (hard : ∀ C e, 0 < e → L (𝒞.AllShapesAreHard C e)) (b : ℕ)
    {π : ℝ} (pos : 0 < π) (lt : π < 1) : L (AllFieldsAreHard 𝒞 b π) := by
  obtain ⟨c, e, he, C, reduction⟩ := allFields_of_allShapes 𝒞 b pos lt
  have shapes := 𝒞.monotonic_allShapesAreHard c e
  have rare : Monotonic fun k S _ => Nat.log 2 S ^ C ≤ k := fun _ _ _ _ _ h hS _ =>
    (Nat.pow_le_pow_left (Nat.log_mono_right hS) C).trans h
  have both := Level.and (hard c e he)
    (Level.of_subexponential (Subexponentially.intro C (.of_forall fun k m h => by rwa [Nat.log_pow one_lt_two])) rare) shapes rare
  refine Level.of_reduces both (.intro (shapes.and rare) (monotonic_allFields 𝒞 b π) (c + 4) ?_)
  filter_upwards [reduction, eventually_gt_atTop 0] with k reduction large S hS h
  have size : k ^ c * S ^ 4 ≤ S ^ (c + 4) := by rw [pow_add]; gcongr
  have pos : 0 < S := large.trans_le hS
  exact reduction S pos (rare (ε := 0) h.2 (Nat.le_self_pow (by omega) S) le_rfl)
    (shapes h.1 size (by rw [← Nat.cast_pow]; exact one_div_natCast_le (by positivity) size))

end MinRankToLPN
