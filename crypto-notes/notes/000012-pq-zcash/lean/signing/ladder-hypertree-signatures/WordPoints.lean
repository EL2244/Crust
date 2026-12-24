import MainSet
import BlakeMatrices.Field
open TowerField
namespace CodedHypertree
open SkipHypertree (Dg)

/-- The points of the reference code. A 64-bit word is the element of GF(2)[X]/(X⁶⁴+X⁴+X³+X+1) whose coefficients
are its bits, and the integer i is the word i. -/
noncomputable def wordPoints : Fin 20 ↪ KK :=
  ⟨fun i => iK (.ofNat 64 i), fun i j h =>
    (by decide : ∀ i j : Fin 20, BitVec.ofNat 64 i = BitVec.ofNat 64 j → i = j) i j (iK_inj h)⟩

lemma card_KK : Nat.card KK = 2 ^ 64 := by
  let b := AdjoinRoot.powerBasis fK_monic.ne_zero
  haveI : Fintype KK := Module.fintypeOfFintype b.basis
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), b.finrank, AdjoinRoot.powerBasis_dim, fK_deg,
    ZMod.card]

/-- The words are the 2^64 elements of the field, with exclusive or and kmul as sum and product, and the code's
constant INV6 as the inverse of the word 6. At the words 0 to 19 the main set meets the hypotheses, its node e has
the point e and its block p the point 16 + p. -/
theorem main_words {X E : Type} (H : Nd 75 → X → (Dg → Fin 2 → KK) → Bits × E) (lab c0 z) :
    Nat.card KK = 2 ^ 64 ∧ Function.Bijective iK ∧
    (∀ a b, iK (a ^^^ b) = iK a + iK b ∧ iK (kmul a b) = iK a * iK b) ∧ kmul 0x7ffffffffffffffb#64 6#64 = 1#64 ∧
    Shape (mainSet wordPoints H lab c0 z) ∧
    (∀ e < 16, (mainSet wordPoints H lab c0 z).al (pos e) = iK (.ofNat 64 e)) ∧
    ∀ p < 4, (mainSet wordPoints H lab c0 z).be p = iK (.ofNat 64 (16 + p)) := by
  have w : ∀ i < 20, pt wordPoints i = iK (.ofNat 64 i) := fun i h => by
    simp only [pt, Nat.mod_eq_of_lt h]; rfl
  haveI : Finite KK := Nat.finite_of_card_ne_zero (by rw [card_KK]; decide)
  refine ⟨card_KK, (Nat.bijective_iff_injective_and_card _).2 ⟨iK_inj, ?_⟩, fun a b => ⟨iK_xor a b, iK_mul a b⟩,
    by decide +kernel, main_shape _ H lab c0 z, fun e h => ?_, fun p h => w _ (by omega)⟩
  · rw [card_KK, Nat.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ : K ≃ Fin (2 ^ 64)), Nat.card_fin]
  · rw [al_pos]; exact w _ (by omega)

#print axioms main_words
end CodedHypertree
