import Vrf.Symmetric.Rows.Proof.Rows
/-! # The premises on the sets can be met -/
noncomputable section
namespace Vrf.Symmetric.Rows.Witness
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding beside right

theorem basis_exists (K : Type) [Field K] [Algebra F2 K] [Fintype K] (h : card K = 2 ^ 128) : Nonempty (Blk ≃ₗ[F2] K) :=
  ⟨.ofFinrankEq _ _ (by
    have := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [h, ZMod.card] at this
    rw [← Nat.pow_right_injective le_rfl this]; simp)⟩
/-- Each pair (τ, b) of the tables has a basis for its field, and orders for AES trees that are one to one. -/
theorem sets_exist : ∀ s ∈ pairs, Nonempty (Blk ≃ₗ[F2] (Crt.even s.1 s.2).K) ∧
    ∀ c, ∃ u : Setting, u.G = Crt.even s.1 s.2 ∧ u.b = s.2 ∧ u.c = 8 * c ∧ u.Wired ∧ Finite u.Lane := by
  intro s hs
  refine ⟨basis_exists _ Math.Gf.card, fun c => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Crt.even s.1 s.2 := ⟨_, rfl⟩
  have v := even hs hG
  have sp : Nat.card G.Spare = 128 - s.2 := by rw [hG]; exact (Nat.card_fin _).trans (congrArg (128 - ·) (fits_pairs s hs).2.1)
  have h : card G.K = 2 ^ 128 ∧ card G.E = 312 ∧ card G.Spare = 128 - s.2 := by
    simp only [← Nat.card_eq_fintype_card]; exact ⟨v.field, v.products, sp⟩
  have := v.range
  exact ⟨⟨G, s.2, 8 * c, _, (basis_exists _ h.1).some, fun e => equivFinOfCardEq h.2.1 e,
    fun e => (equivFinOfCardEq h.2.2 e).castLE (by omega), fun x _ => x⟩, hG, rfl, rfl,
    ⟨fun _ _ e => (equivFinOfCardEq h.2.1).injective (Fin.ext e), fun e => (Fin.is_lt _).trans (by norm_num),
    fun _ _ e => (equivFinOfCardEq h.2.2).injective (Fin.ext (congrArg Fin.val e :)), fun _ _ e => congrFun e 0⟩, inferInstance⟩
end Vrf.Symmetric.Rows.Witness
