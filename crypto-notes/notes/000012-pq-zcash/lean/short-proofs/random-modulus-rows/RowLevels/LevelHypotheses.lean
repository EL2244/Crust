import RowLevels.HonestTables
import RowLevels.InnerLevelCertificate
/-! The levels meet the hypotheses. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests

theorem fields_exist : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F),
    Fintype.card B = 2 ^ 32 ∧ Fintype.card F = 2 ^ 128 := by
  have := Fintype.ofFinite (GaloisField 2 32)
  have := Fintype.ofFinite (FiniteField.Extension (GaloisField 2 32) 2 4)
  have h : Nat.card (GaloisField 2 32) = 2 ^ 32 := GaloisField.card 2 32 (by omega)
  refine ⟨GaloisField 2 32, FiniteField.Extension (GaloisField 2 32) 2 4, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, by rw [← Nat.card_eq_fintype_card, h], ?_⟩
  rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, h, ← pow_mul]

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

theorem row_applies {x : LRow} (hx : x ∈ levels) (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) :
    (∃ Dom : Finset B, #Dom = x.ℓ) ∧ 2 ^ x.ν * x.H < x.ℓ ∧ ∀ Dom : Finset B, 2 ^ x.ν * x.H < #Dom →
    ∃ l : Lvl B F, l.c.Dom = Dom ∧ l.ν = x.ν ∧ l.H = x.H ∧ l.τ' = x.τ' ∧ l.c.k = 2 ^ x.ν * x.H ∧ l.μ = 2 ^ x.ν ∧
      l.e = 9 ∧ finrank B F = 4 ∧ 2 ^ 128 - 2 ^ 64 ≤ #l.Z ∧ l.c.Kills (id : l.c.Pts 7 (3 + 1) → _) x.κ ∧
      (∀ (i₁ i₂ : Fin l.c.ν) (y : Fin 10 → F), y.Injective →
        l.c.Kills (l.c.coded i₁ i₂ y : l.c.Pts 10 (3 + 1) → _) x.κ) ∧
      Cond (Fintype.card B) (Fintype.card F) (finrank B F) x.ℓ l.c.k l.μ l.e (3 + 1) x.As x.a x.j x.j₁ x.D := by
  have H := levels_hold x hx
  have h4 : finrank B F = 4 := Nat.pow_right_injective Fintype.one_lt_card
    ((Module.card_eq_pow_finrank (K := B) (V := F)).symm.trans (by simp only [hB, hF, ← pow_mul]))
  have h2 := H.fits.2.2.2.2.2
  refine ⟨(exists_subset_card_eq (s := univ) (by rw [card_univ, hB]; exact H.fits.2.1)).imp fun _ h => h.2, h2.2,
    fun Dom hD => ?_⟩
  obtain ⟨l, a1, a2, a3, a4, a5, a6, a7, a8⟩ := level_exists (F := F) Dom 9 x.τ' h2.1 hD H.fits.1 h4
  have hk : l.c.k = 2 ^ x.ν * x.H := by rw [l.hk, a3, a4]
  refine ⟨l, a1, a2, a4, a6, hk, a3, a5, h4, by rwa [hB, hF, ← pow_mul] at a8, ?_, fun i₁ i₂ y hy => ?_, ?_⟩
  · rw [LRow.κ, ← a7, ← hF]; exact l.c.kills_uniform
  · rw [LRow.κ, ← a7, ← hF]; exact l.c.kills_coded i₁ i₂ hy
  · rw [hB, hF, h4, hk, a3, a5]; exact H.cond

theorem points_near {Ω : Type} [Fintype Ω] (draw : Ω → B) {p : ℝ} (h0 : 0 ≤ p)
    (hp : ∀ x, Pr (fun o => draw o = x) ≤ p) (t As : ℕ) (T : Finset B) (hT : #T < As) :
    Pr (fun q : Fin t → Ω => ∀ i, draw (q i) ∈ T) ≤ ((As - 1 : ℕ) * p) ^ t := by
  refine le_of_eq_of_le (Eq.trans (Pr_inst _ _ _) (Pr_pi fun (_ : Fin t) (o : Ω) => draw o ∈ T)) ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (Pr_nonneg _) ((Pr_mono fun o h => ⟨_, h, rfl⟩).trans
    ((Pr_union T (fun x o => draw o = x) fun x _ => hp x).trans ?_)) _
  gcongr
  omega
end BlockRowFolds.BlockRowProofs
