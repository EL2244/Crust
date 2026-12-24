import BlockCiphers.SumsOfProducts.BilinearMasks.ExplicitBilinearMask
import BlockCiphers.SumsOfProducts.BilinearMasks.ParametersOfBilinearMask
import BlockCiphers.SumsOfProducts.NormalForm.RefereeLemmaAtScale
import Foundations.PolyTime.Bits.Affine
import Foundations.PolyTime.Search.Numbering

/-! For large `τ` and strings of length at most `lam ≤ τ ^ A`, a bilinear mask at scale `τ` with `lam * τ` output
bits is computable in polynomial time (`exists_mask`). Two such masks at scale `γ` give a referee game with `γ ^ 4`
players (`exists_hasReferees`). -/

open scoped Classical

section
noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- At scale `τ`, for strings of length at most `lam ≤ τ ^ A` there is a mask serving monomials of
degree `τ`; its length may be `lam * τ` bits or larger. -/
theorem exists_mask (A : ℕ) : ∃ τ₀ : ℕ, ∀ ⦃α : Type u⦄ ⦃e : α → Unif.Tree⦄ ⦃I J L : α → Type⦄ [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (L a)] [∀ a, Fintype (L a)]
    ⦃τ lam : α → ℕ⦄, Listed e I → Listed e J → Listed e L → PTime e lam →
    (∀ a, τ₀ ≤ τ a ∧ 1 ≤ lam a ∧ lam a ≤ τ a ^ A ∧ Fintype.card (I a) ≤ lam a ∧ Fintype.card (J a) ≤ lam a ∧
      lam a * τ a ≤ Fintype.card (L a)) →
    ∃ B : ∀ a, I a → J a → L a → F2, PTime e B ∧ ∀ a, IsMask (τ a) (bilinOf (B a)) := by
  obtain ⟨n, o, τ₀, ho, params⟩ := exists_mask_params A
  refine ⟨τ₀, fun α e I J L _ _ _ _ _ _ τ lam hI hJ hL hlam H => ?_⟩
  choose large pos le card_I card_J card_L using H
  obtain ⟨k, hk, least⟩ : ∃ k : α → ℕ, PTime e k ∧ ∀ a, k a = Nat.clog (2 ^ n) (lam a) := ⟨_, by ptime, fun _ => rfl⟩
  choose cover length degree using fun a => params _ (large a) _ (pos a) (le a) _ (least a)
  have cube {ν : ℕ} (hν : ν ≤ 2 * 2 ^ n) : Listed e fun a => Fin (k a) → Fin ν :=
    .pi (.fin hk) (.const _) <| (PTime.fintypeCard hL).pbound.of_le fun a => by
      simpa [Nat.card_fun] using (Nat.pow_le_pow_left hν _).trans
        ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans ((length a).trans (card_L a)))
  have small := cube (ν := 2 ^ n) (by omega)
  obtain ⟨x, hx⟩ := hI.exists_embedding small fun a => by simpa [Nat.card_fun] using (card_I a).trans (cover a)
  obtain ⟨y, hy⟩ := hJ.exists_embedding small fun a => by simpa [Nat.card_fun] using (card_J a).trans (cover a)
  have pairs : Listed e fun a => Sparse (Fin (k a)) (2 ^ n) ((2 * 2 ^ n - 2) * o * 2 * o) ×
      (Fin (k a) → Fin (2 * 2 ^ n)) := .prod (by ptime) (cube le_rfl)
  obtain ⟨f, hf⟩ := pairs.exists_embedding hL fun a => by
    simpa [Nat.card_fun] using (Nat.mul_le_mul_right _ (by simpa using card_sparse_le (σ := Fin (k a)) _ _)).trans
      ((length a).trans (card_L a))
  refine ⟨_, .lam hI (.lam (hJ.pull _ ptree_ext) (.extend (by ptime) (fun p => (f p.1.1).injective) ?_ (by ptime))),
    fun a => ((isMask_maskCoeff ho (x a).injective (y a).injective).mono (degree a)).extend (f a).injective⟩
  unfold maskCoeff
  ptime
  exact (PBound.const (2 ^ 2 ^ n)).two_pow_of_le fun _ => Fin.is_le'

end Pke.UNormalForm
end
end

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u v

/-- There are computed referee masks for length `lam`, with `k` players and loss `τ`. -/
def HasReferees {α : Type u} (e : α → Unif.Tree) (k τ lam : α → ℕ) : Prop :=
  ∃ L : α → ℕ, PTime e L ∧ (∀ a, L a ≤ lam a * τ a) ∧
    ∃ (B : ∀ a, Fin (lam a) → Fin (k a) × Fin (lam a) → Fin (L a) → F2)
      (B' : ∀ a, Fin (lam a) → Fin (lam a) ⊕ Fin (L a) → Fin (lam a * τ a) → F2),
      PTime e B ∧ PTime e B' ∧ ∀ a, IsReferee (bilinOf (B a)) (bilinOf (B' a))

theorem HasReferees.pull {α : Type u} {α' : Type v} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {k τ lam : α → ℕ}
    (h : HasReferees e k τ lam) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    HasReferees e' (fun a => k (φ a)) (fun a => τ (φ a)) fun a => lam (φ a) :=
  let ⟨_, hL, le, _, _, hB, hB', good⟩ := h
  ⟨_, hL.pull φ hφ, fun a => le (φ a), _, _, hB.pull φ hφ, hB'.pull φ hφ, fun a => good (φ a)⟩

/-- Masks at scale `γ`, roughly the seventh root of `τ`, with `γ ^ 4` players. -/
theorem exists_hasReferees (A : ℕ) : ∃ γ₀ : ℕ, ∀ ⦃α : Type u⦄ ⦃e : α → Unif.Tree⦄ ⦃γ τ lam : α → ℕ⦄,
    PTime e γ → PTime e τ → PTime e lam →
    (∀ a, γ₀ ≤ γ a ∧ γ a ^ 7 ≤ τ a ∧ τ a ≤ γ a ^ (2 * 7) ∧ 1 ≤ lam a ∧ lam a ≤ τ a ^ A) →
    HasReferees e (fun a => γ a ^ 4) τ lam := by
  obtain ⟨γ₁, mask⟩ := exists_mask.{u} (14 * A + 6)
  obtain ⟨γ₂, referee⟩ := exists_isReferee_of_isMask (14 * A + 6)
  refine ⟨γ₁ + γ₂ + 2, fun α e γ τ lam hγ hτ hlam H => ?_⟩
  choose large low up pos le using H
  have two (a) : 2 ≤ γ a := Nat.le_of_add_left_le (large a)
  have hpow (a) {i j : ℕ} (h : i ≤ j) : γ a ^ i ≤ γ a ^ j := Nat.pow_le_pow_right (by have := two a; omega) h
  have hlen (a) {i : ℕ} (hi : i ≤ 6) : lam a * γ a ^ i ≤ γ a ^ (14 * A + 6) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((le a).trans (pow_le_pow_mul (up a) A)) (hpow a hi)
  have hI (a i) : lam a ≤ lam a * γ a ^ i := Nat.le_mul_of_pos_right _ (hpow a i.zero_le)
  have hJ (a) : Fintype.card (Fin (γ a ^ 4) × Fin (lam a)) ≤ lam a * γ a ^ 4 := by simp [mul_comm]
  have hJ' (a) : Fintype.card (Fin (lam a) ⊕ Fin (lam a * γ a ^ 4 * γ a)) ≤ lam a * γ a ^ 6 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, mul_assoc, ← pow_succ]
    calc _ ≤ lam a * γ a ^ 5 + lam a * γ a ^ 5 := Nat.add_le_add_right (hI a 5) _
      _ = lam a * γ a ^ 5 * 2 := by ring
      _ ≤ lam a * γ a ^ 5 * γ a := Nat.mul_le_mul_left _ (two a)
      _ = lam a * γ a ^ 6 := by ring
  have hL (a) {i : ℕ} (hi : i ≤ 6) : lam a * γ a ^ i * γ a ≤ lam a * τ a := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ ((hpow a (by omega)).trans (low a))
  obtain ⟨B, eB, hB⟩ := mask (I := fun a => Fin (lam a)) (J := fun a => Fin (γ a ^ 4) × Fin (lam a))
    (L := fun a => Fin (lam a * γ a ^ 4 * γ a)) (τ := γ) (lam := fun a => lam a * γ a ^ 4) (e := e) (by ptime)
    (by ptime) (by ptime) (by ptime) fun a => ⟨by have := large a; omega, (pos a).trans (hI a 4),
      hlen a (by omega), (Fintype.card_fin _).trans_le (hI a 4), hJ a, (Fintype.card_fin _).ge⟩
  obtain ⟨B', eB', hB'⟩ := mask (I := fun a => Fin (lam a))
    (J := fun a => Fin (lam a) ⊕ Fin (lam a * γ a ^ 4 * γ a)) (L := fun a => Fin (lam a * τ a)) (τ := γ)
    (lam := fun a => lam a * γ a ^ 6) (e := e) (by ptime) (by ptime) (by ptime) (by ptime) fun a =>
      ⟨by have := large a; omega, (pos a).trans (hI a 6), hlen a le_rfl, (Fintype.card_fin _).trans_le (hI a 6),
        hJ' a, (hL a le_rfl).trans_eq (Fintype.card_fin _).symm⟩
  exact ⟨_, by ptime, fun a => hL a (by omega), B, B', eB, eB', fun a => referee _ (by have := large a; omega)
    (hB a) (hB' a) ((hJ a).trans (hlen a (by omega))) ((hJ' a).trans (hlen a le_rfl))⟩

end Pke.UNormalForm
