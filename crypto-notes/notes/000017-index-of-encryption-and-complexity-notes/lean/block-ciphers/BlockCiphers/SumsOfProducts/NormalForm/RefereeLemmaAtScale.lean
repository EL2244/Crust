import BlockCiphers.SumsOfProducts.NormalForm.DecoderIdentity
import BlockCiphers.SumsOfProducts.NormalForm.RefereeLemma
import ThreeXors.Pads.TwoPartDecomposition.BilinearMasks
import Foundations.Math.Roots

/-! For large `γ`, masks at scale `γ` give the referee lemma for `γ ^ 4` players and strings of at most `γ ^ A` bits
(`exists_isReferee_of_isMask`). The parameters of the forehead lemma at scale `t` are chosen as powers of a root of
`t` (`exists_foreheadScale`). -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

open Finset

variable {I J L : Type} [Finite J] {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)}

theorem IsMask.isMonomialMask {γ : ℕ} (hγ : 1 ≤ γ) (h : IsMask γ B) : IsMonomialMask (32 * γ) B := by
  classical
  intro T S hT hS
  obtain ⟨m, hm⟩ : ∃ m, m = #S / γ := ⟨_, rfl⟩
  have hTm : 32 * #T ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hγ]
    linarith
  have hSm : #S < γ * (m + 1) := hm ▸ Nat.lt_mul_div_succ _ hγ
  obtain ⟨P, R, hP, hR, hmono⟩ := exists_monom_eq_prod (Fin m) (s := γ) (S := S)
    (by simpa [hm] using Nat.div_mul_le_self #S γ)
  rw [Fintype.card_fin] at hR
  obtain ⟨ℓ, ψ, Θ, hΘ⟩ := exists_decoder (ι := T) (e := m / 8 - #T) (m := m)
    (by rw [Fintype.card_coe]; omega) fun t => ∏ i, t i
  choose V hV using fun i => h (ℓ i ∘ₗ LinearMap.funLeft F2 F2 Subtype.val) (P i) (hP i).ge
  refine ⟨fun u z => Θ (fun i => monom (P i) u) (fun i => V i u z) * monom R u, fun t w => ?_⟩
  -- the mask's error terms
  let v (i : Fin m) (u : J → F2) : F2 := V i u (w + B t u) + ℓ i (fun j => t j) * monom (P i) u
  have hv (i : Fin m) : DegLE (v i) (γ - 1) := hP i ▸ hV i t w
  have hVv (i : Fin m) (u : J → F2) : V i u (w + B t u) = monom (P i) u * ℓ i (fun j => t j) + v i u := by
    rw [mul_comm, add_left_comm, ZModModule.add_self, add_zero]
  have heq (u : J → F2) :
      Θ (fun i => monom (P i) u) (fun i => V i u (w + B t u)) * monom R u + monom T t * monom S u =
        ∑ A : Finset (Fin m) with m / 8 - #T < #A,
          ψ A (fun j => t j) * ((∏ i ∈ A, v i u) * (∏ i ∈ Aᶜ, monom (P i) u) * monom R u) := by
    have hφ : ∏ i : T, t i = monom T t := prod_coe_sort T t
    simp only [hVv, hΘ, hmono, hφ, add_mul, sum_mul]
    rw [add_right_comm, mul_comm (monom T t), mul_right_comm, ZModModule.add_self, zero_add]
    exact sum_congr rfl fun A _ => by ring
  refine (DegLE.sum _ fun A hA => ?_).congr heq
  have hdeg := (DegLE.const (d := 0) (ψ A fun j => t j)).mul (((DegLE.prod A fun i _ => hv i).mul
    (DegLE.prod Aᶜ (d := fun _ => γ) fun i _ => degLE_monom (hP i).le)).mul (degLE_monom (S := R) le_rfl))
  refine hdeg.mono (le_shrink (k := #A) (by omega) ?_ ?_)
  · have hc := card_add_card_compl A
    obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' hγ
    rw [Fintype.card_fin] at hc
    simp only [sum_const, smul_eq_mul, Nat.add_sub_cancel, zero_add]
    have hc' : m * (γ + 1) = (#A + #Aᶜ) * (γ + 1) := by rw [hc]
    rw [← hR, hc']
    exact le_of_eq (by ring)
  · have hA' : m + 1 ≤ 32 * #A := by
      have := (mem_filter.1 hA).2
      omega
    nlinarith

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.NormalForm

/-- The referee lemma for `γ ^ 4` players, strings of at most `γ ^ A` bits, and masks at scale `γ`. -/
theorem exists_isReferee_of_isMask (A : ℕ) : ∃ γ₀ : ℕ, ∀ γ ≥ γ₀, ∀ ⦃I J L L' : Type⦄ [Fintype I] [Fintype J]
    [Fintype L] ⦃B : (I → F2) →ₗ[F2] (Fin (γ ^ 4) × J → F2) →ₗ[F2] (L → F2)⦄
    ⦃B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)⦄, IsMask γ B → IsMask γ B' →
    Fintype.card (Fin (γ ^ 4) × J) ≤ γ ^ A → Fintype.card (I ⊕ L) ≤ γ ^ A → IsReferee B B' := by
  obtain ⟨γ₁, hlog⟩ := log_pow_pow_le 2 A
  refine ⟨γ₁ + 16 * 32 ^ 3, fun γ hγ I J L L' _ _ _ B B' hB hB' hJ hI => ?_⟩
  have hn : γ ^ A ≤ 2 ^ (Nat.log 2 (γ ^ A) + 2) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  refine isReferee_of_isMonomialMask (g := 32 * γ) (n := Nat.log 2 (γ ^ A) + 2) (by omega) (by omega)
    (hB.isMonomialMask (by omega)) (hB'.isMonomialMask (by omega)) (by simpa using hJ.trans hn)
    (by simpa using hI.trans hn) ?_
  have hn' := hlog γ (by omega)
  rw [Fintype.card_fin, mul_pow (32 * γ)]
  calc _ ≤ 8 * (32 * γ) ^ 3 + 8 * ((32 * γ) ^ 2 * (32 * γ)) := by gcongr; omega
    _ = 16 * 32 ^ 3 * γ ^ 3 := by ring
    _ ≤ γ * γ ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = γ ^ 4 := by ring

/-- Parameters for the forehead lemma at scale `t`: there are `τ ^ h` teams, each of `τ ^ h` players, and the
masks have `k` players and loss `τ`. -/
structure ForeheadScale (A N c h t k τ : ℕ) : Prop where
  one_le_k : 1 ≤ k
  one_le_τ : 1 ≤ τ
  lengths : ∀ lam ≤ t ^ A, lam * t ≤ τ ^ (4 * h * (A + 1))
  teams : τ ^ h * τ ^ h ≤ t
  growth : (2 * k * (4 * k * τ * τ)) ^ c ≤ t
  players : k ^ c ≤ τ ^ h
  log : (Nat.log 2 (τ ^ h) + 2) ^ N ≤ τ
  words : t ^ A ≤ (τ ^ h) ^ (4 * A)

/-- The parameters can be taken as powers of a root `γ` of `t`. -/
theorem exists_foreheadScale (A N c : ℕ) : ∃ h γ₀ : ℕ, 0 < h ∧ ∀ γ ≥ γ₀, ∀ t, γ ^ (14 * h) ≤ t →
    t ≤ γ ^ (2 * (14 * h)) → ForeheadScale A N c h t (γ ^ 4) (γ ^ 7) := by
  set h := 3 * c + 1 with hh
  obtain ⟨τ₂, hlog⟩ := log_pow_pow_le N h
  refine ⟨h, τ₂ + 8, by omega, fun γ hγ t hlow hup => ?_⟩
  have hγτ : γ ≤ γ ^ 7 := Nat.le_self_pow (by norm_num) γ
  have hk : 1 ≤ γ ^ 4 := Nat.pow_pos (by omega)
  have hkτ : γ ^ 4 ≤ γ ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hτt : (γ ^ 7) ^ (2 * h) ≤ t := le_trans (le_of_eq (by ring)) hlow
  have htτ : t ≤ (γ ^ 7) ^ (4 * h) := hup.trans_eq (by ring)
  generalize γ ^ 4 = k at *
  generalize γ ^ 7 = τ at *
  have hτ : 1 ≤ τ := by omega
  have hτ₈ : 8 ≤ τ := by omega
  refine ⟨hk, hτ, fun lam hlam => le_trans ?_ (pow_le_pow_mul htτ (A + 1)),
    le_trans (le_of_eq (by ring)) hτt, ?_, (Nat.pow_le_pow_left hkτ c).trans (Nat.pow_le_pow_right hτ (by omega)),
    hlog τ (by omega), (pow_le_pow_mul htτ A).trans_eq (by ring)⟩
  · rw [pow_succ]
    gcongr
  · calc (2 * k * (4 * k * τ * τ)) ^ c = (8 * k * k * τ * τ) ^ c := by ring
      _ ≤ (τ * τ * τ * τ * τ) ^ c := by gcongr
      _ = τ ^ (5 * c) := by ring
      _ ≤ τ ^ (2 * h) := Nat.pow_le_pow_right hτ (by omega)
      _ ≤ t := hτt

end Pke.NormalForm
