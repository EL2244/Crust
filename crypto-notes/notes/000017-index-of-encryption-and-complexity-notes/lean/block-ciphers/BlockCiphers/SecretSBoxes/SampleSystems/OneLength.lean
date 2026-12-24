import BlockCiphers.LargeSBoxes.Unpredictability.OneLength
import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! A hard sample system meets both requirements of the scheme, at one word length. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (wk_pw IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator)

theorem wk_dn {K e L : ℕ} (le : K + e + 1 ≤ L) : (2 ^ K + 1) * 2 ^ e ≤ 2 ^ L := by
  have p := Nat.two_pow_pos K
  calc _ ≤ (2 * 2 ^ K) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (K + e + 1) := by ring
    _ ≤ _ := wk_pw le
theorem wk_add {a b L : ℕ} (ha : a + 1 ≤ L) (hb : b + 1 ≤ L) : 2 ^ a + 2 ^ b ≤ 2 ^ L := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have := wk_pw (show a ≤ L by omega)
  have := wk_pw (show b ≤ L by omega)
  rw [pow_succ]; omega
theorem wk_txt {μ μ' z : ℕ} (a : μ + 1 ≤ μ') (b : z + 5 ≤ μ') : 2 ^ μ + (z + 11) ≤ 2 ^ μ' := by
  refine le_trans (Nat.add_le_add_left ?_ _) (wk_add (b := z + 4) a b)
  have : z < 2 ^ z := Nat.lt_two_pow_self
  rw [pow_add]; omega

theorem unpredictableSumStep (mi : HardKeysStep) (un : UnpredictableBitStep) : UnpredictableSumStep := by
  obtain ⟨cM, Mi⟩ := mi
  obtain ⟨cU, Un⟩ := un
  refine ⟨2 * cM + 2 * cU + 6, by omega, fun K z z' μ μ' L L' z0 hz hμ hL ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, ok, fi⟩ => ?_⟩
  have e (x : ℕ) : (2 * cM + 2 * cU + 6) * x = 2 * (cM * x) + 2 * (cU * x) + 6 * x := by ring
  rw [e] at hz hμ hL
  have b1 : cU ≤ cU * z := Nat.le_mul_of_pos_right _ z0
  have b2 : cM ≤ cM * z := Nat.le_mul_of_pos_right _ z0
  have b3 : cU * z ≤ cU * μ' := Nat.mul_le_mul_left _ (by omega)
  have b4 : cM * z ≤ cM * μ' := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨Ω, j1, j2, κ, fn⟩ := Mi Ky X T J I u w F K z (2 ^ μ) (2 ^ (L + (cU * μ' + cU) + 1)) ok (fi.mono (wk_txt (by omega) (by omega)) (wk_dn (by omega)))
  obtain ⟨j, b, unp⟩ := Un Ky X T J I Ω u w F κ K z (2 ^ μ) (2 ^ z') (2 ^ L) μ' ok (by omega) (wk_pw (by omega)) (wk_pw (by omega))
    fun A hA => fn A (hA.mono (wk_dn le_rfl))
  exact ⟨Ω, j1, j2, I → V u, inferInstance, inferInstance, inferInstance, _, ((ok.form j b).key κ).mono (by omega) le_rfl, unp⟩

theorem hardHintsStep (mi : HardKeysStep) (so : SortSamplesStep) (un : UnpredictableBitStep) (lo : HintInstanceStep) (ge : KeyedGeneratorStep) (st : LargeSBoxes.LongStringsStep) : HardHintsStep := by
  obtain ⟨cM, Mi⟩ := mi
  obtain ⟨cS, So⟩ := so
  obtain ⟨cU, Un⟩ := un
  obtain ⟨cL, Lo⟩ := lo
  obtain ⟨cG, Ge⟩ := ge
  obtain ⟨cX, Xo⟩ := AnyPredicate.xorLockSt
  obtain ⟨a2, h2⟩ : ∃ a, a = cG * (2 * cU + 2) + cG + 2 := ⟨_, rfl⟩
  obtain ⟨a3, h3⟩ : ∃ a, a = cL * a2 + cL + a2 + 5 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = cX * a3 + cX + cS * a3 + cS + 2 * a2 + a3 + 2 * cM + (2 * cU + 2) + 10 := ⟨_, rfl⟩
  refine ⟨D + (30 + 3 * cG + 2 * cU), by omega, fun K z y κ μ z0 hK hy hμ few ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, ok, fi⟩ => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = κ + μ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * (cU * z) + 2 * z := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = cG * τ + cG * z + 2 * z := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = cL * τ' + cL * z + τ' + 5 * z := ⟨_, rfl⟩
  have bL : cL ≤ cL * z := Nat.le_mul_of_pos_right _ z0
  have bX : cX ≤ cX * z := Nat.le_mul_of_pos_right _ z0
  have bS : cS ≤ cS * z := Nat.le_mul_of_pos_right _ z0
  have bG : cG ≤ cG * z := Nat.le_mul_of_pos_right _ z0
  have bU : cU ≤ cU * z := Nat.le_mul_of_pos_right _ z0
  have bM : cM ≤ cM * z := Nat.le_mul_of_pos_right _ z0
  have room : cX * σ + cX * z + cS * σ + cS * z + 2 * τ' + σ + 2 * (cM * z) + τ + 10 * z ≤ y :=
    le_trans (le_of_eq (by rw [hD, hσ, hτ', hτ, h3, h2]; ring)) ((Nat.mul_le_mul_right z (Nat.le_add_right D _)).trans hy)
  rw [← hS] at few fi
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (D + (30 + 3 * cG + 2 * cU)) * S := ⟨_, rfl⟩
  have lvl : 30 * S + cG * (3 * S) + 2 * (cU * S) ≤ Λ :=
    le_trans (le_of_eq (by ring)) (hΛ ▸ Nat.mul_le_mul_right S (Nat.le_add_left (30 + 3 * cG + 2 * cU) D))
  rw [← hΛ] at few fi
  clear hΛ hy hD h2 h3
  have g1 : cG * (κ + 2 * y + y + 1) ≤ cG * (3 * S) := Nat.mul_le_mul_left _ (by omega)
  have g2 : cU * y ≤ cU * S := Nat.mul_le_mul_left _ (by omega)
  have g3 : cU ≤ cU * S := Nat.le_mul_of_pos_right _ (by omega)
  have fit : κ + 3 * y + 3 ≤ 2 ^ z := by omega
  obtain ⟨Ω, j1, j2, k, fn⟩ := Mi Ky X T J I u w F K z (2 ^ y) (2 ^ (28 * S + cG * (3 * S) + 2 * (cU * S))) ok
    (fi.mono (wk_txt (by omega) (by omega)) (wk_dn (by omega)))
  clear fi few
  obtain ⟨j, b, unp⟩ := Un Ky X T J I Ω u w F k K z (2 ^ y) _ (2 ^ (κ + 6 * y + cG * (3 * S))) y ok (by omega) le_rfl le_rfl
    fun A hA => fn A (hA.mono (wk_dn (by omega)))
  have zτ : 2 ^ z ≤ 2 ^ τ := wk_pw (by omega)
  have lA : len (I → V u) ≤ 2 ^ τ := by
    simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
    exact (Nat.mul_le_mul ok.cI (ok.cu.trans Nat.lt_two_pow_self.le)).trans (by rw [← pow_add]; exact wk_pw (by omega))
  obtain ⟨m, m1, gen⟩ := Ge Ω (I → V u) _ K _ _ (2 ^ τ) τ y (κ + 2 * y) _ (κ + 6 * y) lA (((ok.form j b).key k).mono (by omega) zτ) (hK.trans zτ) le_rfl
    (by omega) le_rfl (Nat.two_pow_pos _)
    ((Nat.mul_le_mul_left _ (show κ + 2 * y + y + 3 ≤ 2 ^ z by omega)).trans (by rw [← pow_add]; exact wk_pw (by omega)))
    (Nat.add_le_add_left g1 _) unp
  have cJ : Fintype.card (Fin m ⊕ Fin m) = m + m := by simp
  obtain ⟨n, hn, lock⟩ := Lo Ky X T J I Ω (Fin m ⊕ Fin m) u w F k K z (2 ^ (7 * (κ + 3 * y) + cX * σ + cX)) τ' ok (by omega)
    (by rw [cJ]; exact (Nat.add_le_add m1 m1).trans (wk_add (by omega) (by omega))) fun m₀ h₀ =>
      So Ky X T J I Ω u w F k K z (2 ^ y) _ m₀ _ σ ok (by omega) (wk_pw (by omega)) (h₀.trans (wk_pw (by omega))) (wk_pw (by omega))
        fun A hA => fn A (hA.mono ((Nat.add_le_add_right (wk_add (L := 26 * S) (by omega) (by omega)) _).trans (wk_add (by omega) (by omega))))
  obtain ⟨r, v, f, i₀, hr, hv, hf, hard⟩ := Xo n m _ σ (κ + 3 * y) _ (hn.trans (wk_pw (by omega))) (m1.trans (wk_pw (by omega)))
    (le_trans (Nat.le_add_right _ 3) (fit.trans (wk_pw (by omega)))) (wk_pw (by omega)) le_rfl lock
  have top : 2 ^ (cX * σ + cX) ≤ 2 ^ (cX * σ + cX + τ') := wk_pw (by omega)
  exact st m (cG * τ + cG) (cX * σ + cX + τ') y κ (m1.trans (wk_pw (by omega))) (by omega) gen
    ⟨r, v, f, i₀, hr.trans top, hv.trans top, hf.mono top, hard⟩

end BlockCiphers.SecretSBoxes
