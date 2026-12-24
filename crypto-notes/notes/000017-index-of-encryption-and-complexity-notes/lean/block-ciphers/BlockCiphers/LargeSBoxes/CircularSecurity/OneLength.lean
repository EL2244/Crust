import BlockCiphers.LargeSBoxes.Unpredictability.OneLength
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! Hard equations make the hint problem hard, at one word length. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem hardHintsStep (co : HardKeysStep) (so : SortEquationsStep) (un : UnpredictableBitStep) (lo : HintInstanceStep) (ge : KeyedGeneratorStep) (st : LongStringsStep) : HardHintsStep := fun c => by
  obtain ⟨cC, Co⟩ := wk_hid co so
  obtain ⟨cU, Un⟩ := un
  obtain ⟨cL, Lo⟩ := lo
  obtain ⟨cG, Ge⟩ := ge
  obtain ⟨cX, Xo⟩ := AnyPredicate.xorLockSt
  obtain ⟨a, ha⟩ : ∃ a, a = cL * (c + 6) + cL + (c + 6) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = cX * a + cX + 3 * (c + 6) + a + 13 := ⟨_, rfl⟩
  refine ⟨D + (22 + 3 * cG + 2 * cU + 2 * cC), by omega, fun u K z y κ μ hu hy hμ few ⟨A, i1, i2, i3, Q, hA, hQ, _, wo⟩ => ?_⟩
  have u6 : 6 ≤ u := by omega
  clear hu
  obtain ⟨S, hS⟩ : ∃ S, S = κ + μ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = c * u + 6 * u := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = cL * τ + cL * u + τ := ⟨_, rfl⟩
  have bL : cL ≤ cL * u := Nat.le_mul_of_pos_right _ (by omega)
  have bX : cX ≤ cX * u := Nat.le_mul_of_pos_right _ (by omega)
  have room : cX * σ + cX * u + 3 * τ + σ + 13 * u ≤ y :=
    le_trans (le_of_eq (by rw [hD, hσ, hτ, ha]; ring)) ((Nat.mul_le_mul_right u (Nat.le_add_right D _)).trans hy)
  rw [← hS] at few wo
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (D + (22 + 3 * cG + 2 * cU + 2 * cC)) * S := ⟨_, rfl⟩
  have lvl : 22 * S + cG * (3 * S) + 2 * (cU * S) + cC * (2 * S) ≤ Λ :=
    le_trans (le_of_eq (by ring)) (hΛ ▸ Nat.mul_le_mul_right S (Nat.le_add_left (22 + 3 * cG + 2 * cU + 2 * cC) D))
  rw [← hΛ] at few wo
  clear hΛ hy hD ha
  have g1 : cG * (κ + 2 * y + y + 1) ≤ cG * (3 * S) := Nat.mul_le_mul_left _ (by omega)
  have g2 : cU * y ≤ cU * S := Nat.mul_le_mul_left _ (by omega)
  have g3 : cU ≤ cU * S := Nat.le_mul_of_pos_right _ (by omega)
  have g4 : cC * (μ + c * u) ≤ cC * (2 * S) := Nat.mul_le_mul_left _ (by omega)
  have fit : κ + 3 * y + 3 ≤ 2 ^ u := by omega
  obtain ⟨Ω, j1, j2, k, hid⟩ := Co u A Q y μ (c * u) (22 * S + cG * (3 * S) + 2 * (cU * S)) Λ u6 hμ (by omega) hA (by omega) wo
  clear wo few
  have cτ : 2 ^ (c * u) ≤ 2 ^ τ := wk_pw (by omega)
  have sq := wk_sq u6
  obtain ⟨β, unp⟩ := Un u Ω A k Q _ (2 ^ y) (2 ^ (2 * u)) (2 ^ (κ + 6 * y + cG * (3 * S))) y (by omega) (by omega) le_rfl (wk_succ y)
    sq (wk_down hid (by omega))
  have gen := Ge u Ω A k Q β _ _ (2 ^ (3 * u)) τ y (κ + 2 * y) _ (κ + 6 * y) (hA.trans cτ) (hQ.mono cτ) (wk_pw (by omega)) (by omega) le_rfl
    (Nat.two_pow_pos _) ((Nat.mul_le_mul_left _ (show κ + 2 * y + y + 3 ≤ 2 ^ u by omega)).trans (le_of_eq (by ring)))
    (Nat.add_le_add_left g1 _) unp
  have n2 : 2 * (2 ^ u * u) ≤ 2 ^ (2 * u) := le_trans (Nat.mul_le_mul_right _ (by decide)) sq
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (3 * u) * (2 ^ u * u) := ⟨_, rfl⟩
  rw [← hm] at gen
  have m2 : m + m ≤ 2 ^ (5 * u) :=
    calc _ = 2 ^ (3 * u) * (2 * (2 ^ u * u)) := by rw [hm]; ring
      _ ≤ 2 ^ (3 * u) * 2 ^ (2 * u) := Nat.mul_le_mul_left _ n2
      _ = _ := by ring
  have m1 : m ≤ 2 ^ (5 * u) := (Nat.le_add_right m m).trans m2
  have cJ : Fintype.card (Fin m ⊕ Fin m) = m + m := by simp
  have wide : 2 * (2 ^ u * u * (m + m)) ≤ 2 ^ (y + 1) :=
    calc _ = 2 * (2 ^ u * u) * (m + m) := (mul_assoc _ _ _).symm
      _ ≤ 2 ^ (2 * u) * 2 ^ (5 * u) := Nat.mul_le_mul n2 m2
      _ = 2 ^ (2 * u + 5 * u) := (pow_add _ _ _).symm
      _ ≤ _ := wk_pw (by omega)
  have lock := Lo u Ω A (Fin m ⊕ Fin m) k Q _ (2 ^ (7 * (κ + 3 * y) + cX * σ + cX)) τ (by omega) (hA.trans cτ) (hQ.mono cτ)
    (by rw [cJ]; exact m2.trans (wk_pw (by omega))) (by rw [cJ]; exact wide) (wk_down hid (by omega))
  obtain ⟨r, v, f, i₀, hr, hv, hf, hard⟩ := Xo (2 ^ u * u) m _ σ (κ + 3 * y) _
    (le_trans (Nat.le_mul_of_pos_left _ two_pos) (n2.trans (wk_pw (by omega)))) (m1.trans (wk_pw (by omega)))
    (le_trans (Nat.le_add_right _ 3) (fit.trans (wk_pw (by omega)))) (wk_pw (by omega)) le_rfl lock
  have top : 2 ^ (cX * σ + cX) ≤ 2 ^ (cX * σ + cX + τ) := wk_pw (by omega)
  exact st m (2 * τ + 1) (cX * σ + cX + τ) y κ (m1.trans (wk_pw (by omega))) (by omega) gen
    ⟨r, v, f, i₀, hr.trans top, hv.trans top, hf.mono top, hard⟩

end BlockCiphers.LargeSBoxes
