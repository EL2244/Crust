import BlockCiphers.LargeSBoxes.Notions

/-! Hard equations give a sum of products that is somewhat hard to predict, at one word length. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem wk_pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h

theorem wk_eight {u : ℕ} (h : 6 ≤ u) : 8 * u ≤ 2 ^ u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 4 := ⟨u - 4, by omega⟩
  have a : v < 2 ^ v := Nat.lt_two_pow_self
  have e : 2 ^ (v + 4) = 16 * 2 ^ v := by ring
  omega

theorem wk_sq {u : ℕ} (h : 6 ≤ u) : 8 * (2 ^ u * u) ≤ 2 ^ (2 * u) :=
  calc _ = 2 ^ u * (8 * u) := by ring
    _ ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul_left _ (wk_eight h)
    _ = _ := by ring

theorem wk_down {u : ℕ} {Ω A : Type} [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] {κ : Ω → SBox u} {Q : SBox u × A → V u} {G L K e : ℕ}
    (h : KeyIsHidden κ Q G (2 ^ L)) (le : K + e + 1 ≤ L) : KeyIsHidden κ Q G ((2 ^ K + 1) * 2 ^ e) := fun I _ C hI hC => h I C hI (hC.mono (by
  have p := Nat.two_pow_pos K
  calc _ ≤ (2 * 2 ^ K) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (K + e + 1) := by ring
    _ ≤ _ := wk_pw le))

theorem wk_hid (co : HardKeysStep) (so : SortEquationsStep) : ∃ c, ∀ (u : ℕ) (A : Type) [Bits A] [Finite A] [Nonempty A] (Q : SBox u × A → V u) (μ μ' γ L L' : ℕ),
    6 ≤ u → μ + 3 * u ≤ μ' → μ' ≤ 2 ^ u → len A ≤ 2 ^ γ → L + c * (μ' + γ) ≤ L' → HardToList (equations Q (2 ^ μ')) (3 * u) (2 ^ L') →
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (κ : Ω → SBox u), KeyIsHidden κ Q (2 ^ (μ + 1)) (2 ^ L) := by
  obtain ⟨cS, So⟩ := so
  refine ⟨2 * cS + 1, fun u A _ _ _ Q μ μ' γ L L' hu hμ few hA hL wo => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = μ' + γ := ⟨_, rfl⟩
  have b : cS ≤ cS * τ := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * cS + 1) * τ = 2 * (cS * τ) + τ := by ring
  rw [← hτ, e] at hL
  have card : Fintype.card (SBox u) ≤ 2 ^ (2 ^ u * u) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  have pos : 0 < 2 ^ u * u := Nat.mul_pos (Nat.two_pow_pos u) (by omega)
  have sq := wk_sq hu
  have sz : 2 ^ (2 * u) * (2 ^ L + 2 ^ (cS * τ + cS)) ≤ 2 ^ L' := by
    obtain ⟨X, hX⟩ : ∃ X, X = L + cS * τ + cS := ⟨_, rfl⟩
    have b1 : 2 ^ L ≤ 2 ^ X := wk_pw (by omega)
    have b2 : 2 ^ (cS * τ + cS) ≤ 2 ^ X := wk_pw (by omega)
    calc _ ≤ 2 ^ (2 * u) * (2 ^ X + 2 ^ X) := Nat.mul_le_mul_left _ (Nat.add_le_add b1 b2)
      _ = 2 ^ (2 * u + X + 1) := by ring
      _ ≤ _ := wk_pw (by omega)
  obtain ⟨Ω, i1, i2, κ, hid⟩ := co (SBox u) _ _ (equations Q (2 ^ μ')) (2 ^ u * u) (2 * u) u (2 ^ L + 2 ^ (cS * τ + cS)) card (by omega)
    fun I _ C hI hC => wo I C (hI.trans (wk_pw (by omega))) (hC.mono sz)
  refine ⟨Ω, i1, i2, κ, So u Ω A κ Q _ (μ + u + 4) (2 ^ μ') _ τ (by omega) (hA.trans (wk_pw (by omega))) (wk_pw (by omega)) ?_
    (le_of_eq (by ring)) hid⟩
  calc _ ≤ 2 ^ (μ + 1) * (2 ^ u * 2 ^ u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 ^ (μ + 2 * u + 1) := by ring
    _ ≤ _ := wk_pw (by omega)

theorem wk_succ (μ : ℕ) : 2 ^ μ + 1 ≤ 2 ^ (μ + 1) := by
  have p := Nat.two_pow_pos μ
  rw [pow_succ]; omega

theorem unpredictableSumStep (co : HardKeysStep) (so : SortEquationsStep) (un : UnpredictableBitStep) : UnpredictableSumStep := by
  obtain ⟨cC, Co⟩ := wk_hid co so
  obtain ⟨cU, Un⟩ := un
  refine ⟨cC + 2 * cU + 6, fun u K z μ μ' γ L L' hu hz hμ few hL ⟨A, i1, i2, i3, Q, hA, _, fo, wo⟩ => ?_⟩
  have u6 : 6 ≤ u := by omega
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = μ' + γ := ⟨_, rfl⟩
  have b : cU ≤ cU * τ := Nat.le_mul_of_pos_right _ (by omega)
  have e : (cC + 2 * cU + 6) * τ = cC * τ + 2 * (cU * τ) + 6 * τ := by ring
  rw [← hτ, e] at hL
  obtain ⟨Ω, j1, j2, κ, hid⟩ := Co u A Q μ μ' γ (L + (cU * τ + cU) + 1) L' u6 hμ few hA (by rw [← hτ]; omega) wo
  obtain ⟨β, unp⟩ := Un u Ω A κ Q _ (2 ^ μ) (2 ^ z) (2 ^ L) τ (by omega) (by omega) (wk_pw (by omega)) (wk_succ μ)
    ((wk_sq u6).trans (wk_pw hz)) (wk_down hid le_rfl)
  exact ⟨Ω, j1, j2, A, i1, i2, i3, _, (fo β).key κ, unp⟩

end BlockCiphers.LargeSBoxes
