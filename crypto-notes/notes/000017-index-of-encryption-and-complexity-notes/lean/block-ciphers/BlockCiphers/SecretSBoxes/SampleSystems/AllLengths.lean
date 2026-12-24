import BlockCiphers.SecretSBoxes.Notions
import BlockCiphers.LargeSBoxes.Encryption.AllLengths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness

/-! Hard sample systems give encryption, at all large lengths, for polynomial and for subexponential size. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Pke.LookupMatrices Pke.WeakPrfs.Lin Filter Goldreich
open LargeSBoxes (SchemeAtAllLengths UnpredictableSums pw)

/-- The conclusion of the scheme, from sums of products that are hard to predict and a hard hint problem. -/
def SchemeStep : Prop := SchemeAtAllLengths (ThreeXors.EncryptionExists fun j t => t ^ j)
  (ThreeXors.ObfuscatorWithSetupExists ∧ ThreeXors.ObfuscatorExists ∧ ThreeXors.EncryptionExists fun _ t => 2 ^ t)

/-- At all large word lengths, some sample system with products of K lookups and sizes N^t is hard for N^ρ samples. -/
def HardSampleSystems (K t ρ : ℕ) : (ℕ → ℕ → Prop) → Prop := AtAllLengths (fun u => HardSampleSystemAt K (t * u)) ρ

theorem hardHints_allLengths (H : HardHintsStep) : ∃ ρ₀, ∀ K t ρ, 0 < t → ρ₀ * t ≤ ρ →
    ((∀ j, HardSampleSystems K t ρ (ThreeXors.polynomialSize j)) → ThreeXors.HintHardPolynomially) ∧ ∀ s, 0 < s → HardSampleSystems K t ρ (ThreeXors.subexponentialSize s) → ∃ r, 0 < r ∧ ThreeXors.HintHardSubexponentially r := by
  obtain ⟨F, F0, H⟩ := H
  refine ⟨2 * F + 1, fun K t ρ t0 hρ => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = F * t := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ Nat.mul_pos F0 t0
  have hρ' : 2 * G + 1 ≤ ρ := by rw [Nat.add_mul, mul_assoc, ← hG] at hρ; omega
  have go {y z κ : ℕ} (zK : K + 1 ≤ z) (lo : G * z ≤ y) (hi : y ≤ 2 * G * z) (a : F * (κ + ρ * z) ≤ 2 ^ z)
      (T : HardSampleSystemAt K (t * z) (2 ^ (ρ * z)) (2 ^ (F * (κ + ρ * z)))) : ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) := by
    have tz : z ≤ t * z := Nat.le_mul_of_pos_left _ t0
    have : z < 2 ^ z := Nat.lt_two_pow_self
    exact H K (t * z) y κ _ (by omega) (le_trans (by omega) (pw tz)) (by rw [← mul_assoc, ← hG]; exact lo)
      (le_trans (by rw [Nat.add_mul]; omega) (Nat.mul_le_mul_right z hρ')) (a.trans (pw tz)) T
  refine ⟨fun T j => ?_, fun s s0 T => ?_⟩
  · obtain ⟨N, T⟩ := T (F * (j * (2 * G) + ρ))
    have ev : ∀ᶠ z : ℕ in atTop, F * (j * (2 * G) + ρ) * z ≤ 2 ^ z := by growth
    obtain ⟨N₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨(N + N₁ + K + 1) * G, fun y hy => ?_⟩
    have z1 : N + N₁ + K + 1 ≤ y / G := (Nat.le_div_iff_mul_le G0).2 hy
    have hi := LongLabels.div_hi G0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : G * (y / G) ≤ y := Nat.mul_div_le _ _
    generalize y / G = z at *
    have a' : F * (j * y + ρ * z) ≤ F * (j * (2 * G) + ρ) * z := by
      rw [mul_assoc, Nat.add_mul, mul_assoc j]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
    exact go (by omega) lo hi (a'.trans (ev z (by omega))) (T z (by omega) _ a')
  · obtain ⟨N, T⟩ := T
    obtain ⟨N₁, ev⟩ := LongLabels.grow F ρ s s0
    refine ⟨G * s * 2, by positivity, (N + N₁ + K + 1) * G, fun y hy => ?_⟩
    have z1 : N + N₁ + K + 1 ≤ y / G := (Nat.le_div_iff_mul_le G0).2 hy
    have hi := LongLabels.div_hi G0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : G * (y / G) ≤ y := Nat.mul_div_le _ _
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    generalize y / G = z at *
    have a' := ev z (by omega)
    exact go (by omega) lo hi (a'.trans (pw (Nat.div_le_self _ _))) (T z (by omega) _ a')

theorem unpredictableSums_allLengths (W : UnpredictableSumStep) : ∃ c, 0 < c ∧ ∀ K t ρ ρ', 0 < t → 2 * (c * t) * ρ' + c * t ≤ ρ →
    ((∀ j, HardSampleSystems K t ρ (ThreeXors.polynomialSize j)) → ∀ j, UnpredictableSums K ρ' 1 (ThreeXors.polynomialSize j)) ∧ ∀ s, 0 < s → HardSampleSystems K t ρ (ThreeXors.subexponentialSize s) → UnpredictableSums K ρ' 1 (ThreeXors.subexponentialSize (c * t * (2 * s))) := by
  obtain ⟨c, c0, W⟩ := W
  refine ⟨c, c0, fun K t ρ ρ' t0 hρ => ?_⟩
  have G0 : 0 < c * t := Nat.mul_pos c0 t0
  have step {L L' : ℕ → ℕ → Prop} {N₁ : ℕ} (T : HardSampleSystems K t ρ L)
      (h : ∀ z j, N₁ ≤ z / (c * t) → z ≤ 2 * (c * t) * (z / (c * t)) → L' z j → L (z / (c * t)) (j + c * ρ * (z / (c * t)))) : UnpredictableSums K ρ' 1 L' := by
    obtain ⟨N, T⟩ := T
    refine ⟨(N + N₁ + 1) * (c * t), fun z hz j hj => ?_⟩
    have z1 : N + N₁ + 1 ≤ z / (c * t) := (Nat.le_div_iff_mul_le G0).2 hz
    have hi := LongLabels.div_hi G0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hz)
    have lo : c * t * (z / (c * t)) ≤ z := Nat.mul_div_le _ _
    have h := h z j (by omega) hi hj
    generalize z / (c * t) = u at *
    rw [mul_assoc] at lo
    have tu : t * u ≤ c * (t * u) := Nat.le_mul_of_pos_left _ c0
    have fit : ρ' * z + c * (t * u) ≤ ρ * u :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _).trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right u hρ))
    exact (W K (t * u) z _ _ j _ (Nat.mul_pos t0 (by omega)) lo fit (le_of_eq (by ring)) (T u (by omega) _ h)).mono le_rfl (pw (by omega))
  refine ⟨fun T q => step (N₁ := 0) (T (q * (2 * (c * t)) + c * ρ)) fun z j _ hi hj => ?_, fun s hs T => ?_⟩
  · show _ ≤ _
    rw [Nat.add_mul, mul_assoc q]
    exact Nat.add_le_add_right (le_trans hj (Nat.mul_le_mul_left _ hi)) _
  · obtain ⟨N₁, h⟩ := AnyPredicate.en_sub (c * ρ) s hs
    exact step (N₁ := N₁) T fun z j lo _ hj => h _ lo j (by rw [Nat.div_div_eq_div_mul]; exact hj)

theorem en_root {a b d : ℕ} (hd : 0 < d) (h : a ^ d ≤ b ^ d) : a ≤ b := (Nat.pow_le_pow_iff_left (by omega)).1 h

theorem sampleSystems_allLengths (W : UnpredictableSumStep) (H : HardHintsStep) (p : SchemeStep) (d : ℕ) (hd : 0 < d) :
    ∃ C, ∀ K t ρ, 0 < K → 0 < t → C * K * t ^ d ≤ ρ ^ d → GivesEncryption (HardSampleSystems K t ρ) := by
  obtain ⟨C, p⟩ := p d hd
  obtain ⟨ρ₀, H⟩ := hardHints_allLengths H
  obtain ⟨c, c0, W⟩ := unpredictableSums_allLengths W
  refine ⟨(8 * c) ^ d * (C + 1) + ρ₀ ^ d, fun K t ρ K0 t0 le => ?_⟩
  have r0 : ρ₀ * t ≤ ρ := en_root hd (le_trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ K0))) le)
  obtain ⟨G, hG⟩ : ∃ G, G = c * t := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ Nat.mul_pos c0 t0
  have l1 : (8 * G) ^ d * ((C + 1) * K) ≤ ρ ^ d :=
    le_trans (le_of_eq (by rw [hG, ← mul_assoc 8, mul_pow (8 * c)]; ring)) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (Nat.le_add_right _ _))).trans le)
  have r1 : 8 * G ≤ ρ := en_root hd ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) K0)).trans l1)
  have hi := LongLabels.div_hi (y := ρ) (F := 4 * G) (by omega) (by omega)
  have lo : 4 * G * (ρ / (4 * G)) ≤ ρ := Nat.mul_div_le _ _
  generalize ρ / (4 * G) = ρ' at *
  have l2 := l1.trans (Nat.pow_le_pow_left hi d)
  rw [show 2 * (4 * G) = 8 * G by omega, mul_pow (8 * G)] at l2
  obtain ⟨p1, p2⟩ := p K ρ' 1 K0 ((Nat.mul_le_mul_right K (Nat.le_succ C)).trans (Nat.le_of_mul_le_mul_left l2 (Nat.pow_pos (by omega))))
  obtain ⟨s1, s2⟩ := W K t ρ ρ' t0 (by rw [← hG]; rw [mul_assoc] at lo ⊢; omega)
  obtain ⟨h1, h2⟩ := H K t ρ t0 r0
  refine ⟨fun T => p1 (s1 T) (h1 T), fun s hs T => ?_⟩
  obtain ⟨r, hr, h⟩ := h2 s hs T
  exact p2 _ r (by positivity) hr (s2 s hs T) h

end BlockCiphers.SecretSBoxes
