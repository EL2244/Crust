import BlockCiphers.LargeSBoxes.Encryption.OneLength
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines

/-! The conclusion of the scheme, at all large lengths, for polynomial and for subexponential size. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.WeakPrfs.Lin Filter Goldreich

def SchemeAtAllLengths (A X : Prop) : Prop := ∀ d, 0 < d → ∃ C, ∀ K ρ c, 0 < K → C * K ≤ ρ ^ d → ThreeXors.InBothCasesWithHint A X (UnpredictableSums K ρ c)

theorem schemeAtAllLengths {κ : Type} {Concl : κ → ℕ → ℕ → Prop} {A X : Prop} (Co : SchemeAtOneLength Concl)
    (of_pol : ∀ c, (∀ j, ∃ N, ∀ m ≥ N, Concl c m (j * m)) → A) (of_sub : ∀ c s N, 0 < s → (∀ m ≥ N, Concl c m (2 ^ (m / s))) → X) :
    SchemeAtAllLengths A X := fun d hd => by
  obtain ⟨C, Co⟩ := Co d hd
  refine ⟨C, fun K ρ c₀ K0 hρ => ?_⟩
  obtain ⟨Y, c, f, m₀, hY, schemeAtOneLength⟩ := Co K ρ c₀ K0 hρ
  refine ⟨fun T H => ?_, fun r r' hr hr' T ⟨N', H⟩ => ?_⟩
  · refine of_pol c fun j => ?_
    obtain ⟨q, hq⟩ : ∃ q, q = f * (j + 1) := ⟨_, rfl⟩
    obtain ⟨N, T⟩ := T (q * 8)
    obtain ⟨N', H⟩ := H q
    have ev : ∀ᶠ m : ℕ in atTop, q * m ≤ 2 ^ (m / 4) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos (by omega)) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨m₀ + m₁ + 4 * N + N' + 4, fun m hm => ?_⟩
    have W : f * (j * m + m) = q * m := by rw [hq]; ring
    refine schemeAtOneLength m (by omega) _ (W ▸ ev m (by omega)) (fun z lo => ?_) fun z lo => ?_
    · rw [W]
      exact T z (by omega) _ ((Nat.mul_le_mul_left q (show m ≤ 8 * z by omega)).trans (mul_assoc ..).ge)
    · have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
      rw [W]
      exact HintHardAt.mono (L := q * (Y * z)) (fun g => H _ (by omega) (ThreeXors.Bridge.hintSolved g)) (Nat.mul_le_mul_left _ (by omega))
  · obtain ⟨N, T⟩ := T
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * (4 * r + r') := ⟨_, rfl⟩
    have spos : 0 < s := by omega
    have ev : ∀ᶠ m : ℕ in atTop, f * (m + 1) ≤ 2 ^ (m / s) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine of_sub c s (m₀ + m₁ + 4 * N + N' + 1) spos fun m hm => ?_
    have ev := ev m (by omega)
    have B := Nat.two_pow_pos (m / s)
    have two {ρ x : ℕ} (pos : 0 < ρ) (le : 2 * ρ ≤ s) (hx : m ≤ x) : 2 ^ (m / s) * 2 ^ (m / s) ≤ 2 ^ (x / ρ) := by
      rw [← pow_add]
      refine pw ((Nat.le_div_iff_mul_le pos).2 (le_trans ?_ ((Nat.div_mul_le_self m s).trans hx)))
      rw [← two_mul, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ le
    have main : f * (2 ^ (m / s) + m) ≤ 2 ^ (m / s) * 2 ^ (m / s) := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ ev)
      generalize 2 ^ (m / s) = B' at *
      rw [mul_assoc, add_mul, one_mul, add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ B) _)
    refine schemeAtOneLength m (by omega) _ (main.trans (two (by omega) (by omega) le_rfl)) (fun z lo => ?_) fun z lo => ?_
    · refine T z (by omega) _ ((main.trans (two (ρ := 4 * r) (by omega) (by omega) le_rfl)).trans (pw ?_))
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right lo
    · have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
      exact HintHardAt.mono (L := 2 ^ (Y * z / r')) (fun g => H _ (by omega) (ThreeXors.Bridge.hintSolved g)) (main.trans (two hr' (by omega) (lo.trans zY)))

theorem SchemeAtAllLengths.and {A X A' X' : Prop} (p : SchemeAtAllLengths A X) (p' : SchemeAtAllLengths A' X') : SchemeAtAllLengths (A ∧ A') (X ∧ X') := fun d hd =>
  let ⟨C, h⟩ := p d hd
  let ⟨C', h'⟩ := p' d hd
  ⟨C + C', fun K ρ c K0 le =>
    have a := h K ρ c K0 ((Nat.mul_le_mul_right K (Nat.le_add_right _ _)).trans le)
    have a' := h' K ρ c K0 ((Nat.mul_le_mul_right K (Nat.le_add_left _ _)).trans le)
    ⟨fun T H => ⟨a.1 T H, a'.1 T H⟩, fun s r hs hr T H => ⟨a.2 s r hs hr T H, a'.2 s r hs hr T H⟩⟩⟩
theorem SchemeAtAllLengths.imp {A X A' X' : Prop} (p : SchemeAtAllLengths A X) (α : A → A') (ξ : X → X') : SchemeAtAllLengths A' X' := fun d hd =>
  let ⟨C, h⟩ := p d hd
  ⟨C, fun K ρ c K0 le => ⟨fun T H => α ((h K ρ c K0 le).1 T H), fun s r hs hr T H => ξ ((h K ρ c K0 le).2 s r hs hr T H)⟩⟩

end BlockCiphers.LargeSBoxes
