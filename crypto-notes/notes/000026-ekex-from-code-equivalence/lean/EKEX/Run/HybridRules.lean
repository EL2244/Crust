import EKEX.Observers
import EKEX.Masks.Preparations
import Shared.Probability.Basic
import Shared.Probability.Distance

/-! # The rules of a hybrid argument -/

noncomputable section
namespace EKEX.Run
open Complexity Observers
variable {O : Observers} {T T' τ τ' ε ε' δ : ℝ} {α β Ω : Type} [Bits α] [Bits β] {μ μ' ν ν' : Law α}

theorem overhead_pos : 0 < overhead := by unfold overhead; positivity

omit [Bits α] in
theorem range_nonneg (μ : Law α) {φ : α → ℝ} {ρ : ℝ} (h : ∀ x y, φ x - φ y ≤ 2 * ρ) : 0 ≤ ρ := by
  obtain ⟨x⟩ := μ.nonempty
  linarith [h x x]

theorem weaken (h : O.Indist T τ ε μ ν) (hT : T' ≤ T) (hτ : τ ≤ τ') (hε : ε ≤ ε') : O.Indist T' τ' ε' μ ν :=
  fun φ ρ bias range => (h φ ρ (O.mono bias hT) range).trans
    (add_le_add (mul_le_mul_of_nonneg_right hτ (range_nonneg μ range)) hε)

theorem backwards (h : O.Indist T τ ε μ ν) : O.Indist T τ ε ν μ :=
  fun φ ρ bias range => abs_sub_comm (μ.ex φ) _ ▸ h φ ρ bias range

theorem chain (h : O.Indist T τ ε μ μ') (h' : O.Indist T τ' ε' μ' ν) : O.Indist T (τ + τ') (ε + ε') μ ν :=
  fun φ ρ bias range => by linarith [abs_sub_le (μ.ex φ) (μ'.ex φ) (ν.ex φ), h φ ρ bias range, h' φ ρ bias range]

theorem of_close (h : Close δ μ ν) : O.Indist T (4 * δ) 0 μ ν := fun φ ρ _ range => by
  obtain ⟨x⟩ := μ.nonempty
  refine (h.abs_ex_sub_le_mul (l := φ x - 2 * ρ) (u := φ x + 2 * ρ) (fun y => ?_) fun y => ?_).trans_eq (by ring)
  · linarith [range x y]
  · linarith [range y x]

theorem of_eq (h : μ = ν) : O.Indist T 0 0 μ ν := fun φ ρ _ _ => by simp [h]

/-- Both sides may be replaced by laws that are statistically close to them. -/
theorem nearby (h : O.Indist T τ ε μ ν) (left : Close δ μ' μ) (right : Close δ ν' ν) : O.Indist T (τ + 8 * δ) ε μ' ν' :=
  weaken (chain (of_close left) (chain h (of_close right.symm))) le_rfl (by linarith) (by linarith)

/-- Any random choice may be wired into the observer. -/
theorem wired_mean (side : Law Ω) {f g : Ω → Law α} {τ ε : Ω → ℝ} (h : ∀ ω ∈ side.support, O.Indist T (τ ω) (ε ω) (f ω) (g ω)) :
    O.Indist T (side.ex τ) (side.ex ε) (side.bind f) (side.bind g) := fun φ ρ bias range => by
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_sub, ← Law.ex_mul_const, ← Law.ex_add]
  exact (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun ω hω => h ω hω φ ρ bias range)

theorem wired (side : Law Ω) {f g : Ω → Law α} (h : ∀ ω ∈ side.support, O.Indist T τ ε (f ω) (g ω)) :
    O.Indist T τ ε (side.bind f) (side.bind g) := by
  simpa using wired_mean side h

/-- A classical circuit may work on the observer's input first. -/
theorem prepared (h : O.Indist T τ ε μ ν) {K : α → Law β} (cheap : Cheap K) (room : T' + overhead ≤ T) :
    O.Indist T' τ ε (μ.bind K) (ν.bind K) := fun φ ρ bias range => by
  refine h (fun x => (K x).ex φ) ρ (O.mono (Masks.bias_after bias cheap) room) fun x y => ?_
  obtain ⟨a, ha⟩ := (K x).exists_ex_le φ
  obtain ⟨b, hb⟩ := (K y).exists_le_ex φ
  linarith [range a b]

end EKEX.Run
