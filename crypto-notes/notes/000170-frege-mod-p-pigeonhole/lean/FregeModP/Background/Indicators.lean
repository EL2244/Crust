import FregeModP.Definitions.Ranks
/-! # Logic as arithmetic on indicators -/
noncomputable section
namespace FregeModP
open Finset
variable {p : ℕ} {Ω α : Type}

@[simp] theorem indicator_apply (P : Ω → Prop) (ω : Ω) [Decidable (P ω)] : indicator p P ω = if P ω then 1 else 0 := by
  by_cases h : P ω <;> simp [indicator, h]

theorem indicator_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : indicator p P = indicator p Q :=
  congrArg _ (funext fun ω => propext (h ω))

theorem indicator_not (P : Ω → Prop) : indicator p (fun ω => ¬P ω) = 1 - indicator p P := Set.indicator_compl _ _

theorem indicator_and (P Q : Ω → Prop) : indicator p (fun ω => P ω ∧ Q ω) = indicator p P * indicator p Q :=
  Set.inter_indicator_one

theorem prod_indicator (s : Finset α) (P : α → Ω → Prop) :
    ∏ a ∈ s, indicator p (P a) = indicator p fun ω => ∀ a ∈ s, P a ω := by
  classical
  exact funext fun ω => by simp [prod_boole]

theorem indicator_eq_zero {P : Ω → Prop} (h : ∀ ω, ¬P ω) : indicator p P = 0 :=
  funext fun ω => Set.indicator_of_notMem (h ω) _

/-- Fermat's little theorem gives a test for zero of degree `p - 1`. -/
theorem indicator_vanishes [Fact p.Prime] (f : Ω → ZMod p) : indicator p (f · = 0) = 1 - f ^ (p - 1) :=
  funext fun ω => by by_cases h : f ω = 0 <;> simp [ZMod.pow_card_sub_one, h]

theorem mem_of_eq {M : Submodule (ZMod p) (Ω → ZMod p)} {f g : Ω → ZMod p} (h : f ∈ M) (e : g = f) : g ∈ M := e ▸ h

end FregeModP
