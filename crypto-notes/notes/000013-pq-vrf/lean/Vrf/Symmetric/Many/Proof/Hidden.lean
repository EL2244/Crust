import Vrf.Symmetric.Many.Proof.Counts
import Vrf.Symmetric.Many.Proof.Renamed
import Vrf.Symmetric.Many.Proof.Outer
/-! # Pseudorandomness from hiding, for many owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal

theorem hidden : Hidden := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc N E m T good once y₀ ε hE hl hr c₁ c₂ hh hq h0 hs o o' hε Y μ A u n a b
    ha hb hu hn => by
  have s := spy_counts F Γ' μ A
  have r := renamer_counts F Γ Γ' J rc ((spy F N Γ' μ).run A)
  have := hε _ _ _ (asker_fits F Γ _ good once (r.1 n fun k => (s k).2.2.1 n hn) ha hb (r.2.2.2.1 u b hb fun k => (s k).1 _ u hu))
  rw [show u + N * b + N * (a + b) = u + N * (a + 2 * b) by ring] at this
  have := simulated _ _ _ _ _ _ _ F _ Γ E hE N T good once y₀ ((renamer F N Γ Γ' J rc).run ((spy F N Γ' μ).run A)) hh hq h0 hs o o'
  have := outer _ _ _ _ _ _ _ F _ Γ' E hE N Y μ A
  have := renamed _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc N ((spy F N Γ' μ).run A) E m hE hl hr c₁ c₂
  unfold reduction
  linarith
theorem reductionCounts : ReductionCounts := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc N T once y₀ Y μ A u n l h b pk hb hu hn hl hh => by
  have s := spy_counts F Γ' μ A
  have r := renamer_counts F Γ Γ' J rc ((spy F N Γ' μ).run A)
  have u' := r.2.2.2.1 u b hb fun k => (s k).1 _ u hu
  have c := lister_counts F Γ T _ once y₀ pk (r.1 n fun k => (s k).2.2.1 n hn)
  refine ⟨c.1 l (r.2.2.1 l fun k => (s k).2.2.2 l hl), fun j hj => (c.2.2 _ u').1 h j hj (r.2.1 h fun k => (s k).2.1 h hh),
    (c.2.2 _ u').2, fun a ns na ha h₁ h₂ => ?_, fun o v a b' c' d e hc hv => ?_⟩
  · exact Law.calls_mono (c.2.1 _ _ _ _ _ _ _ ns na (costs_right F ha hb) h₁ h₂ u') (le_of_eq (by ring))
  refine Law.calls_mono (c.2.1 _ _ _ _ _ _ _ 0 0 hc (fun _ _ => calls_none _ fun _ => rfl) (fun _ _ => calls_none _ fun _ => rfl)
    (r.2.2.2.2 o v u a b' c' d e hc (fun k => (s k).1 _ v hv) fun k => (s k).1 _ u fun k => ?_)) (le_of_eq (by ring))
  refine via_self (A k) ▸ Nizk.calls_via_one (fun c => Hop.calls_call _ ?_) (hu k)
  rcases c with ((c | c) | c) | c <;> simp [below, Subjects.holds, Bool.toNat_le]
end Vrf.Symmetric.Many
