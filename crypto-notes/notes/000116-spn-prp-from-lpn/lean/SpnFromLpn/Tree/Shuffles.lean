import SpnFromLpn.Definitions
import Shared.Algebra.Groups.AlternatingSimple
import Shared.Complexity.Bits.Basic
import Shared.Complexity.Math.F2

/-!
# Shuffles and cuts

The group of shuffles is simple and not commutative. So when many decks lie side by side, a few ways of treating them
differently are enough to shuffle each one on its own (Lemma 8.7(b)).
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv
open scoped commutatorElement

theorem card_deck : Fintype.card (Str 4) = 16 := by simp

instance : IsSimpleGroup Shuffle := alternatingGroup.isSimpleGroup (by simp)

instance : Group.IsPerfect Shuffle := ⟨commutator_alternatingGroup_eq_top (by simp)⟩

theorem exists_shuffles_not_commute : ∃ g h : Shuffle, g * h ≠ h * g :=
  alternatingGroup.exists_not_commute (by rw [card_deck]; omega)

instance : Faithful Shuffle :=
  ⟨fun _ _ h => Subtype.ext (DFunLike.coe_injective (Faithful.inj (α := Str 4 → Str 4) h))⟩

/-- Cut the deck if `b = 1`. -/
def cutIf (b : F2) : Shuffle := if b = 1 then cut else 1

@[simp] theorem cutIf_zero : cutIf 0 = 1 := ite_eq_right (by decide)
@[simp] theorem cutIf_one : cutIf 1 = cut := ite_eq_left rfl

theorem cutIf_apply (b : F2) (y : Str 4) (j : Fin 4) : (cutIf b).val y j = y j + if j = 0 then b else 0 := by
  obtain rfl | rfl := F2.eq_zero_or_one b
  · simp
  · rw [cutIf_one]
    exact congrArg (y j + ·) (show (![1, 0, 0, 0] : Str 4) j = _ by revert j; decide)

theorem cutIf_add (a b : F2) : cutIf (a + b) = cutIf a * cutIf b := by
  refine Subtype.ext (Equiv.ext fun y => funext fun j => ?_)
  change _ = (cutIf a).val ((cutIf b).val y) j
  simp only [cutIf_apply]
  split_ifs <;> ring

theorem cut_ne_one : cut ≠ 1 := fun h => by simpa [h] using cutIf_apply 1 0 0

/-- The conjugates of the cut generate all shuffles. -/
theorem normalClosure_cut : Subgroup.normalClosure {cut} = ⊤ := IsSimpleGroup.normalClosure_singleton cut_ne_one

/-! ## Many decks side by side -/

namespace Decks
variable {J : Type} [Fintype J] {N : Subgroup (J → Shuffle)}

/-- A group of simultaneous shuffles is everything if it is stable under renaming the cards, moves every deck, and can
move any deck without moving any one other. Commutators spare more and more decks, until only one is left. -/
theorem eq_top_of_separates (conj : ∀ c, ∀ γ ∈ N, (fun a => c * γ a * c⁻¹) ∈ N) (moves : ∀ a, ∃ γ ∈ N, γ a ≠ 1)
    (separates : ∀ a b, a ≠ b → ∃ γ ∈ N, γ a ≠ 1 ∧ γ b = 1) : N = ⊤ := by
  classical
  -- What can be done to the deck `a` while the decks in `s` are spared.
  let sparing (a : J) (s : Finset J) : Subgroup Shuffle :=
    { carrier := {c | ∃ γ ∈ N, γ a = c ∧ ∀ b ∈ s, γ b = 1}
      one_mem' := ⟨1, N.one_mem, rfl, fun _ _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨γ, hγ, rfl, h⟩ ⟨δ, hδ, rfl, h'⟩
        exact ⟨γ * δ, N.mul_mem hγ hδ, rfl, fun b hb => by simp [h b hb, h' b hb]⟩
      inv_mem' := by
        rintro _ ⟨γ, hγ, rfl, h⟩
        exact ⟨γ⁻¹, N.inv_mem hγ, rfl, fun b hb => by simp [h b hb]⟩ }
  have all {a s c} (hc : c ∈ sparing a s) (ne : c ≠ 1) (d) : d ∈ sparing a s := by
    have normal : (sparing a s).Normal := ⟨by
      rintro _ ⟨γ, hγ, rfl, h⟩ g
      exact ⟨_, conj g γ hγ, rfl, fun b hb => by simp [h b hb]⟩⟩
    rw [normal.eq_bot_or_eq_top.resolve_left fun h => ne (Subgroup.mem_bot.1 (h ▸ hc))]
    exact Subgroup.mem_top d
  have spare (a : J) (s : Finset J) : a ∉ s → ∀ d, d ∈ sparing a s := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨γ, hγ, ne⟩ := moves a
      exact fun _ => all ⟨γ, hγ, rfl, by simp⟩ ne
    | insert b s _ ih =>
      rw [Finset.mem_insert, not_or]
      rintro ⟨hb, hs⟩
      obtain ⟨g, h, ne⟩ := exists_shuffles_not_commute
      obtain ⟨θ, hθ, moved, spared⟩ := separates a b hb
      obtain ⟨γ, hγ, rfl, γs⟩ := ih hs g
      obtain ⟨δ, hδ, rfl, δb⟩ := all (a := a) (s := {b}) ⟨θ, hθ, rfl, by simpa using spared⟩ moved h
      refine all (c := ⁅γ a, δ a⁆) ⟨γ * δ * γ⁻¹ * δ⁻¹, ?_, rfl, fun x hx => ?_⟩
        (mt commutatorElement_eq_one_iff_mul_comm.1 ne)
      · exact N.mul_mem (N.mul_mem (N.mul_mem hγ hδ) (N.inv_mem hγ)) (N.inv_mem hδ)
      · obtain hx | hx := Finset.mem_insert.1 hx
        · simp [δb x (Finset.mem_singleton.2 hx)]
        · simp [γs x hx]
  refine eq_top_iff.2 fun γ _ => Subgroup.pi_mem_of_mulSingle_mem γ fun a => ?_
  obtain ⟨δ, hδ, here, elsewhere⟩ := spare a {a}ᶜ (by simp) (γ a)
  have single : δ = Pi.mulSingle a (γ a) := Function.eq_update_iff.2 ⟨here, fun b ne => elsewhere b (by simpa using ne)⟩
  exact single ▸ hδ

/-- A normal subgroup that moves every deck is everything. -/
theorem eq_top_of_normal (normal : N.Normal) (moves : ∀ a, ∃ γ ∈ N, γ a ≠ 1) : N = ⊤ := by
  classical
  refine eq_top_of_separates (fun c γ hγ => normal.conj_mem γ hγ fun _ => c) moves fun a b ne => ?_
  obtain ⟨γ, hγ, moved⟩ := moves a
  obtain ⟨c, hc⟩ : ∃ c, c * γ a ≠ γ a * c := by
    rwa [← not_forall, ← Subgroup.mem_center_iff, alternatingGroup.center_eq_bot (by simp), Subgroup.mem_bot]
  refine ⟨_, N.mul_mem (normal.conj_mem γ hγ fun x => if x = a then c else 1) (N.inv_mem hγ), fun h => hc ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, ite_true] at h
    exact commutatorElement_eq_one_iff_mul_comm.1 h
  · simp [ne.symm]

end Decks
end SpnFromLpn
