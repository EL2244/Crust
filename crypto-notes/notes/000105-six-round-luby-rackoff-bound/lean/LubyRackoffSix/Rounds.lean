import LubyRackoffSix.Definitions
import LubyRackoffSix.Indicators

/-! # Evaluating a transcript from both ends

A first round can be run forward from the inputs, and a last round backward from the outputs. Either way the new words have the
law `nextWords`. -/

noncomputable section
namespace LubyRackoffSix
open Finset Function

variable {G H A B C D ι V : Type}

theorem andThen_assoc (μ : Law (A ≃ B)) (ν : Law (B ≃ C)) (ξ : Law (C ≃ D)) : μ ≫ ν ≫ ξ = μ ≫ (ν ≫ ξ) := rfl

theorem transcriptProb_nonneg (μ : Law (A ≃ B)) (x : ι → A) (y : ι → B) : 0 ≤ transcriptProb μ x y := Law.pr_nonneg _ _

theorem transcriptProb_forward (μ : Law (A ≃ B)) (ν : Law (B ≃ C)) (x : ι → A) (z : ι → C) :
    transcriptProb (μ ≫ ν) x z = μ.ex fun π => transcriptProb ν (fun i => π (x i)) z := rfl

theorem transcriptProb_backward (μ : Law (A ≃ B)) (ν : Law (B ≃ C)) (x : ι → A) (z : ι → C) :
    transcriptProb (μ ≫ ν) x z = ν.ex fun σ => transcriptProb μ x fun i => σ.symm (z i) :=
  (Law.ex_comm μ ν fun π σ => 𝟙[∀ i, σ (π (x i)) = z i]).trans <|
    ν.ex_congr fun σ => μ.pr_congr fun _ => forall_congr' fun _ => σ.eq_symm_apply.symm

theorem agreements_eq_sum [Fintype ι] (v : ι → V) : (agreements v : ℝ) = ∑ i, ∑ j, 𝟙[i ≠ j ∧ v i = v j] := by
  classical
  rw [agreements, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_ind_eq_card, Fintype.sum_prod_type]

variable [Fintype G] [Fintype H]

theorem halfSize_comm : halfSize G H = halfSize H G := min_comm _ _
theorem halfSize_le_left : halfSize G H ≤ Fintype.card G := min_le_left _ _
theorem halfSize_le_right : halfSize G H ≤ Fintype.card H := min_le_right _ _
theorem halfSize_pos [Nonempty G] [Nonempty H] : 0 < halfSize G H := lt_min Fintype.card_pos Fintype.card_pos

/-- The pairs `(u i, v i)` are pairwise distinct. -/
def Distinct (u : ι → A) (v : ι → B) : Prop := Injective fun i => (u i, v i)

theorem Distinct.of_injective {x : ι → A × B} (h : Injective x) : Distinct (fun i => (x i).1) fun i => (x i).2 := h

theorem Distinct.eq {u : ι → A} {v : ι → B} (h : Distinct u v) {i j : ι} (hu : u i = u j) (hv : v i = v j) : i = j :=
  h (Prod.ext hu hv)

theorem Distinct.symm {u : ι → A} {v : ι → B} (h : Distinct u v) : Distinct v u := Prod.swap_injective.comp h

theorem distinct_id (u : ι → A) : Distinct u id := fun _ _ => congrArg Prod.snd

variable [Group G]

/-- The words `u i · f (v i)` that a round with a random function `f` computes from the blocks `(u i, v i)`. -/
def nextWords (u : ι → G) (v : ι → H) : Law (ι → G) := law fun (f : H → G) i => u i * f (v i)

/-- Distinct blocks stay distinct. -/
theorem Distinct.next {u w : ι → G} {v : ι → H} (h : Distinct u v) (hw : w ∈ (nextWords u v).support) : Distinct v w := by
  obtain ⟨f, rfl⟩ := mem_support_law.1 hw
  intro i j e
  obtain ⟨hv, e⟩ := Prod.mk.inj e
  exact h.eq (by simpa [hv] using e) hv

theorem transcriptProb_first_round (ν : Law (H × G ≃ C)) (u : ι → G) (v : ι → H) (z : ι → C) :
    transcriptProb (randomRound G H ≫ ν) (fun i => (u i, v i)) z =
      (nextWords u v).ex fun w => transcriptProb ν (fun i => (v i, w i)) z := rfl

theorem transcriptProb_last_round (μ : Law (A ≃ G × H)) (x : ι → A) (v : ι → H) (w : ι → G) :
    transcriptProb (μ ≫ randomRound G H) x (fun i => (v i, w i)) =
      (nextWords w v).ex fun u => transcriptProb μ x fun i => (u i, v i) := by
  rw [transcriptProb_backward]
  exact ex_unif_comp law_inv fun f : H → G => transcriptProb μ x fun i => (w i * f (v i), v i)

end LubyRackoffSix
