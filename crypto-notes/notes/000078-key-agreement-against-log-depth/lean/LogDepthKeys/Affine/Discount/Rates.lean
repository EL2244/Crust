import LogDepthKeys.Affine.Replacement

/-!
# The rate of a replacement

A replacement that works on batches has to pad the last batch of each predicate. Once there are many labels, this at
most doubles their number, and rates multiply.

No decoder is recorded here. The paper follows the weights of the decoder through each step. For one block of variables
we find them afterwards, by solving a linear system.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset

variable {Y ι κ V W : Type} {n B ρ ρ' P P' T : ℕ} {ψ : Y → F2} {φ : V → Y → F2} {θ : W → Y → F2}

/-- One label of each `ψ i` can be privately replaced by `n` labels of members of the family `φ`. -/
def Costs (ψ : ι → Y → F2) (n : ℕ) (φ : V → Y → F2) : Prop := ∃ v : Fin n → V, Replaceable ψ fun j => φ (v j)

/-- In a batch of at least `P` labels of `ψ`, each costs `ρ` labels of members of `φ`. -/
def HasRate (ψ : Y → F2) (ρ P : ℕ) (φ : V → Y → F2) : Prop := ∀ J ≥ P, Costs (fun _ : Fin J => ψ) (ρ * J) φ

theorem Costs.of_list [Fintype κ] [Nonempty V] {ψ : ι → Y → F2} (v : κ → V) (h : Replaceable ψ fun j => φ (v j))
    (hκ : Fintype.card κ ≤ n) : Costs ψ n φ :=
  let ⟨e, v', he⟩ := exists_fill v hκ
  ⟨v', h.trans (.pad e fun j => congrArg φ (he j))⟩

/-- Any list of members of `φ` is cut into batches, and the last batch of each member is padded. -/
theorem Costs.of_batches [Fintype ι] [Fintype V] [Nonempty W] (hB : 1 ≤ B)
    (h : ∀ v, Costs (fun _ : Fin B => φ v) (ρ * B) θ) (v : ι → V)
    (hn : ρ * (Fintype.card ι + Fintype.card V * B) ≤ n) : Costs (fun i => φ (v i)) n θ := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  choose w batch using h
  obtain ⟨τ, _, member, e, count, he⟩ := exists_batches v (Fin B)
  refine .of_list (fun p : τ × _ => w (member p.1) p.2)
    (.trans (.pad e fun i => congrArg φ (he i)) (.pi fun t => batch (member t))) (le_trans ?_ hn)
  rw [Fintype.card_prod, Fintype.card_fin, mul_left_comm]
  exact Nat.mul_le_mul_left ρ (by simpa using count)

namespace HasRate

theorem mono [Nonempty V] (h : HasRate ψ ρ P φ) (hρ : ρ ≤ ρ') (hP : P ≤ P') : HasRate ψ ρ' P' φ := fun J hJ =>
  let ⟨v, h⟩ := h J (hP.trans hJ)
  .of_list v h (by simpa using Nat.mul_le_mul_right J hρ)

/-- The family may be enlarged. -/
theorem of_comp (w : V → W) (h : HasRate ψ ρ P fun v => θ (w v)) : HasRate ψ ρ P θ := fun J hJ =>
  let ⟨v, h⟩ := h J hJ
  ⟨fun j => w (v j), h⟩

theorem of_batch [Nonempty V] (hB : 1 ≤ B) (h : Costs (fun _ : Fin B => ψ) (ρ * B) φ) : HasRate ψ (ρ * 2) B φ :=
  fun J hJ => Costs.of_batches (φ := fun _ : Unit => ψ) hB (fun _ => h) (fun _ => ()) <| by
    rw [mul_assoc, Fintype.card_fin, Fintype.card_unit]
    exact Nat.mul_le_mul_left ρ (by omega)

/-- One replacement after another. The batch must be large enough to give each member of `φ` a batch of its own. -/
theorem trans [Fintype V] [Nonempty W] (h : HasRate ψ ρ P φ) (h' : ∀ v, HasRate (φ v) ρ' P θ) (hρ : 1 ≤ ρ)
    (hP : 1 ≤ P) (hV : Fintype.card V ≤ n) (hn : 1 ≤ n) : HasRate ψ (ρ' * (2 * ρ)) (n * P) θ := fun J hJ => by
  obtain ⟨v, first⟩ := h J ((Nat.le_mul_of_pos_left P hn).trans hJ)
  have padding : Fintype.card V * P ≤ ρ * J :=
    ((Nat.mul_le_mul_right P hV).trans hJ).trans (Nat.le_mul_of_pos_left J hρ)
  refine (Costs.of_batches hP (fun v => h' v P le_rfl) v ?_).imp fun _ => first.trans
  rw [Fintype.card_fin, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left ρ' (by omega)

/-- If each member of `φ` is a short sum of members of `θ`, we send the terms. -/
theorem terms [Nonempty W] (h : HasRate ψ ρ P φ) (hT : 1 ≤ T)
    (sums : ∀ v, ∃ (κ : Type) (s : Finset κ) (w : κ → W), #s ≤ T ∧ ∀ y, φ v y = ∑ j ∈ s, θ (w j) y) :
    HasRate ψ (ρ * T) P θ := fun J hJ => by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have forms (v) : ∃ w : Fin T → W, φ v ∈ affineForms fun i => θ (w i) := by
    obtain ⟨κ, s, w, hs, sum⟩ := sums v
    obtain ⟨e, w', he⟩ := exists_fill (fun j : s => w j) ((Fintype.card_coe s).trans_le hs)
    rw [funext sum, ← sum_fn]
    exact ⟨w', sum_mem fun j hj => he ⟨j, hj⟩ ▸ apply_mem_affineForms (fun i => θ (w' i)) _⟩
  choose w forms using forms
  obtain ⟨v, h⟩ := h J hJ
  exact .of_list (fun p : _ × _ => w (v p.1) p.2) (h.trans (.terms fun j => forms (v j))) (by simp [mul_right_comm])

end HasRate

end LogDepthKeys.Discount
