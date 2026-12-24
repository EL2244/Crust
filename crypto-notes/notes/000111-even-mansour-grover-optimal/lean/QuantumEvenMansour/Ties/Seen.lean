import QuantumEvenMansour.Ties.Indicator
import QuantumEvenMansour.Embedding.Definition
import QuantumEvenMansour.Majority.Swaps
import QuantumEvenMansour.Majority.Average

/-! # The rounds in which a database has seen a set of paths

A database that records no point of the paths `U` in some round cannot tell how that round matches them up. So an operator
that annihilates whatever has seen too little acts only on the remaining databases. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Equiv Majority
variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {ℓ : ℕ} {U : Finset X} {σ : Perm X} {k : ℕ → X}
  {H : Layers ℓ X} {I : Database (Fin ℓ) X} {c : Fin ℓ}

/-- The rounds that one of the paths `U` enters at a recorded point. -/
def seen (k : ℕ → X) (U : Finset X) (H : Layers ℓ X) (I : Database (Fin ℓ) X) : Finset (Fin ℓ) :=
  {c | ∃ a ∈ U, Recorded (I c) (false, (entryAt k (path H a) c).1)}

theorem mem_seen : c ∈ seen k U H I ↔ ∃ a ∈ U, Recorded (I c) (false, (entryAt k (path H a) c).1) := by simp [seen]

theorem seen_congr {H' : Layers ℓ X} (same : ∀ a ∈ U, path H a = path H' a) : seen k U H I = seen k U H' I := by
  ext c
  simp only [mem_seen]
  exact exists_congr fun a => and_congr_right fun ha => by rw [same a ha]

theorem seen_twist (h : σ ∈ permsOfFinset U) : seen k U (twist c σ H) I = seen k U H I := by
  ext j
  simp only [mem_seen, entryAt, path, twist]
  split_ifs
  · exact ⟨fun ⟨a, ha, hit⟩ => ⟨σ a, (apply_mem_of_mem_permsOfFinset h a).2 ha, hit⟩,
      fun ⟨a, ha, hit⟩ => ⟨σ.symm a, (apply_mem_of_mem_permsOfFinset h _).1 (by simpa using ha), by simpa using hit⟩⟩
  · rfl

/-- A database does not notice a swap in a round that it has not seen. -/
theorem wave_twist (h : σ ∈ permsOfFinset U) (unseen : c ∉ seen k U H I) (j : Fin ℓ) :
    wave (I j) (rounds k (twist c σ H) j) = wave (I j) (rounds k H j) := by
  by_cases ne : c ≠ j
  · rw [rounds_twist_of_ne k ne]
  obtain rfl := not_not.1 ne
  refine wave_congr fun e he => ?_
  obtain ⟨a, input⟩ : ∃ a, H c.castSucc a + k c = e.1 := ⟨(H c.castSucc).symm (e.1 - k c), by simp⟩
  have outside : a ∉ U := fun ha => unseen (mem_seen.2 ⟨a, ha, recorded_iff.2 ⟨e, he, input.symm⟩⟩)
  have same (i) : twist c σ H i a = H i a := congrFun (path_twist c H (mem_permsOfFinset.1 h a outside)) i
  rw [← input, rounds_apply, ← same, ← same, rounds_apply]

/-- The part of the state `g` that comes from the databases with `Q H I`. -/
def component (k : ℕ → X) (Q : Layers ℓ X → Database (Fin ℓ) X → Prop) (g : Database (Fin ℓ) X → ℝ) (H : Layers ℓ X) : ℝ :=
  expand (fun I => ind (Q H I) * g I) (rounds k H)

theorem ind_mul_component (Z : Layers ℓ X → Prop) (Q : Layers ℓ X → Database (Fin ℓ) X → Prop) (g : Database (Fin ℓ) X → ℝ) :
    ind (Z H) * component k Q g H = component k (fun H I => Z H ∧ Q H I) g H := by
  simp only [component, expand, ind_and, mul_sum, mul_assoc]

/-- If `Y` annihilates every function that has not seen enough rounds, then only the databases that have seen enough
contribute to it. -/
theorem apply_eq_component (Y : (Layers ℓ X → ℝ) →ₗ[ℝ] (Layers ℓ X → ℝ)) (Enough : Finset (Fin ℓ) → Prop)
    (kills : ∀ S f, ¬Enough S → (∀ c, c ∉ S → ∀ σ ∈ permsOfFinset U, ∀ H, f (twist c σ H) = f H) → Y f = 0)
    (g : Database (Fin ℓ) X → ℝ) :
    Y (fun H => expand g (rounds k H)) = Y (component k (fun H I => Enough (seen k U H I)) g) := by
  let piece (I : Database (Fin ℓ) X) (S : Finset (Fin ℓ)) (H : Layers ℓ X) : ℝ :=
    ind (seen k U H I = S) * ∏ c, wave (I c) (rounds k H c)
  have split (E : Finset (Fin ℓ) → Prop) :
      component k (fun H I => E (seen k U H I)) g = ∑ I, ∑ S, (ind (E S) * g I) • piece I S := by
    funext H
    simp only [component, expand, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, piece]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_ind_mul (seen k U H I) fun S => ind (E S) * g I * ∏ c, wave (I c) (rounds k H c)]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have whole : (fun H => expand g (rounds k H)) = component k (fun _ _ => True) g := by funext H; simp [component]
  rw [whole, split fun _ => True, split]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun I _ => sum_congr rfl fun S _ => ?_
  by_cases enough : Enough S
  · rw [ind_pos enough, ind_true]
  · rw [kills S (piece I S) enough, smul_zero, smul_zero]
    intro c hc σ hσ H
    simp only [piece, seen_twist hσ]
    exact ind_mul_congr fun same => prod_congr rfl fun j _ => wave_twist hσ (same ▸ hc) j

end QuantumEvenMansour.Ties
