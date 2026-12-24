import Bridges.ThreeXors.Circuits
import Shared.Cryptography.Indist
import Shared.Probability.Sampling
import ThreeXors.Definitions.GeneralTheorem

/-!
# Distributions in the terms of *Three XORs*

There, a random experiment is a list of equally likely outcomes. The minimax theorem gives our keys arbitrary real
probabilities, so we round them.
-/

noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Bridges

variable {ι Ω Ω' : Type} [Finite ι] {S L : ℕ}

/-- Every law is as close as we like to a function of uniform coins. -/
theorem exists_coins (μ : Law Ω) (L : ℕ) :
    ∃ (r : ℕ) (draw : Fin (r + 1) → Ω), (∀ ρ, draw ρ ∈ μ.support) ∧ Close (1 / 2 ^ L) (law draw) μ := by
  obtain ⟨draw, possible, close⟩ := μ.exists_law_close (Fin (μ.support.card * 2 ^ L + 1))
  refine ⟨_, draw, possible, close.mono ?_⟩
  rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

theorem cast_inv (L : ℕ) : (Generic.inv L : ℝ) = 1 / 2 ^ L := by simp [Generic.inv]

theorem describes_all (α : Type) [Finite α] [Nonempty α] : Describes (Generic.all fun _ : α => True) (unif α) := by
  classical
  have := Fintype.ofFinite α
  have listed : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ True := ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  rw [Generic.all, dite_eq_left listed]
  obtain ⟨nodup, mem⟩ := Classical.choose_spec listed
  refine ⟨Fintype.card α, Nat.cast_ne_zero.2 Fintype.card_ne_zero, fun φ => ?_⟩
  rw [← List.sum_toFinset φ nodup, ← sum_eq_card_mul_ex_unif]
  exact Finset.sum_congr (Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 ((mem a).2 trivial)) fun _ _ => rfl

theorem ind_of_indist {l : List Ω} {l' : List Ω'} {μ : Law Ω} {ν : Law Ω'} (h : Describes l μ) (h' : Describes l' ν)
    {X : Ω → ι → F2} {Y : Ω' → ι → F2} (same : μ.map X ≈[S, 1 / 2 ^ L] ν.map Y) :
    Generic.Ind (ι := ι) l X l' Y S (Generic.inv L) := by
  have read (E : Ω → Prop) (F : Ω' → Prop) (ε : ℚ) :
      (let d := ThreeXors.prob l E - ThreeXors.prob l' F; d ≤ ε ∧ -d ≤ ε) ↔ |μ.pr E - ν.pr F| ≤ ε := by
    rw [← h.prob_eq, ← h'.prob_eq, ← Rat.cast_sub, abs_le', ← Rat.cast_neg, Rat.cast_le, Rat.cast_le]
  rw [← cast_inv] at same
  exact fun (A : (ι → F2) → Unit → F2) hA => (read (fun ω => A (X ω) () = 1) (fun ω => A (Y ω) () = 1) _).2
    (same (fun x => A x ()) ((hasCircuit_unit_iff fun x => A x ()).1 hA))

theorem half_add_half (L : ℕ) : (1 : ℝ) / 2 ^ (L + 1) + 1 / 2 ^ (L + 1) = 1 / 2 ^ L := by
  rw [pow_succ, ← div_div, add_halves]

/-- Rounding a pseudorandom law doubles the advantage. -/
theorem exists_pseudorandom {μ : Law Ω} {X : Ω → ι → F2} (h : μ.map X ≈[S, 1 / 2 ^ (L + 1)] unif _) :
    ∃ (r : ℕ) (draw : Fin (r + 1) → Ω), (∀ ρ, draw ρ ∈ μ.support) ∧
      Generic.Pseudorandom (ι := ι) (fun ρ => X (draw ρ)) S (Generic.inv L) := by
  obtain ⟨r, draw, possible, close⟩ := exists_coins μ (L + 1)
  exact ⟨r, draw, possible, ind_of_indist (X := fun ρ => X (draw ρ)) (Y := id) (describes_finRange _)
    (describes_all (ι → F2)) (((close.map X).indist.trans h).mono le_rfl (half_add_half L).le)⟩

end SecretSBoxes.Scheme
