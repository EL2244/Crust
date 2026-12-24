import LpnObfuscation.General.Demands
import LpnObfuscation.ThreeXors.Quoted
import Shared.Probability.Sampling
import ThreeXors.PostQuantum.TwoDefinitionsOfGates

/-! # Reading the statements of Three XORs

The proof of Three XORs has working definitions of its own, in which a random experiment is a list of equally likely
outcomes. This file identifies them with the laws of the shared library. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Bridges
open ThreeXors.PostQuantum (hasCircuit_unit_iff_hasCircWith)

variable {G : GateSet} {ι Ω Ω' : Type} [Finite ι] {S L : ℕ}

/-! ## Sums and products of bits -/

theorem Quoted.sum_eq : ∀ (n : ℕ) (g : Fin n → F2), @Eq F2 (ThreeXors.sum n g) (∑ j, g j)
  | 0, g => by rw [Fin.sum_univ_zero]; exact Fin.foldl_zero ..
  | n + 1, g => by rw [Fin.sum_univ_castSucc, ← sum_eq n]; exact Fin.foldl_succ_last ..

theorem Quoted.prod_eq : ∀ (n : ℕ) (g : Fin n → F2), @Eq F2 (ThreeXors.prod n g) (∏ j, g j)
  | 0, g => by rw [Fin.prod_univ_zero]; exact Fin.foldl_zero ..
  | n + 1, g => by rw [Fin.prod_univ_castSucc, ← prod_eq n]; exact Fin.foldl_succ_last ..

/-! ## Indistinguishability -/

theorem Quoted.inv_eq (L : ℕ) : (Generic.inv L : ℝ) = 1 / 2 ^ L := by simp [Generic.inv]

theorem describes_all (α : Type) [Finite α] [Nonempty α] : Describes (Generic.all fun _ : α => True) (unif α) := by
  classical
  have := Fintype.ofFinite α
  have listed : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ True := ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  rw [Generic.all, dite_eq_left listed]
  obtain ⟨nodup, mem⟩ := Classical.choose_spec listed
  refine ⟨Fintype.card α, Nat.cast_ne_zero.2 Fintype.card_ne_zero, fun φ => ?_⟩
  rw [← List.sum_toFinset φ nodup, ← sum_eq_card_mul_ex_unif]
  exact Finset.sum_congr (Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 ((mem a).2 trivial)) fun _ _ => rfl

theorem Quoted.ind_iff {l : List Ω} {l' : List Ω'} {μ : Law Ω} {ν : Law Ω'} (h : Describes l μ) (h' : Describes l' ν)
    (X : Ω → ι → F2) (Y : Ω' → ι → F2) (ε : ℚ) : Ind G (ι := ι) l X l' Y S ε ↔ μ.map X ≈[G; S, ε] ν.map Y := by
  have same (E : Ω → Prop) (F : Ω' → Prop) :
      (let d := ThreeXors.prob l E - ThreeXors.prob l' F; d ≤ ε ∧ -d ≤ ε) ↔ |μ.pr E - ν.pr F| ≤ ε := by
    rw [← h.prob_eq, ← h'.prob_eq, ← Rat.cast_sub, abs_le', ← Rat.cast_neg, Rat.cast_le, Rat.cast_le]
  refine ⟨fun H D hD => ?_, fun H (A : (ι → F2) → Unit → F2) hA => ?_⟩
  · exact (same (fun ω => D (X ω) = 1) fun ω => D (Y ω) = 1).1 (H (fun x _ => D x) ((hasCircuit_unit_iff_hasCircWith D).2 hD))
  · exact (same (fun ω => A (X ω) () = 1) fun ω => A (Y ω) () = 1).2
      (H (fun x => A x ()) ((hasCircuit_unit_iff_hasCircWith fun x => A x ()).1 hA))

theorem Quoted.pseudorandom_iff {r : ℕ} (X : Fin (r + 1) → ι → F2) :
    Quoted.Pseudorandom G (ι := ι) X (2 ^ L) (Generic.inv L) ↔ LooksUniform G L (law X) := by
  rw [LooksUniform, ← inv_eq]
  exact ind_iff (describes_finRange _) (describes_all (ι → F2)) X id _

/-- Three XORs draws everything from uniform coins. Rounding the probabilities of a law to such coins costs one level. -/
theorem LooksUniform.exists_coins {X : Type} [Bits X] [Finite X] [Nonempty X] {μ : Law Ω} {f : Ω → X}
    (h : LooksUniform G (L + 1) (μ.map f)) :
    ∃ (r : ℕ) (draw : Fin (r + 1) → Ω), (∀ ρ, draw ρ ∈ μ.support) ∧ LooksUniform G L (law fun ρ => f (draw ρ)) := by
  obtain ⟨draw, possible, close⟩ := μ.exists_law_close (Fin (μ.support.card * 2 ^ (L + 1) + 1))
  have rounded : Close (1 / 2 ^ (L + 1)) (law draw) μ := close.mono <| by
    rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  exact ⟨_, draw, possible, (IndistWith.trans (rounded.map f).indistWith h).mono
    (Nat.pow_le_pow_right two_pos L.le_succ) (le_of_eq (by ring))⟩

end LpnObfuscation
