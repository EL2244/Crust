import LearningDnf.Identity.OneLevel
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # A tree of merges

`Ref k l f U R` says that there is a referee for a pointer of l bits and k blocks of f bits, with strings of l U bits
and at most R monomials. One level of the tree merges 2^j pointers and makes the digest `growth k U j` times as long as
one of them. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function
open Pke.Halving (Ref)

def growth (k U j : ℕ) : ℕ := U * (1 + k * (j + 1))

variable {k U j f a l : ℕ}

theorem merge_of_ref (referee : Ref k l f U (2 ^ a)) (k_pos : 0 < k) (j_pos : 0 < j) :
    Nonempty (Merge (V j) (V l) (V j × Fin k) (V f) (V (l * growth k U j)) (j + a)) := by
  obtain ⟨l', short, B, B', ρ, referee, few, few'⟩ := referee
  have : Nonempty (Fin k) := ⟨⟨0, k_pos⟩⟩
  obtain ⟨M⟩ := merge_of_referee (a := a) referee (by rwa [Fintype.card_subtype]) (by rwa [Fintype.card_subtype]) j_pos
  obtain ⟨pack, unpack, inverse⟩ :=
    exists_packing (Fin l' ⊕ Fin k × Option (Fin j) × Fin (l * U) → F2) (m := l * growth k U j) (by
      simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, growth]
      exact (Nat.add_le_add_right short _).trans_eq (by ring))
  exact ⟨M.pad .id (fun c => ⟨c, id, fun _ => rfl⟩) pack unpack inverse⟩

theorem merge_of_levels (k_pos : 0 < k) (U_pos : 0 < U) (j_pos : 0 < j) (h : ℕ)
    (referees : ∀ l', l ≤ l' → l' ≤ l * growth k U j ^ h → Ref k l' f U (2 ^ a)) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty B), Fintype.card A = 2 ^ (j * h) ∧
      Fintype.card B = h * (2 ^ j * k) + 1 ∧ Nonempty (Merge A (V l) B (V f) (V (l * growth k U j ^ h))
        (h * (2 * j + a))) := by
  have grows : 0 < growth k U j := Nat.mul_pos U_pos (by omega)
  induction h with
  | zero =>
    rw [pow_zero, mul_one]
    exact ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, by simp, by simp, ⟨.single⟩⟩
  | succ h ih =>
    have shorter : l * growth k U j ^ h ≤ l * growth k U j ^ (h + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right grows h.le_succ)
    obtain ⟨A, B, _, _, _, pointers, blocks, ⟨below⟩⟩ := ih fun l' lo hi => referees l' lo (hi.trans shorter)
    obtain ⟨top⟩ := merge_of_ref (referees _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos grows)) shorter) k_pos j_pos
    have : Nonempty (Fin k) := ⟨⟨0, k_pos⟩⟩
    rw [pow_succ, ← mul_assoc l]
    refine ⟨V j × A, B ⊕ V j × Fin k, inferInstance, inferInstance, ⟨.inr (0, ⟨0, k_pos⟩)⟩, ?_, ?_,
      below.comp top (j := j) (by simp) (le_of_eq (by ring))⟩
    · simp [pointers, mul_add, pow_add, mul_comm]
    · simp [blocks]; ring

/-- A tree of height h merges up to 2^(j h) pointers of f bits. -/
theorem merge_of_referees {K : ℕ} (k_pos : 0 < k) (U_pos : 0 < U) (j_pos : 0 < j) (h : ℕ) (long : f ≤ l)
    (few : K ≤ 2 ^ (j * h))
    (referees : ∀ l', l ≤ l' → l' ≤ l * growth k U j ^ h → Ref k l' f U (2 ^ a)) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B), Fintype.card B = h * (2 ^ j * k) + 1 ∧
      Nonempty (Merge (Fin K) (V f) B (V f) (V (l * growth k U j ^ h)) (h * (2 * j + a))) := by
  classical
  obtain ⟨A, B, _, _, _, pointers, blocks, ⟨M⟩⟩ := merge_of_levels k_pos U_pos j_pos h referees
  obtain ⟨place⟩ : Nonempty (Fin K ↪ A) := Embedding.nonempty_of_card_le (by rwa [pointers, Fintype.card_fin])
  obtain ⟨pack, unpack, inverse⟩ := exists_packing (V f) (m := l) (by simpa using long)
  refine ⟨B, inferInstance, inferInstance, blocks, ⟨M.pad (.pi fun c => pack ∘ₗ ∑ i with place i = c, .proj i)
    (fun i => ⟨place i, unpack, fun q => ?_⟩) .id id fun _ => rfl⟩⟩
  simp [inverse, sum_filter]

end LearningDnf.Identity
