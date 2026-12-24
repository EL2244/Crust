import Shared.Complexity.Boolean.Barrington

/-!
# Barrington's theorem over other groups

The theorem holds, with another constant in the place of 4, over every finite perfect group, that is, one that is generated
by its commutators. Every finite simple group that is not abelian is of this kind.
-/

noncomputable section

namespace Complexity

variable {G : Type} [Group G]

theorem HasGroupProgram.inv {ι : Type} {Φ : (ι → Bool) → G} {n : ℕ} (h : HasGroupProgram Φ n) :
    HasGroupProgram (fun x => (Φ x)⁻¹) n := by
  obtain ⟨B, rfl, hB⟩ := h
  simp only [← hB]
  clear hB
  induction B with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons l B ih => exact (ih.mul (.single l.1 fun v => (l.2 v)⁻¹)).congr (by simp)

/-- **Barrington's theorem** for a finite perfect group. -/
theorem barrington_of_perfect [Finite G] [Group.IsPerfect G] :
    ∃ c, 0 < c ∧ ∀ (ι : Type) [Nonempty ι] (f : (ι → Bool) → Bool) (d : ℕ), InDepth f d →
      ∀ g : Bool → G, HasGroupProgram (fun x => g (f x)) (c ^ d) := by
  -- A commutator of two programs is trivial unless both are active, so it computes an AND.
  have conj (g : G) : ∃ K : ℕ, ∀ (ι : Type) (u v : (ι → Bool) → Bool) (n : ℕ),
      (∀ g : Bool → G, HasGroupProgram (fun x => g (u x)) n) → (∀ g : Bool → G, HasGroupProgram (fun x => g (v x)) n) →
      HasGroupProgram (fun x => bif u x && v x then g else 1) (K * n) := by
    have perfect : g ∈ Subgroup.closure (commutatorSet G) := commutator_eq_closure G ▸ Group.IsPerfect.mem_commutator
    induction perfect using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨a, b, rfl⟩ := h
      refine ⟨4, fun ι u v n hu hv => ?_⟩
      have A := hu (bif · then a else 1)
      have B := hv (bif · then b else 1)
      rw [show 4 * n = n + n + n + n by omega]
      exact (((A.mul B).mul A.inv).mul B.inv).congr fun x => by cases u x <;> cases v x <;> simp [commutatorElement_def]
    | one => exact ⟨0, fun _ _ _ _ _ _ => ⟨[], by simp, by simp⟩⟩
    | mul a b _ _ ha hb =>
      obtain ⟨K, ha⟩ := ha
      obtain ⟨K', hb⟩ := hb
      refine ⟨K + K', fun ι u v n hu hv => ?_⟩
      rw [Nat.add_mul]
      exact ((ha ι u v n hu hv).mul (hb ι u v n hu hv)).congr fun x => by cases u x && v x <;> simp
    | inv a _ ha =>
      exact ha.imp fun K ha ι u v n hu hv => (ha ι u v n hu hv).inv.congr fun x => by cases u x && v x <;> simp
  choose K hK using conj
  obtain ⟨M, hM⟩ := (Set.finite_range K).bddAbove
  refine ⟨4 * M + 1, by omega, fun ι _ f d hf => ?_⟩
  obtain ⟨s, hf⟩ := hf
  have leaf (d : ℕ) (i : ι) (g : Bool → G) : HasGroupProgram (fun x => g (x i)) ((4 * M + 1) ^ d) :=
    (HasGroupProgram.single i g).mono (Nat.pow_pos (by omega))
  refine hf.binary_induction (P := fun d f => ∀ g : Bool → G, HasGroupProgram (fun x => g (f x)) ((4 * M + 1) ^ d)) leaf
    (fun d b g => leaf d (Classical.arbitrary ι) fun _ => g b) fun d op u v hu hv g => ?_
  have entry (a b : Bool) := (hK (g (op a b)) ι (u · == a) (v · == b) _ (fun g => hu fun z => g (z == a))
    fun g => hv fun z => g (z == b)).mono (Nat.mul_le_mul_right _ (hM ⟨_, rfl⟩))
  refine (((((entry false false).mul (entry false true)).mul (entry true false)).mul (entry true true)).mono ?_).congr fun x => ?_
  · rw [Nat.pow_succ]
    generalize (4 * M + 1) ^ d = n
    nlinarith
  · dsimp only
    cases u x <;> cases v x <;> simp

end Complexity
