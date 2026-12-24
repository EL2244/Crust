import SymmetricActions.Protocol.Cards

/-! # Reading any card with a solver (Proposition 15.5, Step 2)

A solver undoes the shuffle of a card up to a symmetry of the object. To find this symmetry, Eve goes through the painted points
and a chain of stabilizers, whose coset representatives are her advice. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {X : Type} [MulAction (Perm (Fin n)) X]

/-- For each color and each point, a symmetry that takes the source of the color there. -/
abbrev Transversals (n : ℕ) : Type := Color n → Fin n → Perm (Fin n)

/-- Corrects `g` so that it takes the source of one color after another to its goal. -/
def sift (table : Transversals n) (goal : Color n → Fin n) (colors : List (Color n)) (g : Perm (Fin n)) : Perm (Fin n) :=
  colors.foldl (fun g l => g * table l (g⁻¹ (goal l))) g

theorem exists_transversals {colors : List (Color n)} (distinct : colors.Nodup) (K : Subgroup (Perm (Fin n))) :
    ∃ table : Transversals n, ∀ goal (g : Perm (Fin n)), (∃ k ∈ K, ∀ l ∈ colors, g (k l.1) = goal l) →
      ∃ k ∈ K, sift table goal colors g = g * k ∧ ∀ l ∈ colors, g (k l.1) = goal l := by
  induction colors generalizing K with
  | nil => exact ⟨1, fun _ _ _ => ⟨1, one_mem _, rfl, by simp⟩⟩
  | cons l colors ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    obtain ⟨table, later⟩ := ih distinct (K ⊓ MulAction.stabilizer _ l.1)
    have exists_row (q) : ∃ t ∈ K, (∃ k ∈ K, k l.1 = q) → t l.1 = q := by
      by_cases h : ∃ k ∈ K, k l.1 = q
      exacts [h.imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨1, one_mem _, fun h' => absurd h' h⟩]
    choose row mem reaches using exists_row
    have same (goal) : ∀ rest : List (Color n), l ∉ rest →
        ∀ g, sift (Function.update table l row) goal rest g = sift table goal rest g := by
      intro rest
      induction rest <;> simp_all [sift, Function.update_apply, eq_comm (a := l)]
    refine ⟨Function.update table l row, fun goal g ⟨k, hk, hits⟩ => ?_⟩
    obtain ⟨first, others⟩ := List.forall_mem_cons.1 hits
    have hit : row (g⁻¹ (goal l)) l.1 = k l.1 := (reaches _ ⟨k, hk, by simp [← first]⟩).trans (by simp [← first])
    obtain ⟨k', ⟨hk', fixes : k' l.1 = l.1⟩, eq, hits'⟩ := later goal (g * row (g⁻¹ (goal l)))
      ⟨(row (g⁻¹ (goal l)))⁻¹ * k, ⟨K.mul_mem (K.inv_mem (mem _)) hk, (Equiv.symm_apply_eq _).2 hit.symm⟩,
        fun l' h => by simpa using others l' h⟩
    refine ⟨row (g⁻¹ (goal l)) * k', K.mul_mem (mem _) hk', ?_, List.forall_mem_cons.2 ⟨?_, hits'⟩⟩
    · rw [← mul_assoc, ← eq, ← same goal colors new]
      simp [sift]
    · rw [Perm.mul_apply, fixes, hit, first]

/-- The shuffle that gives this card from side 0 of `ρ`, if there is one and `g` gives its object. -/
def recover (table : Transversals n) (ρ : Claim n) (w : Painting n) (g : Perm (Fin n)) : Perm (Fin n) :=
  sift table (fun l => (sorted (w l)).head?.getD l.1) (sorted ρ) g

theorem exists_recover (x : X) (ρ : Claim n) : ∃ table : Transversals n, ∀ (card : Card n X) (g : Perm (Fin n)),
    g • x = card.1 → Alike card (face x ρ 0) → shuffle (recover table ρ card.2.1 g) (face x ρ 0) = card := by
  obtain ⟨table, sifts⟩ := exists_transversals (colors := sorted ρ) (by simp [sorted]) (MulAction.stabilizer (Perm (Fin n)) x)
  refine ⟨table, fun card g solves alike => ?_⟩
  obtain ⟨h, rfl⟩ := alike_iff.1 alike
  have goal (l) (mem : l ∈ ρ) : (sorted ((shuffle h (face x ρ 0)).2.1 l)).head?.getD l.1 = h l.1 := by
    simp [shuffle_def, face, side, mem, sorted]
  obtain ⟨k, fixes : k • x = x, eq, hits⟩ := sifts (fun l => (sorted ((shuffle h (face x ρ 0)).2.1 l)).head?.getD l.1) g
    ⟨g⁻¹ * h, (mul_smul ..).trans (inv_smul_eq_iff.2 solves.symm), fun l mem => by simp [goal l (mem_sorted.1 mem)]⟩
  rw [recover, eq]
  refine Prod.ext (by simpa [shuffle_def, face, mul_smul, fixes] using solves)
    (Prod.ext (funext fun l => ?_) (by simp [shuffle_def, face]))
  by_cases mem : l ∈ ρ
  · simpa [shuffle_def, face, side, mem] using (hits l (mem_sorted.2 mem)).trans (goal l mem)
  · simp [shuffle_def, face, side, mem]

end SymmetricActions.Cards
