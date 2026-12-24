import QuantumIdealCipher.Square.Answering

/-! # The real database stays proper

A query adds at most `r` entries to the real database. On formal variables a new answer is a fresh variable, so it
creates no coincidence, and the database stays good. Its closure then fits in the tables, by Lemma 11.15 of the paper
for the Feistel network and Lemma A.1 for Even–Mansour. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K K₁ K₂ : Submodule F2 V} {s t i q : ℕ}

theorem Network.le_capacity (net : Network) (t : ℕ) : t ≤ net.capacity t := by
  have bounds := net.bounds
  exact (Nat.le_self_pow (by omega) t).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem Network.queries_lt_cells (cells : net.capacity (net.r * q) + 2 * net.r ≤ s) : q < s := by
  have pos := NeZero.pos net.r
  have := (Nat.le_mul_of_pos_left q pos).trans (net.le_capacity (net.r * q))
  omega

namespace Proper

/-- In a universe with one good real database, every real database is proper. -/
theorem of_size (proper : Proper t (F.held K₁)) (finite : (F.held K₂).Finite) {t' : ℕ} (size : (F.held K₂).ncard ≤ t') :
    Proper t' (F.held K₂) := by
  refine ⟨size, fun w hw w' hw' back same => ?_, proper.good.of_held F.held_subset_entries finite⟩
  rw [← F.entryAt_point (F.held_subset_entries hw) back, same, F.entryAt_point (F.held_subset_entries hw')]

variable (proper : Proper (net.r * i) (F.held K₁)) (generic : Generic F) (few : i < q)
  (cells : net.capacity (net.r * q) + 2 * net.r ≤ s)
include proper generic few cells

theorem grow (fg : K.FG) (le : K₂ ≤ K) (size : (F.held K).ncard ≤ (F.held K₁).ncard + net.r) :
    Roomy F K s ∧ Proper (net.r * (i + 1)) (F.held K₂) := by
  have finite := generic.held_finite fg
  have next : (F.held K).ncard ≤ net.r * (i + 1) := size.trans (Nat.add_le_add_right proper.size _)
  have last : (F.held K).ncard ≤ net.r * q := next.trans (Nat.mul_le_mul_left _ few)
  have capacity := net.le_capacity (net.r * q)
  exact ⟨⟨(generic.fitsIn fg proper.good last).of_le (by omega), by omega⟩,
    proper.of_size (finite.subset (F.held_mono le)) ((Set.ncard_le_ncard (F.held_mono le) finite).trans next)⟩

/-- A query to a round function. -/
theorem round {z} (changes : F.Changes z K₁ K₂) : Roomy F (F.learn K₁ z) s ∧ Proper (net.r * (i + 1)) (F.held K₂) := by
  refine proper.grow generic few cells changes.fg changes.le ?_
  rw [F.held_learn Nat.one_pos changes.in₁]
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_left (NeZero.pos net.r) _)

/-- A query to the cipher. -/
theorem cipher {z} (changes : F.cipher.Changes z K₁ K₂) :
    Roomy F (F.cipher.learn K₁ z) s ∧ Proper (net.r * (i + 1)) (F.held K₂) :=
  proper.grow generic few cells changes.fg changes.le (generic.ncard_held_learn_cipher changes.fg₁ changes.in₁)

end Proper
end QuantumIdealCipher
