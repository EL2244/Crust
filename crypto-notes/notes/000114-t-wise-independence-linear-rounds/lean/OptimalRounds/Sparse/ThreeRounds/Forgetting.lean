import OptimalRounds.Sparse.ThreeRounds.Conjugation
import OptimalRounds.Sparse.ThreeRounds.Decomposition

/-!
# Mostly mixed functions

A function that is mixed on almost all words stays so after a round without a key, since an unmixed word spoils only its
own column. And it forgets the words on which it is mixed, because the alternating group is highly transitive.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset ColumnGraph AESIndependence

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {m a b t D : ℕ} {H : ColumnGraph Pos m a}
  {R : Perm (State Pos b)} {v : TupleSpace (State Pos b) t} {A ε : ℝ}

theorem MostlyMixed.round (h : MostlyMixed (tuples _ t) m (D * a) v) (columnwise : Columnwise H R) :
    MostlyMixed (tuples _ t) m D (tuples _ t R v) := by
  obtain ⟨K, few, mixed⟩ := h
  have whole : H.words (Kᶜ.image H.input)ᶜ ⊆ K := fun i hi => by
    by_contra outside
    exact mem_compl.1 (mem_words.1 hi) (mem_image_of_mem _ (mem_compl.2 outside))
  refine ⟨H.reverse.words (Kᶜ.image H.input)ᶜ, ?_, (mixed.mono (altOn_mono whole)).map fun g hg => ?_⟩
  · rw [words_compl, compl_compl, card_words, ← mul_assoc]
    exact (Nat.mul_le_mul_left _ card_image_le).trans few
  · rw [← (columnwise.carries _).after_altOn, mem_after]
    simpa [mul_assoc] using hg

theorem Decomposes.round (h : Decomposes (MostlyMixed (tuples _ t) m (D * a)) A ε v) (columnwise : Columnwise H R) :
    Decomposes (MostlyMixed (tuples _ t) m D) A ε (tuples _ t R v) :=
  h.isometry _ (OrthRep.norm_map _ R) fun _ mixed => mixed.round columnwise

theorem MostlyMixed.slow (h : MostlyMixed (tuples _ t) m D v) (hb : 0 < b) (hD : 0 < D) (ht : t ≤ 2 ^ m)
    (large : 2 * m + 2 ≤ Fintype.card Pos) : Slow (m / D) v := by
  obtain ⟨K, few, mixed⟩ := h
  refine ⟨K, (Nat.le_div_iff_mul_le hD).2 (by rwa [mul_comm]), fun x y hx hy outside => ?_⟩
  have most : m + 2 ≤ #K := by
    have := (Nat.le_mul_of_pos_left _ hD).trans few
    rw [card_compl] at this
    omega
  have room : t + 2 ≤ (2 ^ b) ^ #K :=
    calc t + 2 ≤ 2 ^ (m + 2) := by rw [pow_add]; linarith [m.two_pow_pos]
      _ ≤ (2 ^ b) ^ #K := pow_mul 2 b #K ▸ Nat.pow_le_pow_right two_pos (most.trans (Nat.le_mul_of_pos_left _ hb))
  obtain ⟨g, even, maps⟩ := altOn_transitive (by rwa [Fintype.card_fin, card_word]) hx hy outside
  rw [← funext maps]
  exact (congrArg (· x) (mixed g⁻¹ (inv_mem even))).symm

end OptimalRounds.Sparse
