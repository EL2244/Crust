import BackdooredHashes.Definitions
import Shared.Cryptography.Ideal.RandomOracle

/-!
# A parity that has not been read can only be guessed

The probabilistic half of Proposition 10.1. An algorithm that can read only half of the points of some disjoint sets of
equal size, and announces the parity of a random oracle on each set, is wrong about a quarter of them.
-/

noncomputable section
namespace BackdooredHashes.LowerBound
open Cryptography Finset

variable {N m : ℕ} [NeZero m] {α : Type}

/-- The parity of a table on a set of inputs is the XOR of the first bits of its values there. -/
def parity (h : Table N m) (A : Finset (Fin N)) : Bit := ∑ a ∈ A, h a 0

theorem parity_xorCombiner (H : Fin 2 → Table N m) (A : Finset (Fin N)) :
    parity (xorCombiner H) A = parity (H 0) A + parity (H 1) A := sum_add_distrib

theorem parity_sdiff (h : Table N m) {A' A : Finset (Fin N)} (sub : A' ⊆ A) :
    parity h (A \ A') = parity h A - parity h A' := sum_sdiff_eq_sub sub

/-- If some point of `A` is not among those that were read, then the parity on `A` is still uniform. -/
theorem pr_ne_parity_of_unread (known : Table N m) {read : List (Fin N)} {A : Finset (Fin N)} {a : Fin N} (ha : a ∈ A)
    (unread : a ∉ read) (guess : Bit) :
    ((unif (Table N m)).pr fun h => guess ≠ parity (fun x => if x ∈ read then known x else h x) A) = 1 / 2 := by
  let P (h : Table N m) : Bit := parity (fun x => if x ∈ read then known x else h x) A
  let change : Table N m := fun x _ => if x = a then 1 else 0
  have flips (h : Table N m) : P (h + change) = P h + 1 := by
    have term (x : Fin N) : (if x ∈ read then known x else (h + change) x) 0 =
        (if x ∈ read then known x else h x) 0 + if x = a then 1 else 0 := by
      by_cases hx : x ∈ read
      · simp [hx, show x ≠ a from fun e => unread (e ▸ hx)]
      · simp [hx, change]
    simp only [P, parity, term, sum_add_distrib]
    simp [ha]
  have other : ∀ u v : Bit, u ≠ v + 1 ↔ ¬u ≠ v := by decide
  have same := pr_unif_comp (law_add_right change) fun h => guess ≠ P h
  rw [Law.pr_congr _ fun h => by rw [flips, other], Law.pr_not] at same
  linarith

/-- A guess at the parity on `A` is wrong half of the time, unless all of `A` has been read. -/
theorem le_pr_ne_parity (W : QueryAlg (Fin N) (Word m) α) (guess : α → Bit) (A : Finset (Fin N)) :
    (1 - (unif (Table N m)).pr fun RO => A ⊆ (W.asked RO).toFinset) / 2 ≤
      (unif (Table N m)).pr fun RO => guess (W.run RO) ≠ parity RO A := by
  rw [← Law.pr_not, Law.pr_eq, Law.pr_eq, ← Law.ex_div_const,
    W.ex_resample fun out _ RO => if guess out ≠ parity RO A then 1 else 0]
  refine Law.ex_mono _ fun RO => ?_
  rw [← Law.pr_eq]
  by_cases all : A ⊆ (W.asked RO).toFinset
  · rw [ite_eq_right (not_not.2 all), zero_div]
    exact Law.pr_nonneg _ _
  · obtain ⟨a, ha, unread⟩ := not_subset.1 all
    rw [ite_eq_left all]
    exact (pr_ne_parity_of_unread RO ha (mt List.mem_toFinset.2 unread) _).ge

open Function in
/-- With queries for only half of the points of `r` disjoint sets of size `L`, the guess at the parity on a random one
of them is wrong with probability at least `1 / 4`. -/
theorem quarter_le_pr_ne_parity {r L : ℕ} [NeZero r] (hL : 0 < L) {A : Fin r → Finset (Fin N)}
    (disjoint : Pairwise (Disjoint on A)) (size : ∀ i, (A i).card = L) {W : QueryAlg (Fin N) (Word m) α}
    (few : ∀ RO, 2 * (W.asked RO).length ≤ r * L) (guess : α → Fin r → Bit) :
    1 / 4 ≤ (unif (Fin r)).ex fun i => (unif (Table N m)).pr fun RO => guess (W.run RO) i ≠ parity RO (A i) := by
  have half (RO : Table N m) : ((unif (Fin r)).pr fun i => A i ⊆ (W.asked RO).toFinset) ≤ 1 / 2 := by
    rw [pr_unif, Fintype.card_fin, div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos r)) two_pos, one_mul]
    set read := univ.filter fun i => A i ⊆ (W.asked RO).toFinset
    have points : read.card * L ≤ (W.asked RO).length := calc
      _ = (read.biUnion A).card := by rw [card_biUnion fun i _ j _ ne => disjoint ne]; simp [size]
      _ ≤ (W.asked RO).toFinset.card := card_le_card (biUnion_subset.2 fun i hi => (mem_filter.1 hi).2)
      _ ≤ _ := List.toFinset_card_le _
    exact_mod_cast Nat.le_of_mul_le_mul_right (show read.card * 2 * L ≤ r * L by linarith [few RO]) hL
  have average : ((unif (Fin r)).ex fun i => (unif (Table N m)).pr fun RO => A i ⊆ (W.asked RO).toFinset) ≤ 1 / 2 :=
    (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ half)
  refine le_trans ?_ (Law.ex_mono _ fun i => le_pr_ne_parity W (guess · i) (A i))
  rw [Law.ex_div_const, Law.ex_sub, Law.ex_const]
  linarith

end BackdooredHashes.LowerBound
