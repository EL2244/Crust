import LovaszSchrijver.Safe.PseudoDensity
import Shared.Probability.Fourier.Cube
import Shared.Algebra.Graphs.Multigraph
import Shared.ProofSystems.Tseitin

/-!
# A contradiction that cannot be seen locally (Lemma 5.1)

The edges that leave a set of vertices show whether it contains an odd number of violated vertices. An assignment to a set
`U` of edges is safe if it traps no violation in this way inside at most half of the vertices. On an expander, the sets
that `U` cuts off are so small that they form a group under symmetric difference. The pseudo-density is then a sum of
characters, whose marginal on `U` is a sum over this group.
-/

noncomputable section

namespace LSLowerBound
open Finset Cube ProofSystems

variable {V E : Type} [Fintype E] (G : Multigraph V E) (charge : V → ZMod 2)

/-- This is 1 if `z` violates an even number of the vertices in `S`, and -1 otherwise. -/
def violationSign (S : Finset V) (z : E → Bool) : ℝ := chi S charge * chi (G.cut S) z

theorem abs_violationSign (S : Finset V) (z : E → Bool) : |violationSign G charge S z| = 1 := by
  rw [violationSign, abs_mul, abs_chi, abs_chi, one_mul]

theorem holdsAt_of_violationSign {u : V} {z : E → Bool} (h : violationSign G charge {u} z = 1) :
    Tseitin.HoldsAt G charge u z := by
  have : chi (G.cut {u}) z = bitSign (#{e ∈ G.cut {u} | z e} : ZMod 2) := by
    rw [card_filter, Nat.cast_sum, bitSign_sum]
    exact prod_congr rfl fun e _ => by cases z e <;> simp
  rw [violationSign, this, chi_singleton, bitSign_mul_bitSign] at h
  by_contra ne
  rw [ite_eq_right fun e => ne e.symm] at h
  norm_num at h

variable [DecidableEq E]

theorem cut_symmDiff [DecidableEq V] (S T : Finset V) : G.cut (symmDiff S T) = symmDiff (G.cut S) (G.cut T) := by
  ext e
  simp only [Multigraph.mem_cut, symmDiff_def, sup_eq_union, mem_union, mem_sdiff]
  grind

theorem violationSign_symmDiff [DecidableEq V] (S T : Finset V) (z : E → Bool) :
    violationSign G charge (symmDiff S T) z = violationSign G charge S z * violationSign G charge T z := by
  simp only [violationSign, cut_symmDiff, ← chi_mul_chi]
  ring

/-- Averaging over the coordinates outside `U` kills the characters that involve them. -/
theorem ex_chi_outside (A U : Finset E) (z : E → Bool) :
    ((unif (E → Bool)).ex fun z' => chi A fun e => if e ∈ U then z e else z' e) = if A ⊆ U then chi A z else 0 := by
  unfold chi
  rw [unif_pi, Law.ex_pi_prod_finset _ A fun e b => bitSign (if e ∈ U then z e else b)]
  split_ifs with h
  · exact prod_congr rfl fun e he => by simp [h he]
  · obtain ⟨e, he, hU⟩ := not_subset.1 h
    exact prod_eq_zero he (by simp only [ite_eq_right hU, ex_unif_bitSign])

variable [Fintype V]

/-- The sets of at most half of the vertices that `U` cuts off. -/
def cutOff (U : Finset E) : Finset (Finset V) := {S | 2 * #S ≤ Fintype.card V ∧ G.cut S ⊆ U}

variable {G} {h : ℝ} {U : Finset E} {S T : Finset V}

theorem mem_cutOff : S ∈ cutOff G U ↔ 2 * #S ≤ Fintype.card V ∧ G.cut S ⊆ U := by simp [cutOff]

theorem card_le_of_mem_cutOff (expands : G.IsEdgeExpander h) (hS : S ∈ cutOff G U) : h * #S ≤ #U :=
  (expands S (mem_cutOff.1 hS).1).trans (Nat.cast_le.2 (card_le_card (mem_cutOff.1 hS).2))

theorem symmDiff_mem_cutOff [DecidableEq V] (expands : G.IsEdgeExpander h) (pos : 0 < h)
    (small : 4 * #U ≤ h * Fintype.card V) (hS : S ∈ cutOff G U) (hT : T ∈ cutOff G U) : symmDiff S T ∈ cutOff G U := by
  have quarter {S} (hS : S ∈ cutOff G U) : 4 * #S ≤ Fintype.card V := by
    have := card_le_of_mem_cutOff expands hS
    exact_mod_cast le_of_mul_le_mul_left (by linarith : h * (4 * #S) ≤ h * Fintype.card V) pos
  have : #(symmDiff S T) ≤ #S + #T := (card_le_card symmDiff_le_sup).trans (card_union_le S T)
  rw [mem_cutOff, cut_symmDiff]
  exact ⟨by have := quarter hS; have := quarter hT; omega,
    Subset.trans symmDiff_le_sup (union_subset (mem_cutOff.1 hS).2 (mem_cutOff.1 hT).2)⟩

/-- **The Tseitin formula of an expander has a pseudo-density of linear degree,** whose safe assignments violate no
vertex. -/
theorem exists_pseudoDensity (expands : G.IsEdgeExpander h) (pos : 0 < h) {D : ℕ} {N : ℝ}
    (hD : 4 * D ≤ h * Fintype.card V) (hN : 2 ^ Fintype.card V ≤ N) (two : 2 ≤ Fintype.card V) :
    ∃ P : PseudoDensity E D N, ∀ u z, P.Safe (G.cut {u}) z → Tseitin.HoldsAt G charge u z := by
  classical
  refine ⟨{
    ν := fun z => ∑ S with 2 * #S ≤ Fintype.card V, violationSign G charge S z
    Safe := fun U z => ∀ S ∈ cutOff G U, violationSign G charge S z = 1
    bounded := fun z => ?bounded
    safe_empty := fun z S hS => ?empty
    safe_congr := fun same safe S hS => by
      rw [← safe S hS, violationSign, violationSign, chi_congr fun e he => same e ((mem_cutOff.1 hS).2 he)]
    safe_mono := fun sub safe S hS => safe S (mem_cutOff.2 ((mem_cutOff.1 hS).imp_right (·.trans sub)))
    marginal := fun U hU => ⟨#(cutOff G U), Nat.one_le_cast.2 (card_pos.2 ⟨∅, by simp [mem_cutOff]⟩), fun z => ?marginal⟩ },
    fun u z safe => holdsAt_of_violationSign G charge (safe {u} (by simpa [mem_cutOff] using two))⟩
  case bounded =>
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hN)
    simp only [abs_violationSign, sum_const, nsmul_one]
    exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset
  case empty =>
    obtain rfl : S = ∅ := by
      by_contra ne
      have : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 (nonempty_iff_ne_empty.2 ne))
      exact (mul_pos pos this).not_ge (by simpa using card_le_of_mem_cutOff expands hS)
    simp [violationSign]
  case marginal =>
    trans ∑ S ∈ cutOff G U, violationSign G charge S z
    · simp only [Law.ex_sum, violationSign, Law.ex_const_mul, ex_chi_outside, mul_ite, mul_zero]
      rw [← sum_filter, filter_filter, cutOff]
    split_ifs with safe
    · rw [sum_congr rfl safe, sum_const, nsmul_one]
    -- A set that traps a violation permutes the group and changes the sign of every term.
    push Not at safe
    obtain ⟨T, hT, traps⟩ := safe
    have closed (S) := symmDiff_mem_cutOff (T := S) expands pos (le_trans (by gcongr) hD) hT
    have : violationSign G charge T z * ∑ S ∈ cutOff G U, violationSign G charge S z =
        ∑ S ∈ cutOff G U, violationSign G charge S z := by
      rw [mul_sum]
      exact sum_nbij' (symmDiff T) (symmDiff T) closed closed (fun _ _ => symmDiff_symmDiff_cancel_left ..)
        (fun _ _ => symmDiff_symmDiff_cancel_left ..) fun S _ => (violationSign_symmDiff ..).symm
    by_contra ne
    exact traps (mul_right_cancel₀ ne (this.trans (one_mul _).symm))

end LSLowerBound
