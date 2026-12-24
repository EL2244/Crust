import GoldreichFromLpn.Predicate.Blocks
import Shared.Probability.Basic

/-! # The predicate is balanced

So are its three ingredients, and composition preserves balance. -/

namespace GoldreichFromLpn
open Complexity Cryptography Finset

variable {a b t T : ℕ}

theorem balanced_iff {f : Str t → F2} : Balanced f ↔ law f = unif F2 := by
  refine ⟨fun h => ?_, fun h => by simpa [Balanced] using pr_eq_of_unif h 1⟩
  rw [law, Law.map_eq_bernoulliBit, h, bernoulliBit_half]

/-- A function is balanced if adding some fixed string always changes its value. -/
theorem Balanced.of_shift {f : Str t → F2} (d : Str t) (flips : ∀ z, f (z + d) = 1 ↔ ¬f z = 1) : Balanced f := by
  have shifted := pr_unif_comp (law_add_right d) (f · = 1)
  simp only [flips, Law.pr_not] at shifted
  rw [Balanced]
  linarith

theorem Balanced.compose {f : Str a → F2} {g : Str b → F2} (hf : Balanced f) (hg : Balanced g) :
    Balanced (compose f g) := by
  rw [balanced_iff] at hf hg ⊢
  have parts : law (part : Str (a * b) → Fin a → Str b) = unif _ :=
    law_bijective ((finProdFinEquiv.symm.arrowCongr (Equiv.refl F2)).trans (Equiv.curry ..)).bijective
  have values : (law fun (z : Fin a → Str b) i => g (z i)) = unif _ := by rw [law_pi_eq_pi fun _ => g, hg, unif_fun]
  exact (law_comp parts fun z => f fun i => g (z i)).trans ((law_comp values f).trans hf)

theorem balanced_parity (pos : 0 < t) : Balanced (parity t) :=
  .of_shift (Pi.single ⟨0, pos⟩ 1) fun z => by
    rw [← F2.add_one_eq_one_iff]
    simp [parity, sum_add_distrib]

theorem balanced_sortTree (h : ℕ) : Balanced (sortTree h) :=
  sortTree_induction (P := fun _ _ g => Balanced g) (.of_shift 1 fun _ => F2.add_one_eq_one_iff)
    (fun _ _ _ ih => .compose (.of_shift (indicator {0, 2}) (by decide +kernel)) ih) h

/-- An odd number of votes has a strict majority. -/
theorem maj_eq_iff (odd : Odd T) {v : Str T} {y : F2} : maj T v = y ↔ T < 2 * #{i | v i = y} := by
  have total : #{i | v i = 1} + #{i | v i = 0} = T := by
    simpa [F2.ne_one_iff] using card_filter_add_card_filter_not (s := univ) fun i => v i = 1
  obtain ⟨q, hq⟩ := odd
  rcases F2.eq_zero_or_one y with rfl | rfl
  · simp only [maj, ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · simp [maj]

theorem balanced_maj (odd : Odd T) : Balanced (maj T) :=
  .of_shift 1 fun z => by simp [F2.ne_one_iff, maj_eq_iff odd (y := 0), maj_eq_iff odd (v := z + 1)]

theorem balanced_vote (h : ℕ) (odd : Odd T) : Balanced (vote h T) := (balanced_maj odd).compose (balanced_sortTree h)

end GoldreichFromLpn
