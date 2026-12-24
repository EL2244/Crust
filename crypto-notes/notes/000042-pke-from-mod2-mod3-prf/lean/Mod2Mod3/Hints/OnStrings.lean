import Mod2Mod3.Statements
import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.Paper.Translation.Assumptions

/-! # An instance as one string

In the proofs of Three XORs a solver reads an instance of the hint problem as one string of bits. Reordering the bits takes no gates,
so hardness in that sense, `Generic.HintIsHard`, gives hardness in the sense of our statement. -/

namespace Mod2Mod3
open Complexity Cryptography Bridges ThreeXors.Paper

variable {n s : ℕ}

/-- The instance that a string stands for. -/
def readInstance (w : Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2) :
    Description n s (n * n) × (Fin n → F2 → Str n) :=
  (.ofString fun i => w (.inl i), fun i b j => w (.inr (i, b, j)))

theorem isProj_readInstance : IsProj (readInstance (n := n) (s := s)) := by
  unfold readInstance Description.ofString
  fun_prop

theorem readInstance_hintInstance (c : Str (4 * (n + s + n * n) ^ 2)) (x : Str n) (z : Fin n → F2 → Str n) :
    readInstance (ThreeXors.InFull.hintInstance (n := n) (s := s) c x z) = hintInstance (.ofString c) x z := by
  have written := hintString_hintInstance (.ofString c) x z
  rw [Description.flatten_ofString] at written
  exact written ▸ Prod.ext (congrArg Description.ofString (Description.flatten_ofString c)) rfl

theorem HintIsHard.of_strings {y L : ℕ} (hard : Generic.HintIsHard y L) : HintIsHard y L := by
  intro r A size
  by_contra! solves
  refine hard ⟨r, fun j w _ => A j (readInstance w),
    fun j => (hasCircuit_unit_iff _).2 ((size j).comp_proj isProj_readInstance), fun c x => (Rat.cast_le (K := ℝ)).1 ?_⟩
  refine le_of_eq_of_le (by push_cast; rfl) ((solves (.ofString c) x).trans_eq ?_)
  refine Eq.trans ?_ (((describes_finRange (r + 1)).pairs (((describes_bits _).tuples_unif 2).tuples_unif _)).prob_eq _).symm
  refine (unif (Fin (r + 1))).ex_congr fun j => (unif (Fin (2 ^ y) → F2 → Str (2 ^ y))).pr_congr fun z => iff_of_eq ?_
  have first : ThreeXors.nth x 0 = x 0 := dite_eq_left (Nat.two_pow_pos y)
  exact (congrArg₂ (A j · = ·) (readInstance_hintInstance c x z) first).symm

end Mod2Mod3
