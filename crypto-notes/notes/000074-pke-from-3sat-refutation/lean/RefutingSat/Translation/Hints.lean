import RefutingSat.Hints.Problem
import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.Paper.Translation.Assumptions

/-!
# Our hint problem is that of *Three XORs*

Its security theorem writes an instance as one string, and counts outcomes where we use distributions.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Bridges
open ThreeXors (prob pairs tuples nth)
open ThreeXors.Paper (Description hintString ofHintString)

/-- A solver has the same probability of success in both forms. -/
theorem success_on_strings {M r : ℕ} [NeZero M] (A : Fin (r + 1) → ThreeXors.InFull.HintInstance M (M ^ 3) → F2)
    (ρ : PublicCircuit M) (x : Str M) :
    (prob (pairs (List.finRange (r + 1)) (tuples (tuples (ThreeXors.bits M) 2) M)) fun (ω, z) =>
      A ω (ThreeXors.InFull.hintInstance (n := M) (s := M ^ 3) ρ.flatten x z) = nth (k := M) x 0 : ℚ) =
      (unif _).ex fun ω => (hints (labels ρ x) x).pr fun Y => A ω (hintString (ρ, Y)) = x 0 := by
  rw [hints_eq]
  refine (((describes_finRange (r + 1)).pairs (((describes_bits M).tuples_unif 2).tuples_unif M)).prob_eq _).trans <|
    (Law.pr_prod ..).trans <| Law.ex_congr _ fun ω => Law.pr_congr (unif (Fin M → F2 → Str M)) fun z =>
      iff_of_eq (congrArg₂ (A ω · = ·) ?_ (dite_eq_left (NeZero.pos M)))
  refine (ThreeXors.Paper.hintString_hintInstance ρ x z).symm.trans (congrArg (fun Y => hintString (ρ, Y)) ?_)
  exact funext₃ fun i b j => (ite_apply (b = x i) (labels ρ x i) (z i b) j).symm

/-- The condition (Hint) of the security theorem is Definition 7.3. -/
theorem hintIsHard_iff {u L : ℕ} : HintIsHard u L ↔ Generic.HintIsHard u L := by
  refine not_congr ⟨fun ⟨r, A, size, finds⟩ => ?_, fun ⟨r, A, size, finds⟩ => ?_⟩
  · refine ⟨r, fun ω y _ => A ω (ofHintString y),
      fun ω => (hasCircuit_unit_iff _).2 ((size ω).comp_proj ThreeXors.Paper.isProj_ofHintString),
      fun (c : Str _) (x : Str _) => ?_⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ : PublicCircuit _, ρ.flatten = c := ⟨_, Description.flatten_ofString c⟩
    refine (Rat.cast_le (K := ℝ)).1 (le_of_le_of_eq ?_ (success_on_strings (fun ω y => A ω (ofHintString y)) ρ x).symm)
    simp only [ThreeXors.Paper.ofHintString_hintString]
    exact le_of_eq_of_le (by push_cast; rfl) (finds ρ x)
  · refine ⟨r, fun ω y => A ω (hintString y) (), fun ω => ?_, fun ρ x => ?_⟩
    · exact ((hasCircuit_unit_iff fun y => A ω y ()).1 (size ω)).comp_proj ThreeXors.Paper.selects_hintString.isProj
    · exact le_of_eq_of_le (by push_cast; rfl)
        (((Rat.cast_le (K := ℝ)).2 (finds ρ.flatten x)).trans_eq (success_on_strings (A · · ()) ρ x))

end RefutingSat
