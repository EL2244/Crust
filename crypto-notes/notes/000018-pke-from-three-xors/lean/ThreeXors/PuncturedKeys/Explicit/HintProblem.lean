import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-! # The hint problem is universal

A solver for the hint problem solves every generalized hint problem whose map has a small circuit (Lemma 12.43(d)). This
file says so for bit strings. Only other papers need it, for use with other assumptions. -/

open scoped Classical

noncomputable section

namespace Generic
open ThreeXors

/-- The generalized hint problem of φ, with a parameter of p bits, v + 1 hidden bits and labels of M bits, is solved in
size Z. -/
def PlantedSolved {p v M : Nat} (φ : Bits (Fin p ⊕ Fin (v + 1)) → Bits (Fin (v + 1) × Fin M)) (Z : Nat) : Prop :=
  ∃ (r : Nat) (S : Fin (r + 1) → Bits (Fin p ⊕ Fin (v + 1) × Fin 2 × Fin M) → Bits Unit),
    (∀ ω, HasCircuit (S ω) Z) ∧ ∀ ρ x, 1 / 2 + 1 / (Z : Rat) ≤
      prob (pairs (List.finRange (r + 1)) (tuples (tuples (bits M) 2) (v + 1))) fun (ω, z) =>
        S ω (Sum.elim ρ fun (a, b, j) => if b = x a then φ (Sum.elim ρ x) (a, j) else z a b j) () = x 0

end Generic

namespace Pke.GeneralProof

/-- A solver for the hint problem with M hidden bits and s gates also solves the generalized hint problem of φ, if φ and
its parameter fit into s gates. -/
theorem hint_is_universal (p v M T s Z : ℕ) (φ : (Fin p ⊕ Fin (v + 1) → F2) → Fin (v + 1) × Fin M → F2)
    (circuit : ThreeXors.HasCircuit φ T) (few : v + 1 ≤ M) (small : T + p ≤ s) (solved : ThreeXors.HintSolved M s Z) :
    Generic.PlantedSolved φ Z := by
  -- Regroup the arguments and values of φ, which needs no gates.
  let labels (ρ : Fin p → F2) (x : Fin (v + 1) → F2) (a : Fin (v + 1)) (j : Fin M) : F2 := φ (Sum.elim ρ x) (a, j)
  have join : IsProj fun q : (Fin p → F2) × (Fin (v + 1) → F2) => (Sum.elim q.1 q.2 : _ → F2) :=
    .pi fun i => by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have split : IsProj fun (y : Fin (v + 1) × Fin M → F2) a j => y (a, j) := by fun_prop
  have hlabels : HasCirc (fun q : (Fin p → F2) × (Fin (v + 1) → F2) => labels q.1 q.2) T :=
    (((split.hasCirc (s := 0)).comp ((ThreeXors.Split.circ_iff.1 circuit).comp_proj join))).mono (by omega)
  -- The solver for the hint problem gives a family A of solvers for these labels.
  obtain ⟨Ω, _, _, A, hA, finds⟩ := Kdm.Coord.Finds.of_hintSolved (LongLabels.hintSolved_back' solved) hlabels
    (by simpa using few) (by simpa using small) 0
  -- Number the members of the family, and let each read its instance from one string.
  obtain ⟨r, ⟨e⟩⟩ := exists_fin_equiv Ω
  let S (ω : Fin (r + 1)) (y : Fin p ⊕ Fin (v + 1) × F2 × Fin M → F2) : F2 :=
    A (e ω) (fun i => y (.inl i), fun a b j => y (.inr (a, b, j)))
  refine ⟨r, fun ω y _ => S ω y,
    fun ω => ThreeXors.Bridge.hasCircuit (hasCircuit_unit_iff.2 ((hA (e ω)).comp_proj (by fun_prop) : HasCirc (S ω) Z)),
    fun ρ x => ?_⟩
  -- This does not change the probability of success.
  have coins := (enum_finRange (r + 1)).pairs (enum_full (α := Fin (v + 1) → F2 → Fin M → F2)
    (((ThreeXors.full_bits M).tuples 2).tuples (v + 1)))
  have wins := finds ρ x
  simp only [ne_eq, Law.pr_not] at wins
  rw [← law_bijective (e.bijective.prodMap Function.bijective_id), pr_law] at wins
  refine (Rat.cast_le (K := ℝ)).1 (le_of_le_of_eq ?_ (coins.prob _).symm)
  refine (le_trans (le_of_eq (by push_cast; ring)) (sub_le_comm.1 wins)).trans_eq ?_
  refine congrArg _ (funext fun q => congrArg (fun Y => A (e q.1) (ρ, Y) = x 0) ((Kdm.Coord.plant_two ..).trans ?_))
  funext a b j
  by_cases selected : b = x a
  · exact (congrFun (ite_eq_left selected) j).trans (ite_eq_left selected).symm
  · exact (congrFun (ite_eq_right selected) j).trans (ite_eq_right selected).symm

end Pke.GeneralProof
