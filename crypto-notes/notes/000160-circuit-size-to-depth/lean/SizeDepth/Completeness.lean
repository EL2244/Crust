import SizeDepth.Definitions
import Shared.Complexity.Classes.Membership
import Shared.Complexity.Classes.RecognizedNumbers
import Shared.Complexity.Machines.TQBF
import Shared.Complexity.PolyTime

/-!
# QBF is complete for PSPACE

A lower bound would be cheap if our language were harder than the usual one. So we check that it is the standard complete
problem. The library proves the theorem of Stockmeyer and Meyer for formulas whose variables are numbered in the order of their
quantifiers, and we translate in both directions. The lower bounds do not use this file.
-/

noncomputable section

namespace SizeDepth

open Complexity ProofSystems

namespace QuantifiedFormula

/-- A variable can be known by the place of its quantifier. -/
theorem holds_iff_by_place (matrix : CNF (Binary ℕ)) {qs : List (Bool × Binary ℕ)} (distinct : (qs.map Prod.snd).Nodup)
    (a : Binary ℕ → Bool) : Holds matrix qs a ↔
      Quantified (qs.map Prod.fst) fun x => matrix.Holds fun v => x.getD ((qs.map Prod.snd).idxOf v) (a v) := by
  induction qs generalizing a with
  | nil => rfl
  | cons qv qs ih =>
    obtain ⟨q, v⟩ := qv
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.1 distinct
    have rest (b : Bool) : Holds matrix qs (Function.update a v b) ↔ Quantified (qs.map Prod.fst) fun x =>
        matrix.Holds fun w => (b :: x).getD ((v :: qs.map Prod.snd).idxOf w) (a w) := by
      refine (ih distinct _).trans <| quantified_congr fun x length => iff_of_eq <| congrArg _ <| funext fun w => ?_
      by_cases same : v = w
      · simp [← same, List.idxOf_eq_length fresh, length]
      · simp [List.idxOf_cons, beq_false_of_ne same, Ne.symm same]
    cases q
    exacts [exists_congr rest, forall_congr' rest]

/-- Each name is replaced by the place of its quantifier. -/
def numbered (Φ : QuantifiedFormula) : List Bool × CNF ℕ :=
  (Φ.1.map Prod.fst, Φ.2.map fun C => C.map fun l => ((Φ.1.map Prod.snd).idxOf l.1, l.2))

theorem numbered_mem_TQBF {Φ : QuantifiedFormula} (closed : Φ.IsClosed) :
    Φ.numbered ∈ TQBF ↔ Holds Φ.2 Φ.1 fun _ => false := by
  rw [holds_iff_by_place _ closed.1]
  refine quantified_congr fun x _ => ?_
  simp only [numbered, CNF.Holds, Clause.Holds, List.forall_mem_map]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- The numbers become names, and the variables without a quantifier are set to false. -/
def named (F : List Bool × CNF ℕ) : QuantifiedFormula :=
  ((List.range F.1.length).map fun i => (F.1.getD i false, ⟨i⟩),
    (F.2.filter fun C => ∀ l ∈ C, l.1 < F.1.length ∨ l.2 = true).map fun C =>
      (C.filter fun l => l.1 < F.1.length).map fun l => (⟨l.1⟩, l.2))

theorem isClosed_named (F : List Bool × CNF ℕ) : (named F).IsClosed := by
  simp only [IsClosed, named, List.map_map, List.forall_mem_map]
  exact ⟨List.nodup_range.map fun _ _ => Binary.mk.inj, fun C _ l bound =>
    List.mem_map.2 ⟨l.1, by simpa using (List.mem_filter.1 bound).2, rfl⟩⟩

theorem holds_named (F : List Bool × CNF ℕ) : (Holds (named F).2 (named F).1 fun _ => false) ↔ F ∈ TQBF := by
  have kinds : (named F).1.map Prod.fst = F.1 := List.ext_getElem (by simp [named]) fun i _ lt => by simp [named, lt]
  have place {i : ℕ} (lt : i < F.1.length) : ((named F).1.map Prod.snd).idxOf ⟨i⟩ = i := by
    simpa [named] using (isClosed_named F).1.idxOf_getElem i (by simpa [named])
  rw [holds_iff_by_place _ (isClosed_named F).1, kinds]
  refine quantified_congr fun x length => ?_
  generalize (named F).1.map Prod.snd = names at place
  simp only [named, CNF.Holds, Clause.Holds, List.forall_mem_map]
  simp only [List.mem_map, exists_exists_and_eq_and, List.mem_filter, decide_eq_true_eq, and_imp]
  refine forall₂_congr fun C _ => ?_
  grind

end QuantifiedFormula

open QuantifiedFormula

theorem encode_mem_QBF (Φ : QuantifiedFormula) : encode Φ ∈ QBF ↔ Φ.IsClosed ∧ Holds Φ.2 Φ.1 fun _ => false :=
  Function.Injective.mem_set_image encode_injective

/-- **QBF is complete for PSPACE.** -/
theorem qbf_pspace_complete : QBF ∈ PSPACE ∧ HardFor PSPACE QBF := by
  refine ⟨mem_PSPACE_iff.2 ?_, hardFor_PSPACE_TQBF.trans ⟨fun F => encode (named F), by polytime, fun F => ?_⟩⟩
  · let read (x : List Bool) : QuantifiedFormula := (ofPrefix QuantifiedFormula x).getD ([], [])
    have reads : PTime enc read := by dsimp only [read]; polytime
    have wellFormed : PDec enc fun x => encode (read x) = x ∧ (read x).IsClosed := by polytime
    have translate : PTime enc fun x => (read x).numbered := by polytime
    refine (wellFormed.space.and (spaceDec_TQBF.pull _ translate)).congr fun x => ⟨?_, ?_⟩
    · rintro ⟨Φ, ⟨closed, holds⟩, rfl⟩
      rw [show read (encode Φ) = Φ by simp only [read, ofPrefix_encode, Option.getD_some]]
      exact ⟨⟨rfl, closed⟩, (numbered_mem_TQBF closed).2 holds⟩
    · exact fun ⟨⟨code, closed⟩, holds⟩ => ⟨read x, ⟨closed, (numbered_mem_TQBF closed).1 holds⟩, code⟩
  · rw [encode_mem_QBF, holds_named, and_iff_right (isClosed_named F)]

end SizeDepth
