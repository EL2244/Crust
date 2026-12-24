import Mathlib
import ThreeXors.Statements
import ThreeXors.GeneralTheorem

/-! # Proof of the main theorem

This is the proof of Theorem 10.2, as in Section 29.6. One-wayness gives a local generator and a hard hint problem
(`ThreeObjects`), and these two give public keys (`GeneralTheorem`). -/
open scoped Classical

namespace ThreeXors

/-- The main theorem holds for every balanced predicate. -/
theorem main_theorem_for_balanced : MainTheoremForBalanced := by
  intro k d P hd balanced
  -- Theorem 11.3(a) asks for a generator of locality 60dk with some constant advantage 1/e,
  obtain ⟨e, he, general⟩ := GeneralTheorem.from_local_generator (60 * d * k) (4 * d) (by omega)
  obtain ⟨polynomial_case, subexponential_case⟩ := general 6
  -- and one-wayness gives such a generator for every e, with a hard hint problem (Corollaries 15.5 and 16.7).
  obtain ⟨polynomial_objects, subexponential_objects⟩ := ThreeObjects.generator_and_hint_problem k d e P hd he balanced
  constructor
  · intro one_way
    obtain ⟨generator, hint⟩ := polynomial_objects one_way
    exact polynomial_case generator hint
  · intro s hs one_way
    obtain ⟨s', r, hs', hr, generator, hint⟩ := subexponential_objects s hs one_way
    exact subexponential_case s' r hs' hr generator hint

/-- The constants in `ThreeObjectsGive` cannot be chosen so that its hypothesis fails. If the function is one-way, then
the three objects do not give a false conclusion. -/
theorem three_objects_can_exist {k d : ℕ} {P : Bits (Fin k) → Fin 2} (hd : 0 < d) (balanced : IsBalanced P)
    (one_way : ∀ j, GoldreichOneWay P d (polynomialSize j)) :
    ¬Pke.Schemes.ThreeObjectsGive fun (_ : Unit) _ _ => False := by
  intro empty
  have general : Schemes.FromLocalGenerator False False :=
    Schemes.fromLocalGenerator_of_levels (GeneralTheorem.local_generator_suffices empty)
      (fun _ h => (h 0).elim fun N h => h N le_rfl) fun _ _ N _ h => h N le_rfl
  obtain ⟨e, he, general⟩ := general (60 * d * k) (4 * d) (by omega)
  obtain ⟨generator, hint⟩ := (ThreeObjects.generator_and_hint_problem k d e P hd he balanced).1 one_way
  exact (general 6).1 generator hint

/-- The predicate of the title is 1 on 16 of its 32 inputs. -/
theorem triSumAnd_is_balanced : IsBalanced triSumAnd := by
  have count : (((bits 5).filter fun z => decide (triSumAnd z = 1)).length : Rat) / (bits 5).length = 1 / 2 := by
    decide +kernel
  refine Eq.trans ?_ count
  unfold prob
  congr
  funext z
  congr

/-- **Theorem 10.2: public-key encryption from three XORs and an AND gate.** -/
theorem main_theorem : MainTheorem :=
  fun d hd => main_theorem_for_balanced 5 d triSumAnd hd triSumAnd_is_balanced

end ThreeXors
