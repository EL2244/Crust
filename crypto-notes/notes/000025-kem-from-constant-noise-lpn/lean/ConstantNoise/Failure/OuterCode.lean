import ConstantNoise.Simulation.Messages
import Shared.Complexity.Bits.Basic

/-!
# The outer code

Three symbols determine the Reed–Solomon word, and with it the cosets of all six. Since the lower parts add to zero,
five symbols determine the message.
-/

noncomputable section
namespace ConstantNoise.Failure
open Complexity

/-- Two words of the Reed–Solomon code that agree at three of the six points are equal. -/
theorem reedSolomon_unique {u u' : Fin 3 → Str 10} {g : Fin 3 → Fin 6} (distinct : g.Injective)
    (agree : ∀ i, reedSolomon u (g i) = reedSolomon u' (g i)) (h : Fin 6) : reedSolomon u h = reedSolomon u' h := by
  have low (r : Fin 3 → F1024) := Lagrange.degree_interpolate_lt (s := .univ) r (points_injective (by norm_num)).injOn
  simp only [reedSolomon, element.symm.apply_eq_iff_eq] at agree ⊢
  rw [Polynomial.eq_of_degrees_lt_of_eval_index_eq _ ((points_injective (by norm_num)).comp distinct).injOn (low _) (low _)
    fun i _ => agree i]

theorem reread_halves (t : Str 20) (y : Str 10) (i : Fin 30) :
    (reread (t, y) : Symbol) i = if h : i.val < 20 then t ⟨i, h⟩ else y ⟨i - 20, by omega⟩ := by
  rw [reread, ofBits_str, Tape.take_apply, tape_prod, show bitLength (Str 20) = 20 from rfl, tape_str, tape_str]
  split_ifs <;> first | rfl | omega

theorem symbols_eq (m : Message) : ∃ t : Fin 6 → Str 20, ∑ g, t g = 0 ∧ ∀ g, symbols m g = reread (t g, reedSolomon m.2 g) :=
  ⟨Fin.snoc m.1 (∑ i, m.1 i), by
    simp only [Fin.sum_univ_castSucc (n := 5), Fin.snoc_castSucc, Fin.snoc_last]; exact LinearBits.add_self _, fun _ => rfl⟩

variable {m m' : Message}

/-- Messages that agree in three symbols agree in all cosets. -/
theorem sameCoset_of_three {g : Fin 3 → Fin 6} (distinct : g.Injective) (agree : ∀ i, symbols m (g i) = symbols m' (g i))
    (h : Fin 6) : SameCoset (symbols m' h) (symbols m h) := by
  obtain ⟨t, -, e⟩ := symbols_eq m
  obtain ⟨t', -, e'⟩ := symbols_eq m'
  have same : reedSolomon m.2 h = reedSolomon m'.2 h := reedSolomon_unique distinct (fun i => funext fun j => by
    simpa [e, e', reread_halves] using congrFun (agree i) (j.natAdd 20)) h
  intro i upper
  rw [e, e', reread_halves, reread_halves, dite_eq_right (by omega), dite_eq_right (by omega), same]

/-- Messages that agree in five symbols are equal. -/
theorem eq_of_five {g : Fin 5 → Fin 6} (distinct : g.Injective) (agree : ∀ i, symbols m (g i) = symbols m' (g i)) : m = m' := by
  suffices same : symbols m = symbols m' from
    (messageInput_inj.1 (by rw [messageInput, messageInput, same] : messageInput 0 0 m = messageInput 0 0 m')).2.2
  funext h i
  by_cases upper : 20 ≤ i.val
  · exact sameCoset_of_three (distinct.comp (Fin.castAdd_injective 3 2)) (fun _ => agree _) h i upper
  by_cases chosen : h ∈ Set.range g
  · obtain ⟨j, rfl⟩ := chosen
    rw [agree]
  have all : Function.Bijective (Fin.cons h g : Fin 6 → Fin 6) :=
    Finite.injective_iff_bijective.1 (Fin.cons_injective_of_injective chosen distinct)
  have parity (m : Message) : symbols m h i + ∑ j, symbols m (g j) i = 0 := by
    obtain ⟨t, zero, e⟩ := symbols_eq m
    have reordered := all.sum_comp fun h => symbols m h i
    rw [Fin.sum_univ_succ] at reordered
    simp only [Fin.cons_zero, Fin.cons_succ] at reordered
    rw [reordered]
    simp only [e, reread_halves, dite_eq_left (not_le.1 upper)]
    exact (Finset.sum_apply _ _ _).symm.trans (congrFun zero _)
  simpa only [agree, add_left_inj] using (parity m).trans (parity m').symm

end ConstantNoise.Failure
