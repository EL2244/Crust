import WalkingOut.ComputationalWalks.Protocol
import WalkingOut.Staircases.RecipeCircuits

/-!
# One run of a computational walk has small circuits

Each step applies one of the maps to every entry of a list, or selects the entry `u*`.
-/

namespace WalkingOut.WalkMaps
open Complexity Cryptography
variable {a s c m D R P T T₀ Z j t : ℕ} {W : WalkMaps a s c} {O : GateSet}

namespace Sized
variable (sized : W.Sized O R P T Z)
include sized

theorem len_string : len (Str s) ≤ Z := by simpa using sized.short.2.1

/-- Sampling the result of one move. -/
theorem moved (j_pos : 1 ≤ j) (j_le : j ≤ T) (t_pos : 1 ≤ t) (t_le : t ≤ R) :
    HasCircWith O (fun x : Str a × Str c => W.moved j t x.1 x.2) (6 * Z) :=
  (circuit_if ((sized.correct t t_pos t_le).comp_proj IsProj.id.fst)
    ((sized.fresh j (t - 1) j_pos j_le (by omega)).comp_proj IsProj.id.snd)
    (sized.miss j t j_pos j_le t_pos t_le)).mono (by linarith [sized.len_string])

/-- Sampling the results of a list of moves. -/
theorem results (j_pos : 1 ≤ j) (j_le : j ≤ T) (t_pos : 1 ≤ t) (t_le : t ≤ R) :
    HasCircWith O (W.results (D := D) j t) ((D + 1) * (6 * Z)) :=
  (HasCircWith.pi_const fun u : Fin (D + 1) => (sized.moved j_pos j_le t_pos t_le).comp_proj (.apply u)).mono (by simp)

/-- Making a list of steps. -/
theorem steps (j_pos : 1 ≤ j) (early : j < T) :
    HasCircWith O (fun x : Str s × ListCoins a c D => W.steps j x.1 x.2) ((D + 1) * Z) :=
  (HasCircWith.pi_const fun _ : Fin (D + 1) => (sized.step j j_pos early).comp_proj (by fun_prop)).mono (by simp)

/-- Alice's answer to one entry. -/
theorem respond (bit : Bool) (j_pos : 1 ≤ j) (early : j < T) :
    HasCircWith O (fun x : Str c × Str s => W.respond R bit j x.1 x.2) Z := by
  cases bit
  · exact (sized.fresh (j + 1) R j.succ_pos early le_rfl).comp_proj IsProj.id.fst
  · exact (sized.remask j j_pos early).comp_proj (IsProj.id.snd.prodMk IsProj.id.fst)

/-- Selecting the entry `u*` of a list, by testing the moves one after another. -/
theorem select (t_pos : 1 ≤ t) (t_le : t ≤ R) :
    HasCircWith O (fun x : ListCoins a c D × Entries s D => x.2 (W.chosen t x.1)) ((D + 1) * (4 * Z)) := by
  have entry (u : Fin (D + 1)) : IsProj fun x : ListCoins a c D × Entries s D => x.2 u := by fun_prop
  have move (u : Fin (D + 1)) : IsProj fun x : ListCoins a c D × Entries s D => (x.1 u).1 := by fun_prop
  have among (l : List (Fin (D + 1))) : HasCircWith O (fun x : ListCoins a c D × Entries s D =>
      x.2 ((l.find? fun u => W.correct t (x.1 u).1 = 1).getD 0)) (l.length * (4 * Z)) := by
    induction l with
    | nil => exact (entry 0).with
    | cons u l ih =>
      have test := (sized.correct t t_pos t_le).comp_proj (move u)
      refine ((circuit_if (t := 0) test (entry u).with ih).congr fun x => ?_).mono ?_
      · by_cases correct : W.correct t (x.1 u).1 = 1 <;> simp [correct]
      · rw [List.length_cons]
        linarith [sized.len_string]
  exact (among (.finRange (D + 1))).mono (by simp)

end Sized

/-- Alice's answer to a whole list. -/
theorem Sized.answer (sized : W.Sized O (m + 1) P (T₀ + 2 * (m + 1)) Z) (bit : Bool) (i : Fin (m + 1)) :
    HasCircWith O (fun x : _ × _ => (W.recipe m D T₀).answer bit x.1 i x.2) ((D + 1) * Z) :=
  (HasCircWith.pi_const fun u : Fin (D + 1) => (sized.respond bit clock_pos (clock_lt i)).comp_proj
    (f := fun x : (Fin (m + 1) → Fin (D + 1) → Str c) × Entries s D => (x.1 i u, x.2 u))
    (by fun_prop)).mono (by simp)

/-- **The ingredients of a run have polynomial size.** -/
theorem Sized.recipe (sized : W.Sized O (m + 1) P (T₀ + 2 * (m + 1)) Z) (D : ℕ) :
    (W.recipe m D T₀).Sized O (6 * ((m + 1) * ((D + 1) * Z))) := by
  have one_list : (D + 1) * Z ≤ (m + 1) * ((D + 1) * Z) := Nat.le_mul_of_pos_left _ m.succ_pos
  have one_entry : Z ≤ (D + 1) * Z := Nat.le_mul_of_pos_left _ D.succ_pos
  have results (i : Fin (m + 1)) (t : ℕ) (t_pos : 1 ≤ t) (t_le : t ≤ m + 1) :=
    (sized.results (D := D) clock_pos (clock_lt i).le t_pos t_le).comp_proj (.apply (δ := fun _ => ListCoins a c D) i)
  have round (i : Fin (m + 1)) : IsProj fun x : (Fin (m + 1) → ListCoins a c D) × Entries s D => x.1 i := by fun_prop
  have select (i : Fin (m + 1)) (t : ℕ) (t_pos : 1 ≤ t) (t_le : t ≤ m + 1) :=
    (sized.select t_pos t_le).comp_proj ((round i).prodMk IsProj.id.snd)
  refine ⟨?short, fun i => ?stair, fun i => ?relay, fun i => ?top, fun bit i => ?answer, ?test⟩
  case short =>
    obtain ⟨moves, strings, coins⟩ := sized.short
    simp only [len_fun, len_prod, len_F2, Fintype.card_fin]
    grw [moves, strings, coins]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  case stair => exact (results i _ (by omega) (by omega)).mono (by linarith)
  case relay =>
    have steps := sized.steps (D := D) (Nat.succ_pos _) (clock_succ_lt i)
    have entry := select i.castSucc (m + 1 - i) (by omega) (by omega)
    exact (steps.comp (entry.prodMk ((round i.succ).with (s := 0)))).mono (by linarith)
  case top => exact (results i _ m.succ_pos le_rfl).mono (by linarith)
  case answer => exact (sized.answer bit i).mono (by linarith)
  case test =>
    exact ((sized.atBottom.comp (select (.last m) 1 le_rfl m.succ_pos)).proj_comp IsProj.id.toBool).mono (by linarith)

end WalkingOut.WalkMaps
