import ConstantNoise.Compression.Sim
import Shared.Probability.Part

/-! # Cutting uniform strings

The compression takes its random choices from a few long strings. The parts that it cuts from a uniform string are uniform
and independent. -/

noncomputable section
namespace ConstantNoise.Compression
variable {α : Type} {a b l : ℕ}

theorem pi_append (μ : Fin (a + b) → Law α) :
    Law.pi μ = (Law.pi (front μ)).bind fun x => (Law.pi (back μ)).map (Fin.append x) := by
  refine Law.eq_map_of_mass_equiv (μ := (Law.pi (front μ)).prod (Law.pi (back μ))) (Fin.appendEquiv a b) fun p => ?_
  simp [Law.mass_prod, Law.mass_pi, Fin.prod_univ_add, front, back]

theorem ex_unif_front_back (φ : Str a → Str b → ℝ) :
    ((unif (Str (a + b))).ex fun x => φ (front x) (back x)) = (unif _).ex fun x => (unif _).ex (φ x) := by
  simp only [ex_unif_append, front_append, back_append]

theorem ex_unif_take (le : a ≤ b) (φ : Str a → ℝ) : ((unif (Str b)).ex fun x => φ ((tape x).take a)) = (unif _).ex φ := by
  simpa only [reread, ofBits_str] using ex_unif_comp (law_reread (α := Str b) (β := Str a) (by simpa using le)) φ

theorem take_tape_take (le : a ≤ b) (s : Tape) : (tape (s.take b)).take a = s.take a :=
  funext fun i => (tape_take _ _ _).trans (ite_eq_left (i.2.trans_le le))

/-- What is read from a uniform string is independent of what remains. -/
theorem ex_unif_take_drop {K skip : ℕ} (short : l ≤ skip) (fits : skip ≤ K) (φ : Str l → Tape → ℝ) :
    ((unif (Str K)).ex fun x => φ ((tape x).take l) ((tape x).drop skip)) =
      (unif (Str l)).ex fun u => (unif (Str (K - skip))).ex fun x => φ u (tape x) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [Nat.add_sub_cancel_left, ex_unif_append, ← ex_unif_take short]
  refine Law.ex_congr _ fun u => Law.ex_congr _ fun x => congrArg₂ φ (funext fun i => ?_) (funext fun i => ?_)
  · exact (tape_str_val _ ((i.castLE short).castAdd K)).trans ((Fin.append_left ..).trans (tape_str_val u _).symm)
  · rw [Tape.drop_apply, tape_str, tape_str]
    exact dite_congr (by simp) (fun h => Fin.append_right u x ⟨i, h⟩) fun _ => rfl

/-- A string, last bit first. -/
def reverse (z : Str l) : Str l := fun c => z c.rev

@[simp] theorem reverse_reverse (z : Str l) : reverse (reverse z) = z := funext fun c => congrArg z (Fin.rev_rev c)

theorem law_reverse : law (reverse : Str l → Str l) = unif _ := law_bijective (Function.Involutive.bijective reverse_reverse)

/-- Distinct bits of a uniform string form a uniform matrix. -/
theorem law_select {place : Fin a × Fin b → Fin l} (distinct : Function.Injective place) :
    (law fun (u : Str l) i j => u (place (i, j))) = unif (Fin a → Str b) :=
  (law_comp (law_restrict (Ω := F2) distinct) Function.curry).trans (law_bijective (Equiv.curry _ _ _).bijective)

/-- Uniform hash blocks give a uniform stream of pieces, since the stream only rearranges their bits. -/
theorem law_pieceStream {r count : ℕ} (rate : r = 17 ∧ l = 1088 ∨ r = 21 ∧ l = 1344) (whole : count % 8 = 0) :
    law (pieceStream r : (Fin count → Str l) → Tape) = law (tape : Str (count * l) → Tape) := by
  let blocks (x : Str (count * l)) (block : Fin count) (j : Fin l) :=
    tape x (512 * (r * (block / 8) + j / 64) + 64 * (block % 8) + j % 64)
  have stream (x) : pieceStream r (blocks x) = tape x := by
    funext p
    simp only [pieceStream]
    split
    · rw [tape_str, dite_eq_left (by rcases rate with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)]
      exact congrArg (tape x) (by dsimp only; rcases rate with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    · rw [tape_str, dite_eq_right (by rcases rate with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)]
  have bijective : Function.Bijective blocks := (Fintype.bijective_iff_injective_and_card blocks).2
    ⟨fun x y e => tape_injective (by rw [← stream, e, stream]), by simp [pow_mul']⟩
  rw [← law_comp (law_bijective bijective)]
  exact law_congr stream

end ConstantNoise.Compression
