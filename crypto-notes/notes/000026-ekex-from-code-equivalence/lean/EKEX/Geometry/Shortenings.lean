import EKEX.Geometry.Growth
import EKEX.Geometry.Minors

/-! # Two shortenings of one code

Shorten a random code at one coordinate or at another. A symmetric function differs between the two results by a fixed share
of what it differs between independent codes. To see this, take the code to be a shortening of a self-dual one. The function
ignores the hidden coordinates, and it cannot ignore any of the others. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I J K : Type} {h c d k b : ℕ}

theorem shortened_swap [DecidableEq I] [DecidableEq J] (i j : I) (Y : Code p (J ⊕ I)) :
    shortened (Y.restrict (Equiv.swap (.inr i) (.inr j))) = (shortened Y).restrict (Equiv.swap i j) := by
  rw [shortened, shortened, ← minor_restrict]
  exact congrArg (fun e => minor ⊥ (Y.restrict e)) (funext fun a => by
    rcases a with a | a <;> simp [Equiv.swap_apply_def, apply_ite Sum.inr])

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Two shortenings of one code.** Here `φ` is symmetric in all coordinates but two, and `V` is shortened at the coordinates
`J`, or at the same coordinates with `a` in place of `j`. -/
theorem Decays.two_shortenings (D : Decays p c (Fintype.card I - h) d k b) {M : Finset I} {φ : Code p I → ℝ}
    (bounded : ∀ X, 0 ≤ φ X ∧ φ X ≤ 1) (few : #M ≤ 2) (count : #Mᶜ ≤ c) (symm : SymmetricIn Mᶜ φ) (large : 65 ≤ h)
    (spare : 2 * h + 8 ≤ Fintype.card I) (fits : 2 * h + Fintype.card J ≤ Fintype.card I) (j : J) {a : I} (free : a ∉ M) :
    2 * (0.9998 * d / c) * ((randomCode p I h).variance φ - 1 / 2 ^ b) - negligible ≤
      (randomCode p (J ⊕ I) (h + Fintype.card J)).ex fun V =>
        (φ (shortened V) - φ (shortened (V.restrict (Equiv.swap (.inr a) (.inl j))))) ^ 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le fits
  generalize hH : Fintype.card I - h = H at D
  obtain ⟨seen, place⟩ : ∃ seen : I ↪ Fin m ⊕ (J ⊕ I), ∀ i, seen i = .inr (.inr i) := ⟨.trans .inr .inr, fun _ => rfl⟩
  let f (Z : Code p (Fin m ⊕ (J ⊕ I))) : ℝ := φ (shortened (shortened Z))
  have once := close_shortened (p := p) (J := Fin m) (I := J ⊕ I) (H := H) (h := h + Fintype.card J) (by simp; omega)
    (by simp; omega) (by omega)
  have twice := (once.map shortened).trans (close_shortened rfl fits large)
  have inv : Invariant (space p (univ.map seen)) f := fun g fix Z => congrArg φ <| by
    ext x; rw [mem_shortened, mem_shortened, mem_shortened, mem_shortened, mem_smul, fix.inv]
    rw [mem_space]
    rintro (i | i | i) n
    exacts [rfl, rfl, absurd (place i ▸ mem_map_of_mem seen (mem_univ i)) n]
  have rest : (univ.map seen)ᶜᶜ \ M.map seen = Mᶜ.map seen := by ext (i | i | i) <;> simp [place]
  have step := D.step (f := f) (B := (univ.map seen)ᶜ) (M := M.map seen) (i := seen a) (by simp; omega) (by simp; omega)
    (fun _ => bounded _) (by rwa [card_map]) (by rw [card_compl, card_map]; simp; omega) (by rwa [rest, card_map])
    (by
      simp only [rest, SymmetricIn, forall_mem_map, place]
      exact fun i mi i' mi' Z => (congrArg φ ((congrArg shortened (shortened_swap _ _ Z)).trans (shortened_swap ..))).trans
        (symm i mi i' mi' _))
    (rest ▸ mem_map_of_mem seen (mem_compl.2 free))
  have all := insert_erase (mem_map_of_mem seen (mem_univ a))
  rw [← remaining_compl, ← remaining_compl, compl_insert, compl_compl, remaining, inv.average_eq] at step
  have swap := le_ex_sub_swap_sq (H := H) (e := 3) (f := f) (S := (univ.map seen).erase (seen a)) (i := seen a)
    (i' := .inr (.inl j)) (by rw [card_erase_of_mem (mem_map_of_mem seen (mem_univ a)), card_map]; simp; omega)
    (notMem_erase _ _) (by rw [all]; simp [place]) (by rwa [all])
  have near := (abs_le.1 (once.abs_ex_sub_le
    (φ := fun V => (φ (shortened V) - φ (shortened (V.restrict (Equiv.swap (.inr a) (.inl j))))) ^ 2) (fun _ => sq_nonneg _)
    fun _ => (sq_le_one_iff_abs_le_one _).2
      (abs_sub_le_of_nonneg_of_le (bounded _).1 (bounded _).2 (bounded _).1 (bounded _).2))).2
  simp only [Law.ex_map, ← shortened_swap] at near
  rw [← place] at near
  replace swap := swap.trans (sub_le_iff_le_add.1 near)
  have lo : (randomCode p I h).variance φ ≤ (randomCode p _ H).variance f + (tiny + tiny) :=
    variance_le_of_close twice.symm bounded
  have mono : remaining H f ((univ.map seen).erase (seen a)) ≤ _ := (stable_randomCode _ H).variance_average_le f
  have β : (1.03 : ℝ) / (p * 6 ^ 3) ≤ 0.00013 := by
    have := p_large (p := p); rw [div_le_iff₀ (by positivity)]; linarith only [this]
  have r0 : (0 : ℝ) ≤ d / c := by positivity
  have r1 : (d : ℝ) / c ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (D.1.trans D.2.1)) (Nat.cast_nonneg c)
  have η : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have e : negligible = 2 ^ 30 * tiny := by rw [tiny]; ring
  have V0 := mul_nonneg r0 ((randomCode p _ H).variance_nonneg f)
  have x := mul_le_mul_of_nonneg_right β (sub_nonneg.2 mono)
  have y := mul_le_mul_of_nonneg_left lo r0
  have z := mul_le_mul_of_nonneg_right r1 tiny_pos.le
  rw [mul_div_assoc] at step ⊢
  rcases step with small | share
  · linarith only [swap, x, y, z, e, mono, tiny_pos, mul_le_mul_of_nonneg_left small r0]
  · linarith only [swap, x, y, z, e, mono, tiny_pos, share, V0, mul_nonneg r0 η]

end EKEX.Geometry
