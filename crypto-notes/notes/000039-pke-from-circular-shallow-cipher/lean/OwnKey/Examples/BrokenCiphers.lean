import OwnKey.CounterMode.Game

/-! # Two objects that fail the assumptions

In both cases the attacker evaluates or inverts a public permutation P of size T, and has size O(T + n). -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n T Z : ℕ} {P : Equiv.Perm (Str n)}

/-- The original Even–Mansour cipher P(x ⊕ k) ⊕ k', whose key is the list (k, k'). -/
def evenMansour (P : Str n → Str n) (key : Key 2 n) (x : Str n) : Str n := P (x + key 0) + key 1

/-- Its counter mode is not circular secure (Section 5). One encryption of the key reveals k, and then k'. -/
theorem evenMansour_is_not_circular_secure (pos : 0 < n) (forward : HasCirc P T) (backward : HasCirc P.symm T)
    (large : 4 * T + 40 * n ≤ Z) : ¬CircularSecure (evenMansour P) Z (1 / 3) := fun secure => by
  let Q : Unit → Query 2 n := fun _ => .key
  let first (y : Answers Q) : Str n := P.symm ((y ()).2 (1 : Fin 2)) + ((y ()).1 ⊞ₙ bin n 2)
  let second (p : Answers Q × Str n) : Str n := (p.1 ()).2 (0 : Fin 2) + p.2 + P ((p.1 ()).1 ⊞ₙ bin n 1 + p.2)
  let A (y : Answers Q) : Key 2 n := ![first y, second (y, first y)]
  have answer : IsProj fun y : Answers Q => y () := .apply ()
  have block (i : Fin 2) : IsProj fun y : Answers Q => (y ()).2 i := (IsProj.apply i).comp answer.snd
  have counter (a : ℕ) := hasCirc_addMod answer.fst.wiring (IsProj.const (bin n a)).wiring
  have first_size := (backward.comp_proj (block 1)).add (counter 2)
  have old := IsProj.id (α := Answers Q × Str n)
  have second_size := (((block 0).comp old.fst).wiring.add old.snd.wiring).add
    (forward.comp (((counter 1).comp_proj old.fst).add old.snd.wiring))
  have pair : IsProj fun p : Str n × Str n => (![p.1, p.2] : Key 2 n) := by fun_prop
  have small : HasCirc A (2 * T + 15 * n) :=
    (pair.comp_circ (first_size.share (old.snd.wiring.prodMk second_size))).mono (by simp; omega)
  have size : HasCirc (Function.uncurry (evenMansour P)) (T + 2 * n) := by
    have input := IsProj.id (α := Key 2 n × Str n)
    have key (i : Fin 2) := ((IsProj.apply i).comp input.fst).wiring
    exact ((forward.comp (input.snd.wiring.add (key 0))).add (key 1)).mono (by simp; omega)
  have found (k : Key 2 n) : (answersUnder (evenMansour P) k Q).pr (A · = k) = 1 :=
    (unif (Unit → Str n)).pr_eq_one fun r => by
      let y : Answers Q := fun i => counterMode (evenMansour P k) ((Q i).plaintext k) (r i)
      have y₀ : (y ()).2 (0 : Fin 2) = P (r () ⊞ₙ bin n 1 + k 0) + k 1 + k 0 := rfl
      have y₁ : (y ()).2 (1 : Fin 2) = P (r () ⊞ₙ bin n 2 + k 0) + k 1 + k 1 := rfl
      have k₀ : first y = k 0 := by
        change P.symm ((y ()).2 (1 : Fin 2)) + (r () ⊞ₙ bin n 2) = _
        rw [y₁, LinearBits.add_add_cancel_right, P.symm_apply_apply, LinearBits.add_add_cancel_middle]
      have k₁ : second (y, k 0) = k 1 := by
        change (y ()).2 (0 : Fin 2) + k 0 + P (r () ⊞ₙ bin n 1 + k 0) = _
        rw [y₀, LinearBits.add_add_cancel_right, LinearBits.add_add_cancel_middle]
      change ![first y, second (y, first y)] = k
      rw [k₀, k₁]
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hidden := secure.key_is_hard_to_find size small (by simp [Q, Query.size]; omega)
  have tiny : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two pos)
  simp only [found, Law.ex_const] at hidden
  linarith

/-- A permutation that is easy to invert is not circular correlation robust. From P(x ⊕ k) and P(x' ⊕ k) one gets
x ⊕ x'. -/
theorem invertible_is_not_robust (pos : 0 < n) (backward : HasCirc P.symm T) (large : 2 * T + 3 * n ≤ Z) :
    ¬CircularCorrelationRobust P Z := fun robust => by
  have differ : (0 : Str n) ≠ 1 := fun same => zero_ne_one (congrFun same ⟨0, pos⟩)
  have looks_random := robust 2 (by omega) ![0, 1] 0
    (by simp [Function.Injective, Fin.forall_fin_two, differ, differ.symm])
  have value (i : Fin 2) := backward.comp_proj (IsProj.apply (δ := fun _ : Fin 2 => Str n) i)
  have test := (hasCirc_eq_const (1 : Str n)).comp ((value 0).add (value 1))
  have passes := pr_le_of_test looks_random (E := fun y => P.symm (y 0) + P.symm (y 1) = 1)
    (test.mono (by simp; omega))
  have real : (law fun (k : Str n) (i : Fin 2) => P (![0, 1] i + k) + (0 : Fin 2 → F2) i • k).pr
      (fun y => P.symm (y 0) + P.symm (y 1) = 1) = 1 :=
    (unif (Str n)).pr_eq_one fun k => by simp [add_comm 1 k, LinearBits.add_add_cancel_left]
  have ideal : ((unif (Fin 2 → Str n)).pr fun y => P.symm (y 0) + P.symm (y 1) = 1) ≤ 1 / 2 ^ n := by
    rw [← pr_unif_equiv (finTwoArrowEquiv (Str n)).symm, pr_unif_prod]
    refine Law.ex_le_const _ fun a => (Law.pr_mono _ fun y same => ?_).trans (pr_block_eq (P (P.symm a + 1))).le
    rw [← (show P.symm a + P.symm y = 1 from same), LinearBits.add_add_cancel_left, P.apply_symm_apply]
  have tiny : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two pos)
  have third : (1 / Z : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ Z))
  linarith

end OwnKey
