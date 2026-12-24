import WalkingOut.DiffieHellman

/-!
# Checks on the decisional Diffie–Hellman assumption

The assumption is not false for a trivial reason, and it is not true for one. It fails on small orbits, and it fails
when points show the group elements behind them.
-/

namespace WalkingOut.Sanity
open Complexity Cryptography MulAction
open scoped RightActions
variable {G X : Type} [Group G] [Finite G] {S action C : ℕ} {ε : ℝ}

/-- The assumption holds against circuits without gates, in every group. Such a circuit reads only one of the three
points, and each of them alone is uniform on the orbit. -/
theorem ddh_without_gates [MulAction Gᵐᵒᵖ X] [Bits X] (x : X) : DDH G x 0 0 := by
  have first (f : X → F2) : (law fun c : G × G => f (x <• c.1)) = law fun c : G × G × G => f (x <• c.1) :=
    (law_fst fun g : G => f (x <• g)).trans (law_fst fun g : G => f (x <• g)).symm
  have second (f : X → F2) : (law fun c : G × G => f (x <• c.2)) = law fun c : G × G × G => f (x <• c.2.1) :=
    (law_snd fun g : G => f (x <• g)).trans
      ((law_snd fun c : G × G => f (x <• c.1)).trans (law_fst fun g : G => f (x <• g))).symm
  have third (f : X → F2) : (law fun c : G × G => f (x <• (c.1 * c.2))) = law fun c : G × G × G => f (x <• c.2.2) :=
    (law_prod_const fun g => law_comp (law_mul_left g) fun r : G => f (x <• r)).trans
      ((law_snd fun c : G × G => f (x <• c.2)).trans (law_snd fun g : G => f (x <• g))).symm
  rintro D ⟨_, gates, _, circuit, output⟩
  obtain rfl := Nat.le_zero.1 gates
  cases circuit
  refine (abs_eq_zero.2 (sub_eq_zero.2 ?_)).le
  -- The output is a bit of one of the points, or a constant.
  obtain ⟨i | i | i, rfl⟩ | ⟨c, rfl⟩ : D ∈ inputs _ := output ()
  · exact congrArg (Law.pr · (· = 1)) (first (bit i))
  · exact congrArg (Law.pr · (· = 1)) (second (bit i))
  · exact congrArg (Law.pr · (· = 1)) (third (bit i))
  · exact congrArg (Law.pr · (· = 1)) (first fun _ => c)

/-- The remark after Theorem 9.4: the assumption forces `ε ≥ 1 / |xG|`. -/
theorem ddh_needs_a_large_orbit [MulAction Gᵐᵒᵖ X] [Bits X] [Faithful X] {x : X} (two : 2 ≤ Nat.card (orbit Gᵐᵒᵖ x))
    (acts : ∀ g : G, HasCirc (fun y : X => y <• g) action) (ddh : DDH G x (4 * len X + 1 + action) ε) :
    1 / (Nat.card (orbit Gᵐᵒᵖ x) : ℝ) ≤ ε := by
  classical
  let R := correctByOffset G
  have compares : HasCirc (R.onPairs 1 x).Z (0 + 0 + 2 * len X) := .decideEq IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc
  have rare : (R.onPairs 1 x).δ ≤ 1 / 2 := by
    rw [Descent.δ_onPairs]
    exact one_div_le_one_div_of_le two_pos (mod_cast two)
  rw [← R.δ_onPairs (L := 1) x]
  exact Staircase.bottom_is_rare (m := 0) (hiding_of_ddh R acts ddh) rare compares (by omega) (R.mask_preserves_test x)

/-- An efficient action need not hide anything. If `G` acts on itself, multiply the first two points and compare the
product with the third. -/
theorem ddh_fails_for_the_regular_action [Bits G] (efficient : EfficientAction G G C)
    (ddh : DDH G (1 : G) (C + 2 * len G) ε) : 1 - 1 / (Nat.card G : ℝ) ≤ ε := by
  classical
  have := efficient.named.1
  have size : HasCirc (fun z : G × G × G => decide (z.1 * z.2.1 = z.2.2)) (C + 0 + 2 * len G) :=
    .decideEq (efficient.mul.comp_proj (f := fun z : G × G × G => (z.1, z.2.1)) (by fun_prop))
      IsProj.id.snd.snd.hasCirc
  have random : ((unif (G × G × G)).pr fun c => c.1 * c.2.1 = c.2.2) = 1 / Nat.card G := by
    have one (g h : G) : ((unif G).pr fun r => g * h = r) = 1 / Nat.card G :=
      ((unif G).pr_congr fun _ => eq_comm).trans (mass_unif' (g * h))
    simp only [pr_unif_prod, one, Law.ex_const]
  have gap : |1 - (unif (G × G × G)).pr fun c => c.1 * c.2.1 = c.2.2| ≤ ε := by
    simpa using ddh _ size.ofBool
  exact (le_abs_self _).trans (random ▸ gap)

end WalkingOut.Sanity
