import Witness.Fibres
import Proof.Constants

/-! # What fails without a hypothesis, and edge cases, on small curves -/
namespace HashToGroup.Proof.Witness
open NistP

/-- Even order, one root: the cubic vanishes at 3 and eta does not exist. -/
theorem even_order_no_eta : Nat.card (equation 7 3).Point = 6 ∧ (4 * (-3) ^ 3 + 27 * 3 ^ 2 : ZMod 7) ≠ 0 ∧
    (3 ^ 3 - 3 * 3 + 3 : ZMod 7) = 0 ∧ ¬∃ eta : ZMod 7, 3 * eta ^ 2 = 4 - 3 ^ 2 :=
  ⟨(equation 7 3).card_eq.trans (by decide +kernel), by decide +kernel⟩

/-- Even order, three roots: eta exists, and the cubic vanishes at 3, 5 and 15. -/
theorem even_order_roots : Nat.card (equation 23 5).Point = 16 ∧ (4 * (-3) ^ 3 + 27 * 5 ^ 2 : ZMod 23) ≠ 0 ∧
    (∀ x ∈ [3, 5, 15], (x ^ 3 - 3 * x + 5 : ZMod 23) = 0) ∧ ∃ eta : ZMod 23, 3 * eta ^ 2 = 4 - 5 ^ 2 :=
  ⟨(equation 23 5).card_eq.trans (by decide +kernel), by decide +kernel⟩

/-- Even order: the count of bad_eq fails. Here τ = 8, and 18 values of s are not good, not (p - 1) / 2 + τ = 19. -/
theorem even_order_count : (3 * 4 ^ 2 = (4 - 5 ^ 2 : ZMod 23) ∧ IsSquare (4 : ZMod 23) ∧ (2 * 12 + 4 : ZMod 23) = 5) ∧
    (Finset.univ.filter fun s : ZMod 23 =>
      ¬IsSquare ((12 - 4 * s ^ 2) ^ 3 - 3 * (12 - 4 * s ^ 2) + 5)).card = 18 := by decide +kernel

/-- For p = 1 mod 4 and odd order both values of eta are squares, and for W = 2^2 neither x nor x' is an abscissa. -/
theorem one_mod_four : Nat.card (equation 13 4).Point = 15 ∧
    (∀ eta ∈ [3, 10], 3 * eta ^ 2 = (4 - 4 ^ 2 : ZMod 13) ∧ IsSquare eta) ∧ (2 * 7 + 3 : ZMod 13) = 4 ∧
    ∀ x x' : ZMod 13, x = 7 + 3 * 2 ^ 2 → (7 + 3 - x') * 2 ^ 2 = 3 →
      ¬IsSquare (x ^ 3 - 3 * x + 4) ∧ ¬IsSquare (x' ^ 3 - 3 * x' + 4) :=
  ⟨(equation 13 4).card_eq.trans (by decide +kernel), by decide +kernel⟩

/-- A field that holds the roots of the cubic, for mu_cycle. -/
theorem roots_exist (C : HashToGroup.Proof.Curve) : ∃ α : AlgebraicClosure C.F, (cubic C).aeval α = 0 :=
  IsAlgClosed.exists_aeval_eq_zero _ _ (irreducible_cubic C).degree_pos.ne'

/-- With 2n > 3p the lower end p - 1 + 2τ is 0 and does not occur: every finite point has three preimages or
more. P0 has fewer than the upper end p + 1. -/
theorem smallest_field : E7.p - 1 + 2 * trace E7 = 0 ∧ (∀ P ≠ 0, 3 ≤ fibre k7.mapMixed P) ∧
    fibre k7.mapMixed (k7.mapMixed (0, 0)) < E7.p + 1 := by
  refine ⟨by decide +kernel, fun P hP => ?_, census7.2.2 ▸ by decide +kernel⟩
  have : fibre k7.mapMixed P ∈ (sizes k7.mapMixed).erase (fibre k7.mapMixed 0) := by
    classical
    rw [sizes, ← Multiset.cons_erase (Finset.mem_univ_val (0 : E7.Point)), Multiset.map_cons, Multiset.erase_cons_head]
    exact Multiset.mem_map_of_mem _ ((Multiset.mem_erase_of_ne hP).2 (Finset.mem_univ_val P))
  rw [census7.1, census7.2.1] at this
  revert this; generalize fibre k7.mapMixed P = c; revert c
  decide +kernel

/-- For p = 3 mod 8 the inverse with tests for squares returns a preimage of -P, so trySpec_eq needs
p = 7 mod 8. -/
theorem trySpec_wrong : ∃ P : E67.Point, IsAff P 3 14 ∧ k67.trySpec P (true, 6) = some (6, 36) ∧
    k67.mapCore (6, 36) = -P ∧ k67.trySpec P (true, 6) ≠ k67.sampleCore P (true, 6) := by
  obtain ⟨P, h⟩ := Curve.exists_isAff_of_eqn (C := E67) (x := 3) (y := 14) (by decide +kernel)
  have e : k67.trySpec P (true, 6) = some (6, 36) := by
    simp only [Consts.trySpec, (IsAff.xOf_eq h).1, (IsAff.xOf_eq h).2, ite_true]
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    decide +kernel
  have m : k67.mapCore (6, 36) = -P := by
    obtain ⟨_, n⟩ := h.neg
    refine toExec_injective ((exec_codeCore k67 (eta := 19) (x0 := 46) (s := 6) (t := 36) rfl rfl
      (by decide) (by decide)).symm.trans ?_)
    rw [n, Curve.toExec]; decide +kernel
  refine ⟨P, h, e, m, fun q => Curve.two_smul_ne_zero h.ne_zero ?_⟩
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero, ← m]
  exact k67.sampleCore_sound h.ne_zero (q ▸ e)

/-! ## The fourth-root map -/

/-- The constants are those of the rule. -/
theorem k31_eq : k31 = .byRule E31 E31_shape.1 := k31.eq_byRule ⟨15, by decide +kernel⟩
theorem k127_eq : k127 = .byRule E127 E127_shape.1 := k127.eq_byRule ⟨4, by decide +kernel⟩

/-- For p = 7 mod 16 the power need not give the r with qr a square, so nested_spec needs p = 15 mod 16. -/
theorem nested_not_square : ¬IsSquare (1 * (nested (-1 : E103.F) 1).2) := by decide +kernel

/-- The constants with the other square root of 2. -/
def otherRoot {C : HashToGroup.Proof.Curve} (k : ConstsFourth C) : ConstsFourth C :=
  {k with sqrt2 := -k.sqrt2, sqrt2_sq := (neg_sq _).trans k.sqrt2_sq}

/-- The choice of the square root of 2 is part of the map. -/
theorem otherRoot_differs : (otherRoot k31).mapFourth (1, 1) ≠ k31.mapFourth (1, 1) := fun e => by
  have := congrArg E31.toExec e
  rw [toExec_eq (exec_bytesFourth k31 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
    toExec_eq (exec_bytesFourth (otherRoot k31) (N := {n31 with sqrt2 := 23}) ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩)] at this
  revert this; decide +kernel

/-- The identity is an output. -/
theorem identity_occurs : k31.mapFourth (2, 16) = 0 ∧ k127.mapFourth (2, 14) = 0 :=
  ⟨toExec_injective ((toExec_eq (exec_bytesFourth k31 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) _).trans (show _ = none by decide +kernel)),
   toExec_injective ((toExec_eq (exec_bytesFourth k127 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) _).trans (show _ = none by decide +kernel))⟩

end HashToGroup.Proof.Witness
