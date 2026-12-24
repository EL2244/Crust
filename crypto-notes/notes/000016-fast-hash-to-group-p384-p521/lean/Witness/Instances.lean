import Solution
import Witness.Pins

/-! # The general claims at small curves

The hypotheses are met, and the conclusions are stated in numbers. -/
namespace HashToGroup.Instances
open Standards Small Pins

/-- 17 points, τ = 7, ETA = 16, X0 = 11, X1 = 4, P0 = (11, 18). -/
abbrev E := Small.curve 23 15
/-- 41 points, τ = −9, p ≡ 15 mod 16. -/
abbrev F := Small.curve 31 6

def Q : E.Point := ⟨some (1, 6), by decide +kernel⟩
def R : F.Point := ⟨some (2, 15), by decide +kernel⟩

theorem τE : τ E = 7 := trace.2.2.1
theorem τF : τ F = -9 := trace.2.2.2.2
theorem consts : ETA E = 16 ∧ X0 E = 11 ∧ X1 E = 4 ∧ P0 E = (11, 18) := by decide +kernel

theorem trace_le : τ F ^ 2 ≤ 4 * (31 : ℕ) ∧ τ F ^ 2 > 2 * 31 := ⟨Claim.trace_le F, by rw [τF]; decide⟩

theorem onCurve_iff : E.OnCurve (some (1, 6)) ∧ (17 : GF 23) ^ 2 = g E 1 :=
  ⟨(Claim.onCurve_iff E 1 6).2 (by decide +kernel), (Claim.onCurve_iff E 1 17).1 (by decide +kernel)⟩

theorem sqrt : IsSquare (2 : GF 23) ∧ ¬IsSquare (5 : GF 23) ∧ (SQRT (5 : GF 23)).1 = IS_SQUARE (5 : GF 23) ∧
    (SQRT (5 : GF 23)).2 ^ 2 = -5 ∧ (SQRT (2 : GF 23)).2 ^ 2 = 2 ∧ IsSquare (SQRT (5 : GF 23)).2 :=
  have h := Claim.sqrt (p := 23) rfl
  ⟨(h 2).2.1.1 (by decide +kernel), mt (h 5).2.1.2 (by decide +kernel), (h 5).1, (h 5).2.2.1.trans (by decide +kernel),
    (h 2).2.2.1.trans (by decide +kernel), (h 5).2.2.2⟩

theorem no_root : g E 3 ≠ 0 := Claim.no_root E 3

theorem tiling : 3 * ETA E ^ 2 = 4 - 15 ^ 2 ∧ g E (X0 E) = ETA E ^ 3 ∧ g E (X1 E) = -ETA E ^ 3 ∧
    g E (X1 E - ETA E / 5) = -g E (X0 E + ETA E * 5) / 5 ^ 3 :=
  have h := Claim.tiling E
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 5 (by decide)⟩

theorem lengths : Sec1.clog2 Sp800186.P384.p = 384 ∧ Sec1.clog2 Sp800186.P521.p + 7 = 528 :=
  ⟨Claim.order.2.2.1, Claim.order.2.2.2⟩

theorem tiles : (IsSquare (g E (X0 E + ETA E * 3 ^ 2)) ↔ ¬IsSquare (g E (X1 E - ETA E / 3 ^ 2))) ∧
    (IsSquare (g E (X0 E + ETA E * -3 ^ 2)) ↔ IsSquare (g E (X1 E - ETA E / -3 ^ 2))) := Claim.tiles E 3 (by decide)

theorem total : Represents E (DERIVE E 1 #v[1, 2]) (onBytes E 1 #v[1, 2]) ∧ onBytes E 1 #v[1, 2] ≠ 0 ∧
    Represents E (formB E (mix (1, 2))) (onPairs E (1, 2)) ∧ onPairs E (1, 2) ≠ 0 :=
  ⟨(Claim.total E _).1, (Claim.total E _).2, Claim.total_onPairs E _⟩

/-- The four cases. -/
theorem abscissa : [(10, 3), (7, 3), (2, 5), (1, 2)].map (fun st => (affine (formB E st)).map (·.1)) =
    [some 21, some 17, some 19, some 6] := by
  simp only [List.map, Claim.abscissa]; decide +kernel

theorem onto : ∃ bytes, onBytes E 1 bytes = Q := Claim.onto E (by decide) Q nofun

theorem forms : formA E (7, 3) = formB E (7, 3) ∧ affine (formB E (7, 3)) = some (formC E (7, 3)) ∧
    formC' E (7, 3) = formC E (7, 3) ∧ (formD E (7, 3)).2 ≠ 0 ∧
    (formD E (7, 3)).1 / (formD E (7, 3)).2 = (formC E (7, 3)).1 := Claim.forms E _

theorem neg_t : point E (formB E (2, -5)) = -point E (formB E (2, 5)) := Claim.neg_t E 2 5 (by decide)

theorem not_good : {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard = 18 := by
  have := Claim.not_good E
  rw [τE] at this; omega

/-- The values are those of Gen/Small.lean. -/
theorem count : ∀ x ∈ [((1, 6), 36), ((6, 11), 30), ((6, 12), 29), ((11, 5), 29), ((11, 18), 48), ((17, 1), 30)],
    ∀ h, preimages (onPairs E) ⟨some x.1, h⟩ = x.2 := by
  simp only [List.forall_mem_cons, Claim.count, not_good, forall_prop_of_true, implies_true]
  decide +kernel

theorem count_P0 : preimages (onPairs E) P = 48 := by
  have := Claim.count_P0 E P (by decide +kernel)
  rw [τE] at this; omega

theorem count_identity : preimages (onPairs E) 0 = 0 := Claim.count_identity E

theorem count_bounds : preimages (onPairs E) Q ∈ Set.Icc 22 36 ∧ preimages (onPairs F) R ∈ Set.Icc 12 32 := by
  have := Claim.count_bounds E Q nofun (by decide +kernel)
  have := Claim.count_bounds F R nofun (by decide +kernel)
  simp only [τE, τF, Set.mem_Icc] at *; omega

theorem bias_onPairs : bias (onPairs E) ≤ 1 / 2 ∧ bias (onPairs F) ≤ 25 / 62 := by
  have h := Claim.bias_onPairs E
  have h' := Claim.bias_onPairs F
  rw [τE] at h; rw [τF] at h'
  norm_num at h h' ⊢; exact ⟨h, h'⟩

theorem bias_onBytes : bias (onBytes F 1) ≤ bias (onPairs F) + 1 / 16 := by
  have h := Claim.bias_onBytes F (L := 1) (by decide)
  rw [show Sec1.clog2 31 = 5 by decide] at h
  norm_num at h ⊢; exact h

theorem mixing : unmix (mix ((3, 11) : GF 23 × GF 23)) = (3, 11) ∧ mix (unmix ((3, 11) : GF 23 × GF 23)) = (3, 11) :=
  Claim.mixing _

theorem on_lines : ∀ f ∈ [fun h => onPairs E (5, h), fun h => onPairs E (h, 5), fun h => onPairs E (h, h)],
    preimages f P ≤ 3 ∧ preimages f Q ≤ 2 := fun f hf =>
  ⟨(Claim.on_lines E 5 P f hf).trans (by decide +kernel), (Claim.on_lines E 5 Q f hf).trans (by decide +kernel)⟩

theorem try_sound : affine (formB E (2, 10)) = some (1, 6) :=
  Claim.try_sound E (1, 6) Q.2 (false, 2) _ (by decide +kernel)

theorem try_exact : Exact (TRY E (1, 6)) {st | affine (formB E st) = some (1, 6)} ∧
    Exact (TRY3 E (11, 18)) {st | affine (formB E st) = some (11, 18)} :=
  ⟨Claim.try_exact E _ Q.2 (by decide +kernel), Claim.try3_exact E _ P.2⟩

theorem write_read : (write 1 ((22, 3) : GF 23 × GF 23) (.ofNat _ 7, .ofNat _ 1)).map (halves (p := 23) 1) = some (22, 3) :=
  Claim.write_read (by decide) ..

theorem round_trip : onBytes F 1 #v[0xbe, 0x43] = R ∧ FourthRoot.onBytes F 1 #v[0xad, 0x4d] = R :=
  ⟨Claim.round_trip F (by decide) R _ _ invert_31.2.1,
    Claim.FourthRoot.round_trip F rfl (by decide) R _ _ fourthRoot_invert_31.2.1⟩

/-- The base points meet the hypotheses of the claims on single points. -/
theorem base_points :
    ∃ (h : E384.OnCurve (some Sp800186.P384.G)) (h' : E521.OnCurve (some Sp800186.P521.G)),
      |(preimages (onPairs E384) ⟨_, h⟩ : ℝ) / Sp800186.P384.p ^ 2 * Sp800186.P384.n - 1| ≤ 1 / 2 ^ 194 ∧
      |(preimages (onPairs E521) ⟨_, h'⟩ : ℝ) / Sp800186.P521.p ^ 2 * Sp800186.P521.n - 1| ≤ 1 / 2 ^ 262 ∧
      |success (TRY E384 Sp800186.P384.G) - 1 / 2| ≤ 1 / 2 ^ 194 ∧
      |success (TRY E521 Sp800186.P521.G) - 1 / 2| ≤ 1 / 2 ^ 262 :=
  have h := Sp800186.P384.valid.onCurve
  have h' := Sp800186.P521.valid.onCurve
  ⟨h, h', Claim.pointwise_384 _ nofun (by dsimp only; decide +kernel),
    Claim.pointwise_521 _ nofun (by dsimp only; decide +kernel),
    Claim.success_384 _ h (by decide +kernel), Claim.success_521 _ h' (by decide +kernel)⟩

/-! ## The fourth-root map -/
open FourthRoot

theorem root : IsSquare (2 : GF 31) ∧ ¬IsSquare (3 : GF 31) ∧ (ROOT (2 : GF 31) 5).2.1 ^ 2 = 2 ∧
    (ROOT (3 : GF 31) 5).2.1 ^ 2 = -3 ∧ (ROOT (3 : GF 31) 5).2.2 ^ 2 * 5 = (ROOT 3 5).2.1 ∧
    IsSquare (5 * (ROOT (3 : GF 31) 5).2.2) :=
  have h := Claim.FourthRoot.root (p := 31) rfl 2 5 (by decide) (by decide)
  have h' := Claim.FourthRoot.root (p := 31) rfl 3 5 (by decide) (by decide)
  ⟨h.1.1 (by decide +kernel), mt h'.1.2 (by decide +kernel), h.2.1.trans (by decide +kernel),
    h'.2.1.trans (by decide +kernel), h'.2.2.1, h'.2.2.2⟩

theorem root_unique : (ROOT (2 : GF 31) 5).2 = (8, 18) ∧ (ROOT (3 : GF 31) 5).2 = (20, 2) :=
  ⟨Claim.FourthRoot.root_unique rfl 2 5 8 18 (by decide) (by decide) (.inl (by decide +kernel)) (by decide +kernel)
      ⟨11, by decide⟩,
    Claim.FourthRoot.root_unique rfl 3 5 20 2 (by decide) (by decide) (.inr (by decide +kernel)) (by decide +kernel)
      ⟨14, by decide⟩⟩

theorem complete_addition : Represents E (ADD E (22, 13, 2) (0, 5, 0)) (P + 0) :=
  Claim.FourthRoot.complete_addition E _ _ _ _ represents.1 represents.2.2.2.2.1

theorem weil : ‖∑ P : E.Point, (P.1.elim 0 fun xy => quadraticChar (GF 23) (xy.1 - 11) : ℤ) * (1 : AddChar _ ℂ) P‖ ≤
    2 * √(23 : ℕ) + 1 := Claim.FourthRoot.weil E 11 1

theorem fourthRoot_total : Represents F (points F (16, 7)).1 (point F (points F (16, 7)).1) ∧
    Represents F (points F (16, 7)).2 (point F (points F (16, 7)).2) ∧
    Represents F (MAP F (16, 7)) (point F (points F (16, 7)).1 + point F (points F (16, 7)).2) ∧
    FourthRoot.onPairs F (16, 7) = point F (points F (16, 7)).1 + point F (points F (16, 7)).2 :=
  Claim.FourthRoot.total F rfl _

theorem fourthRoot_try_exact : Exact (FourthRoot.TRY F (some (2, 15))) {uv | uv.2 ≠ 0 ∧ FourthRoot.onPairs F uv = R} :=
  Claim.FourthRoot.try_exact F rfl R

/-- The two curves meet the hypotheses. -/
theorem fourthRoot_onto : Function.Surjective (FourthRoot.onBytes E384 48) ∧
    Function.Surjective (FourthRoot.onBytes E521 66) :=
  have := Claim.admissible.1
  have := Claim.admissible.2
  ⟨(Claim.FourthRoot.onto E384 (by decide +kernel) (by decide +kernel) (by decide +kernel)).2,
    (Claim.FourthRoot.onto E521 (by decide +kernel) (by decide +kernel) (by decide +kernel)).2⟩

/-! ## Character sums -/

/-- The sizes of the classes, counted by the kernel, give the character sum four times. -/
theorem classes : ∑ x, quadraticChar (GF 23) ((x - X0 E) * (X1 E - x) * g E x) = -3 := by
  have size (a b : Bool) : {P | E.OnCurve (some P) ∧ P.1 ≠ X0 E ∧ IS_SQUARE ((P.1 - X0 E) / ETA E) = a ∧
      IS_SQUARE (ETA E / (X1 E - P.1)) = b}.ncard = if a then (if b then 6 else 4) else if b then 4 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    revert a b; decide +kernel
  have h := Claim.classes E
  simp only [size, τE, ite_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  generalize ∑ x, quadraticChar (GF 23) ((x - X0 E) * (X1 E - x) * g E x) = κ at *
  have : κ = -3 ∧ κ = -3 ∧ κ = -3 ∧ κ = -3 :=
    ⟨by clear h2 h3 h4; omega, by clear h1 h3 h4; omega, by clear h1 h2 h4; omega, by clear h1 h2 h3; omega⟩
  exact this.1

end HashToGroup.Instances
