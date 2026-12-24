import MappingClasses.Gluing.Twists
import MappingClasses.Groups.Induced
import MappingClasses.Curves.Regions

/-!
# Recognizing a Dehn twist

Let the closed path `c` be neither peripheral nor a proper power. Suppose that a lift fixes the cusp `∞`, the path `c`
and all the generators of the fundamental group but one, which it multiplies by `c`. Then `c` is a simple curve, and the
class is the twist about it in one of the two directions. In `Hardness` and `Sanity` this lets us write twists down as
automorphisms of a free group, without drawing their curves.

Think of the generator `γ` as the arc from `∞` to `γ ∞`. The class slides the two sides of the axis of `c` against each
other, so it cannot fix an arc that crosses a lift of `c`. Hence these lifts cross neither each other nor the fixed
generators, and just one of them crosses the last generator.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T : Triangulation} {φ c t g β γ δ : Perm Cusp} {x y : Cusp}

/-- A map that commutes with `c` cannot move two points on one side of its axis by different numbers of periods. -/
private theorem shift_eq (hc : IsHyperbolic c) (hg : PreservesOrder g) (comm : Commute g c) {i j : ℤ}
    (hx : g x = (c ^ i) x) (hy : g y = (c ^ j) y) (side : x ∈ leftOf c ↔ y ∈ leftOf c) : i = j := by
  wlog right : x ∉ leftOf c generalizing c i j
  · exact neg_injective (this hc.inv comm.inv_right (by simpa using hx) (by simpa using hy)
      (by simp only [hc.mem_leftOf_inv, side]) (by rwa [hc.mem_leftOf_inv]))
  obtain ⟨p, left⟩ := hc.exists_left
  have sides (z : Cusp) : g z ∈ leftOf c ↔ z ∈ leftOf c := by
    rw [← apply_mem_leftOf_conj hg (x := z), comm.eq, mul_inv_cancel_right]
  have shifted (k : ℤ) : g ((c ^ k) x) = (c ^ (k + i)) x := by
    rw [← Perm.mul_apply, (comm.zpow_right k).eq, Perm.mul_apply, hx, zpow_add, Perm.mul_apply]
  -- On the right of the axis, the order does not depend on the point on the left from which it is seen.
  have same (k : ℤ) : Ccw p y ((c ^ k) x) ↔ Ccw p y ((c ^ (k + i - j)) x) := by
    have left' := (hc.zpow_apply_mem_leftOf (-j)).2 ((sides p).2 left)
    have right' := mt (hc.zpow_apply_mem_leftOf (k + i - j)).1 right
    rw [← hg.ccw_iff, ← (hc.preservesOrder.zpow (-j)).ccw_iff, shifted, hy, ← Perm.mul_apply _ (c ^ j),
      ← Perm.mul_apply _ (c ^ (k + i)), ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply,
      neg_add_eq_sub]
    have ne {a b : Cusp} (ha : a ∈ leftOf c) (hb : b ∉ leftOf c) : a ≠ b := fun eq => hb (eq ▸ ha)
    have outside := mt side.2 right
    by_picture [hc.not_linked left left' outside right', ne left outside, ne left right', ne left' outside,
      ne left' right']
  obtain ⟨k, floor, unique⟩ := hc.existsUnique_floor left right (mt side.2 right)
  have := unique (k + i - j)
    ⟨mt (same k).2 floor.1, by rw [show k + i - j + 1 = k + 1 + i - j by omega, ← same]; exact floor.2⟩
  omega

/-- The lift `φ` acts like a transvection. It multiplies the generator `t` by `c`, and fixes `c` and all other
generators. The path `c` is neither peripheral nor a proper power. -/
structure Transvects (T : Triangulation) (φ c t : Perm Cusp) : Prop where
  isLift : IsLift T T φ
  apply_top : φ ⊤ = ⊤
  mem : c ∈ T.deck
  apply_ne : ∀ x, c x ≠ x
  primitive : ∀ δ ∈ T.deck, ∀ n : ℕ, δ ^ n = c → n = 1
  commute : Commute φ c
  generator_mem : t ∈ T.deck
  conj : φ * t * φ⁻¹ = c * t
  generates : T.deck ≤ .closure (insert t {γ | γ ∈ T.deck ∧ Commute φ γ})

open Classical in
/-- The sign that says on which side of the axis of `c` the cusp `∞` lies. -/
def handedness (c : Perm Cusp) : ℤ := if ⊤ ∈ leftOf c then -1 else 1

namespace Transvects

variable (h : Transvects T φ c t)
include h

private theorem pow_apply (n : ℕ) : (φ ^ n) (t ⊤) = (c ^ n) (t ⊤) := by
  have step : φ (t ⊤) = c (t ⊤) := by simpa [h.apply_top] using congrArg (· ⊤) (mul_inv_eq_iff_eq_mul.1 h.conj)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, ← Perm.mul_apply, (h.commute.pow_right n).eq, Perm.mul_apply, step]
    rfl

/-- No lift of `c` crosses an arc that is fixed. -/
private theorem not_separates (fixed : Commute φ γ) (same : T.SameCurve c β) : ¬ Separates β ⊤ (γ ⊤) := by
  intro separates
  have hc := isHyperbolic h.mem h.apply_ne
  have top (n : ℕ) : (φ ^ n) ⊤ = ⊤ := Perm.pow_apply_eq_self_of_apply_eq_self h.apply_top n
  have far (n : ℕ) : (φ ^ n) (γ ⊤) = γ ⊤ := by rw [← Perm.mul_apply, (fixed.pow_left n).eq, Perm.mul_apply, top]
  -- The class permutes the finitely many lifts that cross the arc, so a power of it fixes `β`.
  obtain ⟨n, pos, comm⟩ : ∃ n, 0 < n ∧ φ ^ n * β * (φ ^ n)⁻¹ = β := by
    obtain ⟨i, j, lt, eq⟩ := (finite_separates h.mem hc ⊤ (γ ⊤)).exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => φ ^ n * β * (φ ^ n)⁻¹) fun n => And.intro
        (by simpa [(h.commute.pow_left n).eq] using same.conj (h.isLift.pow n))
        (by simpa only [top, far] using (separates_conj (h.isLift.pow n).preservesOrder).2 separates)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    exact ⟨n, by omega, by simpa [pow_add, mul_assoc] using congrArg ((φ ^ i)⁻¹ * · * φ ^ i) eq.symm⟩
  -- Move `β` back to `c`. The power becomes `c ^ k * φ ^ n`, and fixes a cusp on each side.
  obtain ⟨δ, mem, rfl⟩ := same
  have comm : Commute (δ⁻¹ * φ ^ n * δ) c := by
    simpa [Commute, SemiconjBy, mul_assoc] using congrArg (δ⁻¹ * · * φ ^ n * δ) comm
  have order := (((h.isLift.pow n).deck_mul (inv_mem mem)).mul_deck mem).preservesOrder
  have deck : δ⁻¹ * φ ^ n * δ * (φ ^ n)⁻¹ ∈ T.deck := by
    simpa only [mul_assoc] using mul_mem (inv_mem mem) ((h.isLift.pow n).conj_mem mem)
  obtain ⟨k, eq⟩ : ∃ k : ℤ, δ⁻¹ * φ ^ n * δ = c ^ k * φ ^ n := by
    obtain ⟨τ, root, m, -, power, generates⟩ := exists_root h.mem hc
    obtain rfl : τ = c := by simpa [h.primitive τ root m power] using power
    simpa only [mul_inv_eq_iff_eq_mul] using generates _ deck fun x => by
      rw [← apply_mem_leftOf_conj (IsLift.of_mem deck).preservesOrder (x := x),
        (comm.mul_left (h.commute.pow_left n).inv_left).eq, mul_inv_cancel_right]
  have zero {x : Cusp} {i : ℤ} (moves : (δ⁻¹ * φ ^ n * δ) x = (c ^ i) x) : i = 0 := by
    have still {y : Cusp} (fixed : (φ ^ n) y = y) :=
      shift_eq hc order comm moves (y := δ⁻¹ y) (j := 0) (by simp [fixed])
    simp only [Separates, mem_leftOf_conj (IsLift.of_mem mem).preservesOrder] at separates
    have := still (top n)
    have := still (far n)
    tauto
  have near := zero (x := ⊤) (i := k) (by rw [eq, Perm.mul_apply, top])
  have beyond := zero (x := t ⊤) (i := k + n) (by rw [eq, Perm.mul_apply, h.pow_apply, zpow_add]; rfl)
  omega

/-- The path `c` is a simple curve. -/
theorem isCurve : T.IsCurve c := by
  refine ⟨h.mem, h.apply_ne, h.primitive, fun δ mem crosses => ?_⟩
  have same : T.SameCurve c (δ * c * δ⁻¹) := ⟨δ, mem, rfl⟩
  obtain ⟨k, separates⟩ := crosses.symm.exists_separates
    (isHyperbolic (same.mem h.mem) (crosses.symm.apply_ne (same.mem h.mem))) h.mem ⊤
  have back := inv_mem (zpow_mem h.mem k)
  exact h.not_separates h.commute (same.trans ⟨_, back, rfl⟩)
    (by simpa using (separates_conj (IsLift.of_mem back).preservesOrder).2 separates)

/-- No lift of `c`, in either direction, crosses a translate of an arc that is fixed. -/
private theorem same_side (fixed : Commute φ γ) (mem : δ ∈ T.deck) (hβ : T.SameCurve c β ∨ T.SameCurve c⁻¹ β) :
    δ ⊤ ∈ leftOf β ↔ δ (γ ⊤) ∈ leftOf β := by
  have system := (h.isCurve.isTwisting 1).isCurveSystem
  have hβ := system.conj_mem β hβ _ (inv_mem mem)
  have key : ⊤ ∈ leftOf (δ⁻¹ * β * δ⁻¹⁻¹) ↔ γ ⊤ ∈ leftOf (δ⁻¹ * β * δ⁻¹⁻¹) := by
    rcases id hβ with same | same
    · exact not_not.1 (h.not_separates fixed same)
    · have same := same.inv
      rw [inv_inv c] at same
      simpa only [(system.isHyperbolic hβ).mem_leftOf_inv, not_iff_not] using not_not.1 (h.not_separates fixed same)
  rwa [mem_leftOf_conj (IsLift.of_mem mem).inv.preservesOrder, mem_leftOf_conj (IsLift.of_mem mem).inv.preservesOrder,
    inv_inv] at key

/-- The generator `t` crosses the axis of `c`, and no other lift of the curve. -/
private theorem axesCrossed_generator :
    axesCrossed {β | T.SameCurve c β ∨ T.SameCurve c⁻¹ β} ⊤ (t ⊤) = [c ^ handedness c] := by
  have curve := h.isCurve
  have system := (curve.isTwisting 1).isCurveSystem
  set R := {β | T.SameCurve c β ∨ T.SameCurve c⁻¹ β}
  have opposite : ¬ (⊤ ∈ leftOf c ↔ t ⊤ ∈ leftOf c) := fun side => zero_ne_one <|
    shift_eq curve.isHyperbolic h.isLift.preservesOrder h.commute h.apply_top (h.pow_apply 1) side
  -- The regions of `∞` and of `t ∞` are both invariant under `c`, so only its axis lies between them.
  have between {β : Perm Cusp} (mem : β ∈ R) (right : ⊤ ∉ leftOf β) (left : t ⊤ ∈ leftOf β) : β = c ∨ β = c⁻¹ := by
    have order := curve.isHyperbolic.preservesOrder
    have invariant {δ : Perm Cusp} (mem : δ ∈ T.deck) (fixed : Commute φ (δ⁻¹ * c * δ)) :
        conjSet c (regionAt R (δ ⊤)) = regionAt R (δ ⊤) := by
      rw [conjSet_regionAt order, preserves_iff.1 (system.preserves h.mem)]
      exact Set.ext fun β => and_congr_right fun hβ : β ∈ R =>
        not_congr (by simpa using (h.same_side fixed mem hβ).symm)
    have fixed : Commute φ (t⁻¹ * c * t) := mul_inv_eq_iff_eq_mul.1 <| calc
      φ * (t⁻¹ * c * t) * φ⁻¹ = (φ * t * φ⁻¹)⁻¹ * (φ * c * φ⁻¹) * (φ * t * φ⁻¹) := by simp [mul_assoc]
      _ = t⁻¹ * c * t := by rw [h.conj, h.commute.eq]; simp [mul_assoc]
    have comm := system.conj_eq_of_conjSet_eq order (system.isRegion_regionAt ⊤) (system.isRegion_regionAt (t ⊤))
      (invariant (one_mem _) h.commute) (invariant h.generator_mem fixed) ⟨mem, right⟩ fun h => h.2 left
    obtain ⟨k, eq⟩ := curve.exists_zpow_of_conj_eq (system.isCurve β mem).mem
      (mul_inv_eq_iff_eq_mul.2 (mul_inv_eq_iff_eq_mul.1 comm).symm)
    exact ((system.isCurve β mem).eq_of_zpow_eq curve one_ne_zero ((zpow_one β).trans eq)).imp And.left And.left
  refine AxesCrossed.eq ⟨fun β => ?_, List.pairwise_singleton ..⟩
  have : c ∈ R ∧ c⁻¹ ∈ R := ⟨.inl (.refl _), .inr (.refl _)⟩
  have flip (x : Cusp) := curve.isHyperbolic.mem_leftOf_inv (x := x)
  rw [handedness, apply_ite (c ^ · : ℤ → _), zpow_neg_one, zpow_one, List.mem_singleton]
  clear_value R
  grind

/-- **The class is the Dehn twist about `c`, or its inverse,** since the two act alike on the generators. -/
theorem eq_twist : φ = T.twist c ^ handedness c := by
  have twisting := h.isCurve.isTwisting 1
  have crossed := h.axesCrossed_generator
  set R := {β | T.SameCurve c β ∨ T.SameCurve c⁻¹ β}
  have conj : φ ^ handedness c * t * (φ ^ handedness c)⁻¹ = c ^ handedness c * t := by
    unfold handedness
    split_ifs
    · simpa [mul_assoc, h.commute.inv_left.left_comm] using congrArg (c⁻¹ * φ⁻¹ * · * φ) h.conj.symm
    · exact h.conj
  have eq : T.twist c = φ ^ handedness c := T.eq_of_conj_eq fun γ mem => by
    refine MonoidHom.eqOn_closure (f := (MulAut.conj (T.twist c)).toMonoidHom)
      (g := (MulAut.conj (φ ^ handedness c)).toMonoidHom) ?_ (h.generates mem)
    rintro γ (rfl | ⟨mem, fixed⟩)
    · exact (twisting.multitwist_conj h.generator_mem).trans (.trans (by simp [twistShift, crossed]) conj.symm)
    · refine (twisting.multitwist_conj mem).trans (eq_mul_inv_of_mul_eq ?_)
      rw [twistShift_eq_one (R := R) (x := ⊤) (y := γ ⊤) fun β hβ => not_not.2 (h.same_side fixed (one_mem _) hβ),
        one_mul, (fixed.zpow_left _).eq]
  rw [eq, ← zpow_mul, handedness]
  split_ifs <;> simp

end Transvects

/-- The hypotheses can be checked on words in a free basis. A loop on which some cohomology class `b` has the value `±1`
is neither a proper power nor peripheral. -/
theorem Marking.Induces.transvects {α : Type} {W : List (α × Bool)} {M : Marking W} {ψ : FreeGroup α →* FreeGroup α}
    (acts : M.Induces φ ψ) (hW : IsBoundaryWord W) (boundary : ψ (.mk W) = .mk W) {c t : FreeGroup α} (fixed : ψ c = c)
    (moved : ψ t = c * t) (generates : ∀ a, .of a ∈ Subgroup.closure (insert t {w | ψ w = w}))
    (b : FreeGroup α →* Multiplicative ℤ) (unit : (b c).toAdd.natAbs = 1) :
    Transvects M.T φ (M.iso c).1 (M.iso t).1 := by
  have commute {w : FreeGroup α} (h : ψ w = w) : Commute φ (M.iso w).1 := mul_inv_eq_iff_eq_mul.1 (by rw [acts.conj, h])
  refine ⟨acts.isLift, acts.apply_top_iff.2 boundary, (M.iso c).2, fun x eq => ?_, fun δ mem n eq => ?_, commute fixed,
    (M.iso t).2, by simp [acts.conj, moved], fun γ mem => ?_⟩
  · simp [M.eq_one_of_apply_eq hW b eq] at unit
  · obtain ⟨w, rfl⟩ := M.exists_word mem
    obtain rfl : w ^ n = c := M.iso.injective (Subtype.ext (by simpa using eq))
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Int.natAbs_mul] at unit
    exact Nat.eq_one_of_mul_eq_one_right unit
  · obtain ⟨w, rfl⟩ := M.exists_word mem
    have mem := (Subgroup.closure_le _).2 (Set.range_subset_iff.2 generates)
      ((FreeGroup.closure_range_of _).ge (Subgroup.mem_top w))
    refine (Subgroup.mem_comap (f := M.T.deck.subtype.comp M.iso.toMonoidHom)).1 ((Subgroup.closure_le _).2 ?_ mem)
    rintro w (rfl | fixed)
    exacts [Subgroup.subset_closure (.inl rfl), Subgroup.subset_closure (.inr ⟨Subtype.prop _, commute fixed⟩)]

end MappingClasses
