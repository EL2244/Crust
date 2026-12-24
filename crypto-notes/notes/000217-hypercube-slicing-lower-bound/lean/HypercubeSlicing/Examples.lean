import HypercubeSlicing.SlicingNumber
import HypercubeSlicing.Parity.GatesAndWires
import HypercubeSlicing.Parity.UsualCircuit
import Shared.Complexity.Boolean.GateSets

/-!
# Checks on the definitions

These are not part of any proof. That the hypotheses of the statements can be met is shown where the objects are built:
`halving_slicesEveryEdge`, `paterson_slicesEveryEdge`, `exists_affine_hyperplanes`, `usual_parity_circuit` and
`admissible_coinTosses`.
-/

namespace HypercubeSlicing

open Cube Complexity

variable {n : ℕ} (ℓ : Hyperplane (Fin n)) (x : Vertex (Fin n)) (i : Fin n)

/-- It does not matter by which end an edge is named. -/
theorem slices_from_either_end : ℓ.Slices (flipAt i x) i ↔ ℓ.Slices x i := by
  rw [Hyperplane.Slices, Hyperplane.Slices, flipAt_flipAt, mul_comm]

/-- A hyperplane through an end of an edge does not slice it. -/
theorem touching_is_not_slicing (h : ℓ.eval x = 0) : ¬ℓ.Slices x i := by simp [Hyperplane.Slices, h]

/-- Nor does a hyperplane that is parallel to the edge. In particular, the weights `w = 0` slice nothing. -/
theorem parallel_is_not_slicing (h : ℓ.w i = 0) : ¬ℓ.Slices x i := fun slices =>
  (sq_nonneg (ℓ.eval x)).not_gt (by simpa [h] using slices.eval_sq_lt)

/-- A function depends on a bit exactly when it changes along some edge in that direction. -/
theorem dependsOnBit_iff_changes (f : Vertex (Fin n) → Bool) : DependsOnBit f i ↔ ∃ x, f (flipAt i x) ≠ f x := by
  rw [DependsOnBit, ← not_forall, not_iff_not]
  refine ⟨fun h x => h fun _ other => flipAt_of_ne other x, fun h x y agree => ?_⟩
  obtain rfl | rfl : x = y ∨ x = flipAt i y := by
    rw [show x = Function.update y i (x i) from Function.eq_update_iff.2 ⟨rfl, agree⟩]
    obtain bit | bit := BitType.eq_or_eq_not (x i) (y i) <;> simp [bit, flipAt_eq_update]
  exacts [rfl, h y]

/-- Our threshold gates, with real weights, are exactly the shared library's threshold gates, with integer weights. -/
theorem isThreshold_iff_threshold_gate (g : Gate) : IsThreshold g.fn ↔ GateSet.threshold g := by
  rw [GateSet.threshold_iff_real]
  constructor
  · rintro ⟨ℓ, h⟩
    exact ⟨ℓ.w, ℓ.c, fun x => by rw [Bool.eq_iff_iff, h, Hyperplane.eval, sub_nonneg, decide_eq_true_iff]⟩
  · rintro ⟨w, c, h⟩
    exact ⟨⟨w, c⟩, fun x => by rw [h, Hyperplane.eval, sub_nonneg, decide_eq_true_iff]⟩

/-! ## Objects that fail -/

/-- One line does not slice the four edges of a square, so two are needed. -/
theorem slicingNumber_two : slicingNumber 2 = 2 := by
  refine (slicingNumber_le_self 2).antisymm (not_lt.1 fun few => ?_)
  obtain ⟨ℓ, every⟩ := exists_slicesEveryEdge 2
  have : Subsingleton (Fin (slicingNumber 2)) := Fin.subsingleton_iff_le_one.2 (by omega)
  obtain ⟨g, bottom⟩ := every ![false, false] 0
  obtain ⟨h, left⟩ := every ![false, false] 1
  obtain ⟨k, top⟩ := every ![false, true] 0
  obtain rfl := Subsingleton.elim g h
  obtain rfl := Subsingleton.elim g k
  simp [Hyperplane.Slices, Hyperplane.eval, flipAt_apply, mul_neg_iff, mul_pos_iff] at bottom left top
  grind

/-- In dimension one million, Theorem 1.1(b) has passed `√n`: a thousand hyperplanes do not suffice. -/
theorem slicingNumber_million : 1000 < slicingNumber 1000000 := by
  have log : ⌈Real.logb 2 (1000000 : ℕ)⌉₊ = 20 := by
    rw [← Nat.cast_ofNat (n := 2), Real.natCeil_logb_natCast]
    decide +kernel
  have := le_slicingNumber (n := 1000000) (by norm_num)
  rw [log] at this
  exact Nat.cast_lt (α := ℝ).1 (this.trans_lt' (by norm_num))

/-- The parity of two bits is not a threshold function. -/
theorem parity_is_not_threshold : ¬IsThreshold (parityOf : Vertex (Fin 2) → Bool) := fun h =>
  absurd (h.diagonals (a := ![false, false]) (b := ![true, false]) (c := ![false, true]) (d := ![true, true])
    (by decide) (by unfold parityOf; decide) (by unfold parityOf; decide)) (by unfold parityOf; decide)

/-- Fixed exponents do not have the properties (3.2). -/
theorem fixed_exponents_are_not_admissible {m : ℕ} (k : Fin (m + 1) → ℕ) : ¬Admissible (.pure k) := by
  intro h
  have hk : AllPositive k := by
    by_contra zero
    have := h.positive
    norm_num [Law.pr, Law.pure, zero] at this
  have lower : k ≠ k - e 0 := fun same => by
    have := congrFun same 0
    have := hk 0
    grind [sub_e_apply]
  have := h.mass_le k hk 0
  norm_num [Law.mass, Law.pr, Law.pure, lower] at this

/-! ## Objects that meet the hypotheses -/

/-- The hypotheses of Corollary 4.1 are met by the layers of the usual circuit. -/
theorem exists_layers_for_parity (n : ℕ) :
    ∃ (f : Fin (n + 1) → Vertex (Fin n) → Bool) (top : Vertex (Fin n ⊕ Fin (n + 1)) → Bool),
      (∀ g, IsThreshold (f g)) ∧ IsThreshold top ∧ ∀ x, top (Sum.elim x fun g => f g x) = parityOf x := by
  obtain ⟨C, ⟨threshold, depth, correct⟩, size, -⟩ := usual_parity_circuit n
  rw [← size]
  exact ⟨firstLayer C, topLayer C, isThreshold_firstLayer threshold, isThreshold_topLayer threshold,
    fun x => by rw [topLayer_firstLayer depth, correct]⟩

/-- The hyperplanes `xᵢ = 1/2` miss the vertices and slice no edge twice. -/
theorem halving_slices_once : MissesVertices (halving (n := n)) ∧
    ∀ x i (g h : Fin n), (halving g).Slices x i → (halving h).Slices x i → g = h :=
  ⟨fun g x zero => touching_is_not_slicing _ x g zero ((halving_slices_iff g g x).2 rfl),
    fun x i g h hg hh => ((halving_slices_iff g i x).1 hg).trans ((halving_slices_iff h i x).1 hh).symm⟩

/-- The set `B` of Lemma 3.2 can be nonempty: cut a single edge at 1/4 and at 3/4. -/
theorem exists_smallSpread :
    SmallSpread (ι := Unit) ![⟨fun _ => 1, 1 / 4⟩, ⟨fun _ => 1, 3 / 4⟩] () ![1, 1] := by
  have ends (φ : Vertex Unit → ℝ) : ∑ x, φ x = φ (fun _ => true) + φ (fun _ => false) := by
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
    rfl
  refine ⟨0, ?_⟩
  simp only [quotientSize, normSq, ends, P, Fin.prod_univ_two, sub_e_apply, Hyperplane.eval]
  norm_num

end HypercubeSlicing
