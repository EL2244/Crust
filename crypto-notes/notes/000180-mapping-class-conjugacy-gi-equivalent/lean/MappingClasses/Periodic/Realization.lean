import MappingClasses.Cover.Weight
import MappingClasses.Periodic.Order
import MappingClasses.Periodic.Darts

/-!
# Nielsen realization on a punctured surface

Where the paper cites Fact 6.4 for an invariant metric, we construct an invariant decomposition into polygons, for a
cyclic group. The determinant of two cusps, in absolute value, measures the length of the arc between them. Its product
over the powers of a periodic class is an invariant length.

Discard every arc that is longer than both other sides of some ideal triangle. The remaining arcs join up all cusps, by
induction on the length. No two of them cross, because by Ptolemy's relation at least one diagonal of each quadrilateral
has been discarded.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T : Triangulation} {g : Perm Cusp}

/-- In every quadrilateral, the product of the diagonals exceeds the product of two opposite sides. -/
structure IsStrictlyPtolemaic (W : Cusp → Cusp → ℕ) : Prop where
  symm : ∀ a b, W a b = W b a
  lt : ∀ {a b c d}, Linked a b c d → W a c * W b d < W a b * W c d

/-- The chords that are not strictly the longest side of any triangle. -/
def shortChords (W : Cusp → Cusp → ℕ) : Set Chord :=
  {a | a.1 ≠ a.2 ∧ ∀ c, W a.1 a.2 ≤ W a.1 c ∨ W a.1 a.2 ≤ W a.2 c}

namespace IsStrictlyPtolemaic

variable {W : Cusp → Cusp → ℕ} (h : IsStrictlyPtolemaic W)
include h

/-- The short chords join up all cusps. -/
theorem joined (a b : Cusp) : Joined (shortChords W) a b := by
  induction length : W a b using Nat.strong_induction_on generalizing a b with | _ n ih
  subst length
  by_cases eq : a = b
  · exact eq ▸ .refl
  by_cases! short : ∀ c, W a b ≤ W a c ∨ W a b ≤ W b c
  · exact .single ⟨eq, short⟩
  · obtain ⟨c, first, second⟩ := short
    exact (ih _ first a c rfl).trans (ih _ second c b (h.symm ..))

/-- Short chords do not cross. -/
theorem not_linked {a b c d : Cusp} (ab : (a, b) ∈ shortChords W) (cd : (c, d) ∈ shortChords W) : ¬ Linked a b c d := by
  intro linked
  have split {x y u v : ℕ} (lt : x * y < u * v) : (x < u ∨ y < v) ∧ (x < v ∨ y < u) := by
    constructor <;> by_contra! le
    exacts [lt.not_ge (Nat.mul_le_mul le.1 le.2), lt.not_ge (Nat.mul_comm .. ▸ Nat.mul_le_mul le.1 le.2)]
  have := split (h.lt linked)
  have := split (h.lt linked.swap_right)
  have := ab.2 c
  have := ab.2 d
  have := cd.2 a
  have := cd.2 b
  simp only [h.symm c a, h.symm c b, h.symm d] at *
  omega

/-- The cell structure that an invariant length determines. -/
def cellulation {G : Subgroup (Perm Cusp)} (deck_le : T.deck ≤ G) (order : ∀ γ ∈ G, PreservesOrder γ)
    (invariant : ∀ γ ∈ G, ∀ a b, W (γ a) (γ b) = W a b) : Cellulation T G :=
  have apply_mem (γ) (mem : γ ∈ G) {a b} (ab : (a, b) ∈ shortChords W) : (γ a, γ b) ∈ shortChords W :=
    ⟨γ.injective.ne ab.1, γ.surjective.forall.2 fun c => by simpa only [invariant γ mem] using ab.2 c⟩
  { edges := shortChords W
    isLiftedSystem := ⟨(·.1), fun {a b} ab => ⟨ab.1.symm, fun c => h.symm a b ▸ (ab.2 c).symm⟩,
      fun mem => apply_mem _ (deck_le mem), h.not_linked⟩
    joined := h.joined, deck_le, preservesOrder := order, apply_mem }

end IsStrictlyPtolemaic

/-- The product of the determinants of a chord and its first `n` images. -/
def orbitLength (g : Perm Cusp) (n : ℕ) (a b : Cusp) : ℕ :=
  ∏ j ∈ Finset.range (n + 1), (Cusp.det ((g ^ j) a) ((g ^ j) b)).natAbs

theorem isStrictlyPtolemaic_det : IsStrictlyPtolemaic fun a b => (Cusp.det a b).natAbs where
  symm a b := by rw [Cusp.det_comm a b, Int.natAbs_neg]
  lt {a b c d} linked := by
    have ne : a ≠ d ∧ b ≠ c := by by_picture [linked]
    have := mul_pos (Cusp.abs_det_pos ne.1) (Cusp.abs_det_pos ne.2)
    have := linked.ptolemy
    zify
    linarith

theorem isStrictlyPtolemaic_orbitLength (hg : PreservesOrder g) (n : ℕ) : IsStrictlyPtolemaic (orbitLength g n) where
  symm a b := Finset.prod_congr rfl fun _ _ => isStrictlyPtolemaic_det.symm ..
  lt linked := by
    simp only [orbitLength, ← Finset.prod_mul_distrib]
    induction n with
    | zero => simpa using isStrictlyPtolemaic_det.lt linked
    | succ n ih =>
      rw [Finset.prod_range_succ _ (n + 1), Finset.prod_range_succ _ (n + 1)]
      exact Nat.mul_lt_mul'' ih (isStrictlyPtolemaic_det.lt ((hg.pow _).linked linked))

private theorem natAbs_det_apply {γ : Perm Cusp} (mem : γ ∈ T.deck) (a b : Cusp) :
    (Cusp.det (γ a) (γ b)).natAbs = (Cusp.det a b).natAbs := by
  zify
  exact modular.abs_det_apply (T.deck_le_modular mem) a b

/-- The product over a whole period is invariant under all lifts of the powers of the class. -/
theorem orbitLength_apply (hg : IsLift T T g) {n : ℕ} (periodic : g ^ (n + 1) ∈ T.deck) :
    ∀ γ ∈ T.overgroup g, ∀ a b, orbitLength g n (γ a) (γ b) = orbitLength g n a b := by
  let isometries : Subgroup (Perm Cusp) :=
    { carrier := {γ | ∀ a b, orbitLength g n (γ a) (γ b) = orbitLength g n a b}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun h h' a b => (h _ _).trans (h' a b)
      inv_mem' := fun {γ} h a b => by simpa using (h (γ⁻¹ a) (γ⁻¹ b)).symm }
  refine sup_le (c := isometries) (fun γ mem a b => Finset.prod_congr rfl fun j _ => ?_)
    (Subgroup.zpowers_le.2 fun a b => ?_)
  · simpa using natAbs_det_apply ((hg.pow j).conj_mem mem) ((g ^ j) a) ((g ^ j) b)
  · simp only [orbitLength, ← Perm.mul_apply, ← pow_succ]
    rw [Finset.prod_range_succ, Finset.prod_range_succ', natAbs_det_apply periodic]
    rfl

namespace Triangulation.IsPeriodic

/-- **Fact 6.4** for a cyclic group, with a cell structure in place of the metric. -/
theorem nonempty_cellulation (h : T.IsPeriodic g) (hg : IsLift T T g) : Nonempty (Cellulation T (T.overgroup g)) := by
  obtain ⟨_ | n, pos, mem⟩ := h
  · omega
  exact ⟨(isStrictlyPtolemaic_orbitLength hg.preservesOrder n).cellulation deck_le_overgroup
    (fun _ mem => (isLift_of_mem_overgroup hg mem).preservesOrder) (orbitLength_apply hg mem)⟩

/-- **The bound (6.2)** for a cyclic group. The order of a periodic class is at most the number `2m` of oriented edges,
since its powers permute the oriented arcs of its cell structure freely. -/
theorem order_le (h : T.IsPeriodic g) (hg : IsLift T T g) : T.order g ≤ T.size := by
  obtain ⟨C⟩ := h.nonempty_cellulation hg
  obtain ⟨x, -⟩ := C.exists_tail_eq ⊤
  have mem (i : ℕ) : g ^ i ∈ T.overgroup g := pow_mem self_mem_overgroup i
  obtain ⟨i, j, lt, le, γ, deck, tail, head⟩ := C.isLiftedSystem.isArcSystem.exists_sameArc
    (fun i => ((g ^ i) x.tail, (g ^ i) x.head)) fun i _ => C.apply_mem _ (mem i) x.mem
  have eq : γ * g ^ i = g ^ j := congrArg Subtype.val <| IsCancelSMul.right_cancel (G := T.overgroup g)
    ⟨_, mul_mem (C.deck_le deck) (mem i)⟩ ⟨_, mem j⟩ x (Cellulation.Dart.ext tail head)
  have : T.order g ≤ j - i := h.isLeast_order.2 ⟨by omega, by rwa [pow_sub _ lt.le, ← eq, mul_inv_cancel_right]⟩
  omega

end Triangulation.IsPeriodic

end MappingClasses
