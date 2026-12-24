import WalkingOut.Definitions.Pairs
import WalkingOut.Staircases.Routes

/-!
# Pairs of points form a staircase

The offset of a pair of group elements follows equation (9.2) along every route. So if Bob can bring every offset to 1
in `L` steps, whatever the masks are, then every route ends in a pair of equal points. A random pair is equal with
probability `1 / |xG|`.
-/

noncomputable section
namespace WalkingOut
open MulAction
open scoped RightActions
variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] {D L : ℕ}

/-! ## Equal points are rare -/

/-- For uniform `g`, the point `xg` is uniform on the orbit of `x`. -/
theorem pr_point_eq [Finite G] (x : X) (c : G) :
    ((unif G).pr fun g => x <• g = x <• c) = 1 / Nat.card (orbit Gᵐᵒᵖ x) := by
  let point (g : G) : orbit Gᵐᵒᵖ x := ⟨x <• g, mem_orbit _ _⟩
  have onto : point.Surjective := fun ⟨_, g, e⟩ => ⟨g.unop, Subtype.ext e⟩
  have := Finite.of_surjective point onto
  have := Nonempty.intro (point 1)
  have uniform : law point = unif _ := law_eq_unif_of_symm <| onto.forall₂.2 fun a b =>
    ⟨.mulRight (b⁻¹ * a), fun g => by simp [point, mul_smul, inv_smul_eq_iff]⟩
  rw [← mass_unif' (point c), ← uniform]
  exact (unif G).pr_congr fun g => (Subtype.ext_iff (a1 := point g) (a2 := point c)).symm

/-! ## Offsets -/

namespace Descent

/-- The offset `g'⁻¹ g` of `(g, g')`, which takes the point `xg'` to the point `xg`. -/
def offsetOf (g : G × G) : G := g.2⁻¹ * g.1

/-- **Equation (9.2).** The mask `h` acts on both elements. The move `m` and the correction `w` act on the second. -/
theorem offsetOf_advance (g : G × G) (m h w : G) :
    offsetOf (g * (1, m) * (h, h) * (1, w)) = w⁻¹ * h⁻¹ * (m⁻¹ * offsetOf g) * h := by
  simp [offsetOf, mul_assoc]

variable (R : Descent G D)

/-- The offset as Bob computes it, from the start of his route and his masks so far. -/
def trackedOffset (g₀ : G × G) (masks : List (G × G)) : G := masks.foldl (fun o h => R.next o h.1) (offsetOf g₀)

/-- Whatever the masks are, `L` steps bring every offset to 1. -/
def Descends (L : ℕ) : Prop := ∀ (o : G) (masks : List G), masks.length = L → masks.foldl R.next o = 1

/-- To show this, say when an offset is `within` `j` steps of 1, and check that each step brings it one closer. -/
theorem descends_of_progress (within : ℕ → G → Prop) (start : ∀ o, within L o) (arrived : ∀ o, within 0 o → o = 1)
    (progress : ∀ j < L, ∀ o h, within (j + 1) o → within j (R.next o h)) : R.Descends L := by
  suffices ∀ (masks : List G) (o : G), masks.length ≤ L → within masks.length o → masks.foldl R.next o = 1 from
    fun o masks length => this masks o length.le (length ▸ start o)
  intro masks
  induction masks with
  | nil => exact fun o _ => arrived o
  | cons h masks ih => exact fun o lt near => ih _ (Nat.le_of_lt lt) (progress _ lt o h near)

variable [DecidableEq X] (x : X)

/-- A mask applies one element to both points. -/
theorem exists_eq_of_mask (mask : (R.onPairs L x).H) : ∃ h : G, (mask : G × G) = (h, h) :=
  ⟨_, Prod.ext mask.property rfl⟩

/-- So it preserves the test. -/
theorem mask_preserves_test (g h : G × G) (mask : h ∈ (R.onPairs L x).H) :
    (R.onPairs L x).Z ((x, x) <• (g * h)) = (R.onPairs L x).Z ((x, x) <• g) := by
  refine decide_eq_decide.2 (show x <• (g.1 * h.1) = x <• (g.2 * h.2) ↔ x <• g.1 = x <• g.2 from ?_)
  rw [show h.1 = h.2 from mask, op_smul_mul, op_smul_mul, smul_left_cancel_iff]

/-- Bob knows the offset of every stair that he has made. -/
theorem offsetOf_route (g₀ : G × G) (f : Fin L → (R.onPairs L x).H) {j : ℕ} (le : j ≤ L) :
    offsetOf ((R.onPairs L x).route g₀ f j le) = R.trackedOffset g₀ ((R.onPairs L x).earlier f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨h, mask⟩ := R.exists_eq_of_mask x (f ⟨j, le⟩)
    let o := R.trackedOffset g₀ ((R.onPairs L x).earlier f j)
    rw [Staircase.route, Staircase.earlier_succ _ f le, mask, trackedOffset, List.foldl_append]
    exact (offsetOf_advance _ (R.move (R.index o)) h (R.correction o)).trans (by rw [ih]; rfl)

/-! ## The staircase -/

variable [Finite G]

/-- The test accepts a fraction `δ = 1 / |xG|` of the pairs. -/
theorem δ_onPairs : (R.onPairs L x).δ = 1 / Nat.card (orbit Gᵐᵒᵖ x) := by
  rw [Staircase.δ, pr_unif_prod, ← (unif G).ex_const (1 / _)]
  refine (unif G).ex_congr fun g => ?_
  rw [← pr_point_eq x g]
  exact (unif G).pr_congr fun g' => decide_eq_true_iff.trans eq_comm

variable {R x}

/-- **Pairs form a staircase,** if the descent takes `L` steps and the orbit of `x` has at least two points. -/
theorem onPairs_valid (descends : R.Descends L) (moved : ∃ g : G, x <• g ≠ x) : (R.onPairs L x).Valid where
  rare := by
    obtain ⟨g, moved⟩ := moved
    have := Finite.of_equiv G MulOpposite.opEquiv
    have two : 2 ≤ Nat.card (orbit Gᵐᵒᵖ x) :=
      (Set.one_lt_ncard (Set.finite_range _)).2 ⟨_, mem_orbit x (.op g), x, mem_orbit_self x, moved⟩
    rw [δ_onPairs]
    exact one_div_le_one_div_of_le two_pos (mod_cast two)
  reachesBottom g₀ f := by
    have arrived : offsetOf ((R.onPairs L x).route g₀ f L le_rfl) = 1 := by
      rw [offsetOf_route, trackedOffset, ← List.foldl_map]
      exact descends _ _ (by simp [Staircase.earlier])
    exact decide_eq_true (congrArg (fun g : G => x <• g) (inv_mul_eq_one.1 arrived).symm)

end Descent
end WalkingOut
