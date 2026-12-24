import Vrf.Lattice.Proof.Rate.Plan
import Vrf.Math.Leftover.Main
import Common.Tools.Given
import Common.Tools.GaussVec
/-! # Ends that meet the bounds, and Lemma 8 for them -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Vrf.Core Vrf.Streams Vrf.Lattice.Streams Vrf.Leftover Finset
open scoped ENNReal
variable {α : Type} {a : ℝ≥0∞} {p p' : PMF α} {test : α → Prop} {P : Params}

/-- p' is p given the test, which has the chance a. -/
def Part (a : ℝ≥0∞) (p' p : PMF α) (test : α → Prop) : Prop := ∀ x, a * p' x = ind (test x) * p x
theorem Part.given (p : PMF α) (test : α → Prop) : Part (p.toOuterMeasure {x | test x}) (given p test) p test := fun b => by
  rw [← mean_ind_eq, mul_mean_given, ← mean_ind_eq p b, ← mean_mul]
  refine mean_congr _ fun x _ => ?_
  by_cases e : x = b
  · subst e; unfold ind; split_ifs <;> simp_all
  · simp [ind_neg e]
theorem Part.each (h : Part a p' p test) (n : ℕ) :
    Part (a ^ n) (each n fun _ => p') (each n fun _ => p) fun v => ∀ i, test (v i) := fun v => by
  have : ind (∀ i, test (v i)) = ∏ i, ind (test (v i)) := by
    by_cases e : ∀ i, test (v i)
    · simp [ind_pos e, ind_pos (e _)]
    · obtain ⟨i, hi⟩ := not_forall.1 e
      rw [ind_neg e, prod_eq_zero (mem_univ i) (ind_neg hi)]
  rw [each_apply, each_apply, this, ← prod_mul_distrib, ← prod_congr rfl fun i _ => h (v i), prod_mul_distrib]
  simp
theorem Part.mean (h : Part a p' p test) (g : α → ℝ≥0∞) : a * mean p' g = mean p fun x => ind (test x) * g x := by
  unfold Common.mean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by rw [← mul_assoc, h x]; ring

variable (P) in
/-- The chances of the bounds. -/
def cShare : ℝ≥0∞ := (Walk.damped P).toOuterMeasure {a | |a| ≤ 8} ^ P.T
variable (P) in
def zShare : ℝ≥0∞ := ((gauss √P.var).toOuterMeasure {a | |a| ≤ P.Z} ^ 256) ^ P.n0
theorem zShare_ne : zShare P ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (event_ne_top _ _))
theorem cShare_eq : (cShare P).toReal = cMeets P := ENNReal.toReal_pow _ _
theorem zShare_eq : (zShare P).toReal = zMeets P := by rw [zShare, ← pow_mul, ENNReal.toReal_pow]; rfl
theorem one_le_two_mul (h : 1 / 2 ≤ zMeets P) : 1 ≤ 2 * zShare P := by
  rw [← ENNReal.toReal_le_toReal (by simp) (ENNReal.mul_ne_top (by simp) zShare_ne), ENNReal.toReal_mul, zShare_eq]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]; linarith
def ZBound (z : Lattice.Vec P.n0) : Prop := ∀ i k, |z i k| ≤ P.Z
theorem part_z : Part (zShare P) (vecLaw (zIn P) P.n0) (vecLaw (gauss √P.var) P.n0) ZBound :=
  ((Part.given _ _).each 256).each P.n0
theorem mean_parts (c z m m' : PMF ℤ) (g : State P → ℝ≥0∞) : mean (Draw.parts P c z m m') g =
    mean (each _ fun _ => c) fun c => mean (vecLaw z _) fun z => mean (both (blocksLaw m _ _) (blocksLaw m' _ _)) fun w => g (c, z, w) := by
  simp only [Draw.parts, Streams.both, mean_bind, mean_map]
/-- An end inside the bounds is a c with a state by weight whose z meets its bound. -/
theorem mean_inside (g : State P → ℝ≥0∞) : zShare P * mean (inside P) g =
    mean (each _ fun _ => cIn P) fun c => mean (withC P c) fun y => ind (ZBound y.2.1) * g y := by
  simp only [inside, withC, Draw.exact, mean_map, mean_parts, mean_const]
  rw [← mean_mul]
  refine mean_congr _ fun c _ => ?_
  rw [part_z.mean]
  simp only [mean_mul]; rfl
theorem mean_survivor (g : State P → ℝ≥0∞) :
    cShare P * zShare P * mean (inside P) g = mean (Walk.survivor P) fun y => ind (Bounded y) * g y := by
  rw [inside, Walk.survivor, mean_parts, mean_parts, mul_assoc, ← mean_mul, cShare, cIn, ((Part.given _ _).each _).mean]
  refine mean_congr _ fun c _ => ?_
  rw [part_z.mean, ← mean_mul]
  refine mean_congr _ fun z _ => ?_
  simp only [Bounded, ind_and, mul_assoc, mean_mul]; rfl
theorem withC_fst {c : Fin P.T → ℤ} {y : State P} (h : y ∈ (withC P c).support) : y.1 = c := by
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl

theorem scale_gap {a b x x' y y' : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a * x = b * y) (h' : a * x' = b * y') :
    a * (x - x' + (x' - x)) = b * (y - y' + (y' - y)) := by
  simp only [mul_add, ENNReal.mul_sub fun _ _ => ha, ENNReal.mul_sub fun _ _ => hb, h, h']
theorem transfer : Transfer := fun P G W _ _ H e others side f half h r hr => by
  let C := each P.T fun _ => cIn P
  let r' (u : Drawn P) (y : State P) := ind (ZBound y.2.1) * r u y
  have key (u : Drawn P) : zShare P * lumps H (inside P) (r (others u)) (fun y => (y.1, side y)) (fun y => f y.1 u y) =
      mean C fun c => lumps H (withC P c) (r' (others u)) side (f c u) := by
    have one (c w g) : zShare P * Leftover.law (inside P) (r (others u)) (fun y => ((y.1, side y), f y.1 u y)) ((c, w), g) =
        C c * Leftover.law (withC P c) (r' (others u)) (fun y => (side y, f c u y)) (w, g) := by
      rw [Leftover.law, mean_inside, ← mean_ind_eq C c, ← mean_mul_const]
      refine mean_congr _ fun c' _ => ?_
      unfold Leftover.law
      by_cases e : c' = c
      · subst e
        rw [ind_pos rfl, one_mul]
        exact mean_congr _ fun y hy => by simp [withC_fst hy, r', mul_assoc]
      · rw [ind_neg e, zero_mul]
        exact nonpos_iff_eq_zero.1 (mean_le _ fun y hy => by simp [withC_fst hy, ind_neg, e])
    simp only [lumps, l1]
    rw [Common.mean, ← ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun c => ?_
    rw [← ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    refine tsum_congr fun w => tsum_congr fun g => scale_gap zShare_ne (C.apply_ne_top c) (one c w g) ?_
    simp only [blur, ← mean_mul, one]
  calc _ ≤ mean (drawnLaw P) fun u => 2 * mean C fun c => lumps H (withC P c) (r' (others u)) side (f c u) :=
        mean_mono _ fun u _ => by rw [← key, ← mul_assoc]; exact le_mul_of_one_le_left' (one_le_two_mul half)
    _ ≤ _ := by
        rw [mean_mul, mean_comm]
        exact mul_le_mul_right (mean_le _ fun c _ => h c r' fun u y => mul_le_one' (ind_le_one _) (hr u y)) _
end Vrf.Lattice.Rate
