import MappingClasses.Examples.Ends
import MappingClasses.Examples.Sphere
import MappingClasses.Leaf.Turning

/-!
# The pseudo-Anosov class of Example 3.1

The class `h` of the sphere with four punctures is the affine map `(x, y) ↦ (5x + 2y + 1, 2x + y + 1)`. We put it
together from a quarter turn and a Dehn twist, and prove the four things that the example says about it. It permutes the
ends by `(1 4)(2 3)`, it is pseudo-Anosov, its symmetries are even on the ends, and every end returns after whole turns.
-/

noncomputable section

namespace MappingClasses.Examples

open Equiv Triangulation

variable {p q : Cusp} {δ φ ψ : Perm Cusp}

/-- The quarter turn about the centre of the unit square. -/
def quarter : Perm Cusp := isSquare_base.rotate.exists_isLift.choose

/-- The twist about the curve that surrounds `p₂` and `p₄`. -/
def shear : Perm Cusp := isSquare_base.halfTwist.halfTwist.exists_isLift.choose

/-- The linear part of `h` twists in opposite directions about a horizontal and a vertical curve. -/
def linear : Perm Cusp := shear⁻¹ * (quarter * shear * quarter⁻¹)

/-- The class `h`. Its linear part is followed by two half turns, which together translate by `(1, 1)`. -/
def stretch : Perm Cusp := quarter * quarter * sphere.loop p₁ * linear

private theorem quarter_spec :
    IsLift sphere sphere quarter ∧ quarter p₂ = p₄ ∧ quarter p₄ = p₃ ∧ quarter p₃ = p₁ ∧ quarter p₁ = p₂ :=
  isSquare_base.rotate.exists_isLift.choose_spec

private theorem shear_spec : IsLift sphere sphere shear ∧ shear p₂ = sphere.loop (sphere.loop p₂ p₄) p₂ ∧
    shear p₄ = sphere.loop p₂ p₄ ∧ shear p₃ = p₃ ∧ shear p₁ = p₁ :=
  isSquare_base.halfTwist.halfTwist.exists_isLift.choose_spec

private theorem isLift_linear : IsLift sphere sphere linear := shear_spec.1.inv.mul (quarter_spec.1.conj shear_spec.1)

theorem isLift_stretch : IsLift sphere sphere stretch :=
  ((quarter_spec.1.mul quarter_spec.1).mul_deck (loop_mem ..)).mul isLift_linear

/-! ## The affine map -/

private theorem covers_quarter : Covers quarter fun (x, y) => (y, 1 - x) := by
  obtain ⟨a, b, c, d, s, t, -, h⟩ := exists_affine quarter_spec.1
  have corners := And.intro (h p₁) (And.intro (h p₂) (h p₃))
  simp only [quarter_spec, isPosition.corners, Prod.mk.injEq] at corners
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0 ∧ s = 0 ∧ t = 1 := by omega
  exact fun p => (h p).trans (by simp only [Prod.mk.injEq]; omega)

private theorem covers_shear : Covers shear fun (x, y) => (x - 2 * y, y) := by
  obtain ⟨a, b, c, d, s, t, -, h⟩ := exists_affine shear_spec.1
  have corners := And.intro (h p₁) (And.intro (h p₄) (h p₃))
  simp only [shear_spec, isPosition.loop, isPosition.corners, Prod.mk.injEq] at corners
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = -2 ∧ c = 0 ∧ d = 1 ∧ s = 0 ∧ t = 0 := by omega
  exact fun p => (h p).trans (by simp only [Prod.mk.injEq]; omega)

/-- On positions, `h` is the affine map of the paper. -/
theorem covers_stretch : Covers stretch fun (x, y) => (5 * x + 2 * y + 1, 2 * x + y + 1) := fun p => by
  obtain ⟨p, rfl⟩ := quarter.surjective p
  obtain ⟨q, eq⟩ := shear.surjective (quarter (shear p))
  rw [show stretch (quarter p) = quarter (quarter (sphere.loop p₁ q)) by simp [stretch, linear, ← eq]]
  replace eq := congrArg position eq
  simp only [covers_quarter _, covers_shear _, isPosition.loop, isPosition.corners, Prod.mk.injEq] at eq ⊢
  omega

/-- It reverses the order of the four ends. In the paper's numbering, this is `(1 4)(2 3)`. -/
theorem endOf_stretch (p : Cusp) : endOf (stretch p) = (endOf p).rev := by
  have (x y : ℤ) : (5 * x + 2 * y + 1) % 2 = 1 - x % 2 ∧ (2 * x + y + 1) % 2 = 1 - y % 2 := by omega
  simp only [endOf, covers_stretch p, this, Fin.rev, Fin.mk.injEq]
  omega

/-! ## It is pseudo-Anosov -/

/-- No lift of a power fixes two points of the plane, because a quadratic form grows at every step. -/
private theorem position_eq_of_fixes {n : ℕ} (pos : 0 < n) (hδ : δ ∈ sphere.deck) (hp : (δ * stretch ^ n) p = p)
    (hq : (δ * stretch ^ n) q = q) : position p = position q := by
  let form (w : ℤ × ℤ) := w.1 * w.1 + 2 * w.1 * w.2 - w.2 * w.2
  let w (n : ℕ) := position ((stretch ^ n) p) - position ((stretch ^ n) q)
  have step (n : ℕ) : form (w (n + 1)) = form (w n) + 8 * ((w n).1 ^ 2 + (2 * (w n).1 + (w n).2) ^ 2) := by
    simp only [w, form, pow_succ' stretch, Perm.mul_apply, covers_stretch _, Prod.fst_sub, Prod.snd_sub]
    ring
  have grows : form (w (0 + 1)) ≤ form (w n) :=
    monotone_nat_of_le_succ (f := fun n => form (w n)) (fun n => step n ▸ le_add_of_nonneg_right (by positivity)) pos
  have returns : form (w n) = form (w 0) := by
    have signs := position_sub_of_mem hδ ((stretch ^ n) p) ((stretch ^ n) q)
    rw [← Perm.mul_apply, ← Perm.mul_apply, hp, hq] at signs
    obtain (eq : w 0 = _) | (eq : w 0 = _) := signs <;> rw [eq]
    simp only [w, form, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [step, returns] at grows
  have first : (w 0).1 ^ 2 = 0 := by linarith [sq_nonneg (w 0).1, sq_nonneg (2 * (w 0).1 + (w 0).2)]
  have second : (2 * (w 0).1 + (w 0).2) ^ 2 = 0 := by linarith [sq_nonneg (2 * (w 0).1 + (w 0).2)]
  rw [pow_two, mul_self_eq_zero] at first second
  exact sub_eq_zero.1 (Prod.ext first (show (w 0).2 = 0 by omega))

theorem hasEnds_corner : sphere.HasEnds corner := fun p => by
  simp only [puncture_eq_iff_endOf, endOf_corner]
  exact ⟨_, rfl, fun _ => id⟩

theorem sphere_type : sphere.genus = 0 ∧ sphere.vertices = 4 := by
  have four : sphere.vertices = 4 := by simpa using hasEnds_corner.vertices_eq
  exact ⟨by rw [genus, four]; rfl, four⟩

/-- The class `h` is pseudo-Anosov. A curve cuts the sphere into two pairs of pants. If the curve had a finite orbit, a
power of `h` would be the identity on a pair of pants with two of the punctures, and so fix two points of the plane. -/
theorem isPseudoAnosov_stretch : sphere.IsPseudoAnosov stretch := by
  refine ⟨fun ⟨n, pos, mem⟩ => ?_, fun γ finite => ?_⟩
  · simpa [isPosition.corners, Prod.ext_iff] using
      position_eq_of_fixes (p := p₁) (q := p₂) pos (inv_mem mem) (by rw [inv_mul_cancel]; rfl)
        (by rw [inv_mul_cancel]; rfl)
  obtain ⟨C, two⟩ := finite.1.exists_cut_of_genus_eq_zero sphere_type.1
  have small (i) : (C.piece i).size + (C.count - 1) * 6 ≤ 12 := C.size_add_le i
  choose i y δ hδ fibre using fun k => C.exists_cusp (corner k)
  obtain ⟨k, l, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by have := small (i 0); simp; omega)
  have first := fibre k
  have second := same ▸ fibre l
  have piece := C.isPiece (i k)
  have distinct : sphere.puncture (δ k (corner k)) ≠ sphere.puncture (δ l (corner l)) := by
    simpa only [puncture_deck_apply (hδ _)] using hasEnds_corner.injective.ne ne
  generalize δ k (corner k) = p, δ l (corner l) = q at first second distinct
  have pants (β) : ¬ (C.piece (i k)).IsCurve β := not_isCurve_of_size_le (p := y k) (q := y l)
    (by have := small (i k); omega) fun eq => by
      obtain ⟨g, hg, eq⟩ := puncture_eq_iff.1 eq
      have moves := (piece.induces_embed hg).fibre_apply (y := y k)
      rw [eq, first, second] at moves
      exact distinct (puncture_eq_iff.2 ⟨_, piece.embed_mem hg, by simpa using moves.symm⟩)
  obtain ⟨n, pos, keeps⟩ := C.system.exists_pow_preserves isLift_stretch <| by
    rintro β ⟨_, rfl, same | same⟩
    exacts [finite.of_sameCurve isLift_stretch same, finite.inv.of_sameCurve isLift_stretch same]
  have lift := isLift_stretch.pow n
  obtain ⟨g, returns⟩ := piece.exists_isReturnMap lift keeps
  obtain ⟨m, pos', ε, hε, identity⟩ := (piece.isPeriodic_iff lift returns).1
    (isPeriodic_of_forall_hasFiniteOrbit (piece.isLift_of_isReturnMap lift returns) fun β hβ => (pants β hβ).elim)
  have fixed {x y} (fibre : C.collapse (i k) ⁻¹' {y} = {x}) : (ε * stretch ^ (n * m)) x = x :=
    fibre.subset (pow_mul stretch n m ▸ (identity x).trans (fibre.superset rfl))
  exact distinct <| puncture_eq_iff_endOf.2 <| by
    simp only [endOf, position_eq_of_fixes (Nat.mul_pos pos pos') hε (fixed first) (fixed second)]

/-! ## Its symmetries -/

private theorem parity_of_det {b d : ℤ} (det : (d + 2 * b) * d - b * b = 1) : b % 2 = 0 ∧ d % 2 = 1 := by
  obtain ⟨b, rfl | rfl⟩ := b.even_or_odd' <;> obtain ⟨d, rfl | rfl⟩ := d.even_or_odd'
  all_goals
    ring_nf at det
    omega

/-- A matrix of determinant `1` that commutes with ours up to sign is the identity modulo `2`. -/
private theorem exists_affine_of_conjugates (h : Conjugates sphere sphere ψ stretch stretch) : ∃ b d s t : ℤ,
    (b % 2 = 0 ∧ d % 2 = 1) ∧ Covers ψ fun (x, y) => ((d + 2 * b) * x + b * y + s, b * x + d * y + t) := by
  obtain ⟨a, b, c, d, s, t, det, affine⟩ := exists_affine h.isLift
  suffices eq : c = b ∧ a = d + 2 * b by
    rw [eq.1, eq.2] at det affine
    exact ⟨b, d, s, t, parity_of_det det, affine⟩
  have matrix := covers_stretch
  generalize stretch = g at h matrix
  have commute (p : Cusp) := position_sub_of_mem h.mem (g (ψ p)) (g (ψ p₁))
  simp only [show ∀ p, (ψ * g * ψ⁻¹ * g⁻¹) (g (ψ p)) = ψ (g p) by simp] at commute
  have corners := And.intro (commute p₂) (And.intro (commute p₃) (commute p₄))
  simp only [affine _, matrix _, isPosition.corners, Prod.mk_sub_mk, Prod.mk.injEq, Int.reduceMul, Int.reduceAdd]
    at corners
  clear * - corners
  obtain ⟨_ | _, _ | _, _ | _⟩ := corners <;> omega

/-- So a symmetry translates the ends. -/
theorem exists_translation (h : Conjugates sphere sphere ψ stretch stretch) : ∃ s t : ℤ, ∀ p,
    (position (ψ p)).1 % 2 = ((position p).1 + s) % 2 ∧ (position (ψ p)).2 % 2 = ((position p).2 + t) % 2 := by
  obtain ⟨b, d, s, t, ⟨even, odd⟩, affine⟩ := exists_affine_of_conjugates h
  have vanishes (x : ℤ) : b * x % 2 = 0 := by rw [Int.mul_emod, even]; simp
  have stays (x : ℤ) : d * x % 2 = x % 2 := by rw [Int.mul_emod, odd]; simp
  refine ⟨s, t, fun p => ?_⟩
  simp only [affine p, add_mul, mul_assoc]
  have := And.intro (vanishes (position p).1) (vanishes (position p).2)
  have := And.intro (stays (position p).1) (stays (position p).2)
  omega

/-- A symmetry is a class that commutes with `h`. Every symmetry permutes the ends by an even permutation. -/
theorem symmetry_is_even (h : Conjugates sphere sphere ψ stretch stretch) :
    ∃ σ : Perm (Fin 4), σ.sign = 1 ∧ ∀ p, endOf (ψ p) = σ (endOf p) := by
  obtain ⟨s, t, moves⟩ := exists_translation h
  obtain ⟨σ, even, eq⟩ : ∃ σ : Perm (Fin 4), σ.sign = 1 ∧
      ∀ k, ((σ k).val : ℤ) = 2 * ((k.val / 2 + s % 2) % 2) + (k.val + t % 2) % 2 := by
    obtain hs | hs := Int.emod_two_eq s <;> obtain ht | ht := Int.emod_two_eq t <;> rw [hs, ht]
    exacts [⟨1, by simp, by decide⟩, ⟨swap 0 1 * swap 2 3, by simp, by decide⟩,
      ⟨swap 0 2 * swap 1 3, by simp, by decide⟩, ⟨swap 0 3 * swap 1 2, by simp, by decide⟩]
  refine ⟨σ, even, fun p => Fin.ext (Int.ofNat_inj.1 ?_)⟩
  simp only [eq, endOf, moves p]
  omega

/-! ## The angles at the ends -/

/-- The curve around `p₂` and `p₄` is also the curve around `p₃` and `p₁`. So a quarter turn exchanges the horizontal
and the vertical twist. -/
private theorem conjugates_quarter : Conjugates sphere sphere quarter linear linear⁻¹ := by
  have hq := quarter_spec.1
  have mem := mul_mem (sphere.loop_mem p₃) (sphere.loop_mem p₁)
  have around (p : Cusp) : sphere.loop p₃ (sphere.loop p₁ (sphere.loop p₂ (sphere.loop p₄ p))) = p :=
    congrArg (· p) isSquare_base.rotate.rotate
  have image {φ} (h : IsLift sphere sphere φ) (p q : Cusp) : φ (sphere.loop p q) = sphere.loop (φ p) (φ q) := by
    simp [h.loop_apply]
  have second : shear p₂ = sphere.loop p₂ (sphere.loop p₄ p₂) := by
    rw [shear_spec.2.1, image (.of_mem (sphere.loop_mem p₂)) p₄, loop_apply_self]
  have same : quarter * quarter * shear = sphere.loop p₃ * sphere.loop p₁ * shear * (quarter * quarter) :=
    lift_ext ((hq.mul hq).mul shear_spec.1) ((shear_spec.1.deck_mul mem).mul (hq.mul hq)) <| by
      have fourth := around p₄
      rw [loop_apply_self] at fourth
      simp only [Perm.mul_apply, quarter_spec, shear_spec.2.2, second, image hq, around, fourth, loop_apply_self,
        and_self]
  refine ⟨hq, ?_⟩
  have := (hq.conj shear_spec.1).inv_conj_mem mem
  rw [eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq same.symm)] at this
  simpa [linear, mul_assoc] using this

/-- Seen from `p₁`, the linear part moves one cusp to the left and another to the right. So it does not turn. -/
private theorem turns_linear : sphere.Turns linear p₁ 0 := by
  obtain ⟨hq, q₂, q₄, q₃, q₁⟩ := quarter_spec
  obtain ⟨hs, s₂, s₄, s₃, s₁⟩ := shear_spec
  have apply (p : Cusp) : shear (linear (quarter p)) = quarter (shear p) := by simp [linear]
  have fixed : linear p₁ = p₁ := shear.injective (by simpa only [q₃, s₃, s₁] using apply p₃)
  have half := isSquare_base.halfTwist.ccw
  have left : Ccw p₁ p₂ (linear p₂) := by
    rw [← hs.ccw_iff, s₁, s₂, show shear (linear p₂) = p₂ by simpa only [q₁, s₁] using apply p₁]
    exact isSquare_base.halfTwist.halfTwist.ccw.trans half
  obtain ⟨x, eq⟩ := shear.surjective p₄
  have right : Ccw p₁ (linear (quarter x)) (quarter x) := by
    rw [show linear (quarter x) = quarter p₄ from shear.injective (by rw [apply, eq, q₄, s₃]), ← q₃, hq.ccw_iff,
      ← hs.ccw_iff, s₃, s₄, eq]
    by_picture [half, isSquare_base.ccw, isSquare_base.rotate.rotate.ccw]
  obtain ⟨θ, turns⟩ : ∃ θ, sphere.Turns linear p₁ θ :=
    ⟨_, canFind_turning.spec (sphere, ⟨_, isLift_linear.mem_lifts⟩, p₁) ⟨isLift_linear, fixed⟩⟩
  obtain neg | rfl | pos := lt_trichotomy θ 0
  · exact (left.asymm ((turns.translates _ left.ne₁₂.symm 1 0).2 (by simpa))).elim
  · exact turns
  · exact (right.asymm ((turns.translates _ right.ne₁₃.symm 1 0).1 (by simpa))).elim

/-- Every end returns after two steps, and has then made a whole number of turns. That is, some lift of `h²` fixes a
cusp over the end and does not turn about it. -/
theorem exists_turns_zero (k : Fin 4) : ∃ g, g * (stretch * stretch)⁻¹ ∈ sphere.deck ∧ sphere.Turns g (corner k) 0 := by
  have hq := quarter_spec.1
  have back : Conjugates sphere sphere quarter linear⁻¹ linear :=
    by simpa using conjugates_quarter.zpow isLift_linear (-1)
  let Steady (p : Cusp) := ∃ g, Conjugates sphere sphere 1 linear g ∧ sphere.Turns g p 0
  have next {p q} (eq : quarter p = q) : Steady p → Steady q := fun ⟨g, same, turns⟩ => by
    have inverse := same.zpow isLift_linear (-1)
    have still := turns.zpow (same.isLift_right isLift_linear) (-1)
    simp only [zpow_neg, zpow_one, mul_zero] at inverse still
    exact ⟨_, by simpa only [one_mul, mul_inv_cancel] using (back.symm.trans inverse).trans (.of_isLift hq _),
      eq ▸ still.conj hq⟩
  obtain ⟨-, q₂, q₄, q₃, q₁⟩ := quarter_spec
  have first : Steady p₁ := ⟨_, .refl .., turns_linear⟩
  obtain ⟨g, same, turns⟩ : Steady (corner k) := match k with
    | 0 => first | 1 => next q₁ first | 3 => next q₂ (next q₁ first) | 2 => next q₄ (next q₂ (next q₁ first))
  have order : quarter * quarter * (quarter * quarter) = 1 :=
    lift_ext ((hq.mul hq).mul (hq.mul hq)) (.one _) (by simp [q₁, q₂, q₃, q₄])
  have square : Conjugates sphere sphere 1 (stretch ^ 2) (linear ^ 2) := by
    refine Conjugates.congr (f := (quarter * quarter * linear) ^ 2) (f' := linear ^ 2) ⟨.one _, ?_⟩
      (((hq.mul hq).mul isLift_linear).pow_mul_inv_mem ?_ 2) (by simp)
    · have := (conjugates_quarter.trans back).mem
      rw [inv_eq_of_mul_eq_one_right order] at this
      simpa [pow_two, mul_assoc] using this
    · simpa [stretch, mul_assoc] using (hq.mul hq).conj_mem (sphere.loop_mem p₁)
  exact ⟨g ^ 2, by simpa [pow_two] using (square.trans (same.pow isLift_linear 2)).symm.mem, by simpa using turns.pow 2⟩

end MappingClasses.Examples
