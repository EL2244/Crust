import Shared.Algebra.MvPolynomial.Multilinear
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Functions of low degree on the cube

The products of at most `d` different variables are a basis of the functions of degree at most `d`, and a nonzero function
of degree at most `d` is nonzero on a fraction `2 ^ -d` of the points. The cube appears both as `σ → Bool`, with values in
any ring, and as `σ → ZMod 2`, with values in `ZMod 2`. The proofs treat both at once.
-/

noncomputable section

open Finset MvPolynomial

variable {σ Ω R : Type*} {d : ℕ}

section Ring
variable [CommRing R] {v : Ω → σ → R} {f : Ω → R}

/-- If each coordinate satisfies a quadratic equation, as bits and signs do, no variable needs to be repeated. -/
theorem lowDegreeIn_eq_span_prod (hv : ∀ i, ∃ a b, ∀ x, v x i * v x i = a * v x i + b) :
    lowDegreeIn v d = Submodule.span R ((fun (S : Finset σ) x => ∏ i ∈ S, v x i) '' {S | #S ≤ d}) := by
  classical
  refine le_antisymm (fun f (hf : HasDegreeLEIn v f d) => ?_) (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨S, hS, rfl⟩; exact (HasDegreeLEIn.prod_coord S).mono hS
  have base {d} (S : Finset σ) (h : #S ≤ d) := Submodule.subset_span (R := R)
    (Set.mem_image_of_mem (fun (S : Finset σ) x => ∏ i ∈ S, v x i) (show S ∈ {S : Finset σ | #S ≤ d} from h))
  induction hf using HasDegreeLEIn.induction with
  | const a d => convert Submodule.smul_mem _ a (base ∅ d.zero_le) using 1; ext; simp
  | add f g d _ _ hf hg => exact Submodule.add_mem _ hf hg
  | mul_coord f d i hf ih =>
    clear hf
    induction ih using Submodule.span_induction with
    | zero => convert Submodule.zero_mem _ using 1; ext; simp
    | add f g _ _ hf hg => convert Submodule.add_mem _ hf hg using 1; ext; simp [add_mul]
    | smul a f _ hf => convert Submodule.smul_mem _ a hf using 1; ext; simp [mul_assoc]
    | mem f hf =>
      obtain ⟨S, hS : #S ≤ d, rfl⟩ := hf
      by_cases hi : i ∈ S
      · obtain ⟨a, b, h⟩ := hv i
        convert Submodule.add_mem _ (Submodule.smul_mem _ a (base S (hS.trans d.le_succ)))
          (Submodule.smul_mem _ b (base (S.erase i) (card_erase_le.trans (hS.trans d.le_succ)))) using 1
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_prod_erase S _ hi]
        linear_combination (∏ j ∈ S.erase i, v x j) * h x
      · convert SetLike.mem_coe.1 (base (d := d + 1) (insert i S) ((card_insert_le ..).trans (by omega))) using 1
        ext x; simp [prod_insert hi, mul_comm]

theorem hasDegreeLEIn_iff_exists_sum [Fintype σ] (hv : ∀ i, ∃ a b, ∀ x, v x i * v x i = a * v x i + b) :
    HasDegreeLEIn v f d ↔ ∃ c : Finset σ → R, ∀ x, f x = ∑ S : Finset σ with #S ≤ d, c S * ∏ i ∈ S, v x i := by
  have : {S : Finset σ | #S ≤ d} = ↑({S | #S ≤ d} : Finset (Finset σ)) := by ext; simp
  rw [← mem_lowDegreeIn, lowDegreeIn_eq_span_prod hv, this, Submodule.mem_span_image_finset_iff_exists_fun']
  simp [_root_.funext_iff, eq_comm]

/-- The points `v x` are exactly the points with coordinates `0` and `1`. -/
structure RangesOverCube (v : Ω → σ → R) : Prop where
  mul_self : ∀ x i, v x i * v x i = v x i
  surjective : ∀ b, ∃ x, v x = cubePoint b

theorem rangesOverCube_cubePoint : RangesOverCube (cubePoint : (σ → Bool) → σ → R) :=
  ⟨cubePoint_mul_self, fun b => ⟨b, rfl⟩⟩

theorem rangesOverCube_zmod_two : RangesOverCube fun x : σ → ZMod 2 => x :=
  ⟨fun x i => by generalize x i = a; revert a; decide, fun _ => ⟨_, rfl⟩⟩

theorem RangesOverCube.quadratic (hv : RangesOverCube v) (i : σ) : ∃ a b, ∀ x, v x i * v x i = a * v x i + b :=
  ⟨1, 0, by simp [hv.mul_self]⟩

theorem RangesOverCube.exists_isMultilinear (hv : RangesOverCube v) : HasDegreeLEIn v f d →
    ∃ p : MvPolynomial σ R, p.IsMultilinear ∧ p.totalDegree ≤ d ∧ ∀ x, f x = eval (v x) p
  | ⟨p, hp, ep⟩ => ⟨_, isMultilinear_multilinearize p, (totalDegree_multilinearize_le p).trans hp,
      fun x => (ep x).trans (eval_multilinearize (hv.mul_self x) p).symm⟩

theorem RangesOverCube.linearIndependent (hv : RangesOverCube v) :
    LinearIndependent R fun (S : Finset σ) x => ∏ i ∈ S, v x i := by
  classical
  refine linearIndependent_iff'.2 fun I c h S hS => ?_
  have : ∑ S ∈ I, C (c S) * ∏ i ∈ S, X i = 0 :=
    (IsMultilinear.sum fun S _ => (isMultilinear_prod_X S).C_mul (c S)).eq_zero fun b => by
      obtain ⟨x, hx⟩ := hv.surjective b
      simpa [hx] using congrFun h x
  simpa [this, hS] using (coeff_sum_C_mul_prod_X I c S).symm

theorem RangesOverCube.two_pow_le_card [Fintype σ] [Fintype Ω] [IsDomain R] [DecidableEq R] (hv : RangesOverCube v)
    (hf : HasDegreeLEIn v f d) (h0 : f ≠ 0) : 2 ^ (Fintype.card σ - d) ≤ #{x | f x ≠ 0} := by
  classical
  obtain ⟨p, hm, hp, ep⟩ := hv.exists_isMultilinear hf
  obtain ⟨s, hs, h⟩ := footprint_bound (p := p) (fun h => h0 (funext fun x => by simp [ep, h])) fun _ => {0, 1}
  refine le_trans ?_ (h.trans (card_le_card_of_surjOn v fun y hy => ?_))
  · rw [card_pair zero_ne_one, ← setExponents_support (isMultilinear_iff.1 hm s hs), ← prod_mul_prod_compl s.support,
      prod_eq_one fun i hi => by simp only [setExponents_apply, ite_eq_left hi]; rfl, one_mul,
      prod_congr rfl (g := fun _ => 2) fun i hi => by rw [setExponents_apply, ite_eq_right (mem_compl.1 hi)],
      prod_const, card_compl]
    exact Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left ((card_support_le_totalDegree hs).trans hp) _)
  · simp only [mem_coe, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton] at hy
    obtain ⟨x, hx⟩ := hv.surjective (y · = 1)
    have : v x = y := hx.trans (funext fun i => by rcases hy.1 i with h | h <;> simp [cubePoint, h])
    exact ⟨x, by simpa [ep, this] using hy.2, this⟩

end Ring

theorem RangesOverCube.finrank [Field R] [Fintype σ] {v : Ω → σ → R} (hv : RangesOverCube v) :
    Module.finrank R (lowDegreeIn v d) = ∑ k ∈ range (d + 1), (Fintype.card σ).choose k := by
  classical
  rw [lowDegreeIn_eq_span_prod hv.quadratic, Set.image_eq_range]
  refine (finrank_span_eq_card (hv.linearIndependent.comp Subtype.val Subtype.val_injective)).trans ?_
  rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := card) (t := range (d + 1))
    fun S hS => by simpa [Nat.lt_succ_iff] using hS]
  refine sum_congr rfl fun k hk => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1; ext S; have := mem_range.1 hk; simp; omega

variable [Fintype σ]

/-! ### Strings of bits -/

theorem hasCubeDegreeLE_iff_exists_sum [CommRing R] {f : (σ → Bool) → R} : HasCubeDegreeLE f d ↔
    ∃ c : Finset σ → R, ∀ x, f x = ∑ S : Finset σ with #S ≤ d, c S * ∏ i ∈ S, cubePoint x i :=
  hasDegreeLEIn_iff_exists_sum rangesOverCube_cubePoint.quadratic

/-- Unless `2 = 0`, the degree is the same when bits are written as signs, as in the Fourier expansion. -/
theorem hasCubeDegreeLE_iff_exists_sum_sign [Field R] (h2 : (2 : R) ≠ 0) {f : (σ → Bool) → R} : HasCubeDegreeLE f d ↔
    ∃ c : Finset σ → R, ∀ x, f x = ∑ S : Finset σ with #S ≤ d, c S * ∏ i ∈ S, if x i then -1 else 1 := by
  refine Iff.trans ⟨fun h => h.comp_affine (g := id) fun i => ?_, fun h => h.comp_affine (g := id) fun i => ?_⟩
    (hasDegreeLEIn_iff_exists_sum (v := fun (x : σ → Bool) i => if x i then (-1 : R) else 1)
      fun i => ⟨0, 1, fun x => by cases x i <;> simp⟩)
  · refine (((HasDegreeLEIn.const 1).sub (.coord i)).mul_const 2⁻¹).congr fun x => ?_
    cases h : x i <;> simp [cubePoint, h, one_add_one_eq_two, h2]
  · exact hasCubeDegreeLE_comp_apply (fun b => if b then -1 else 1) i

theorem finrank_lowDegreeIn_cubePoint [Field R] :
    Module.finrank R (lowDegreeIn (cubePoint : (σ → Bool) → σ → R) d) =
      ∑ k ∈ range (d + 1), (Fintype.card σ).choose k := rangesOverCube_cubePoint.finrank

theorem HasCubeDegreeLE.two_pow_le_card [CommRing R] [IsDomain R] [DecidableEq R] [DecidableEq σ]
    {f : (σ → Bool) → R} (hf : HasCubeDegreeLE f d) (h0 : f ≠ 0) : 2 ^ (Fintype.card σ - d) ≤ #{x | f x ≠ 0} :=
  rangesOverCube_cubePoint.two_pow_le_card hf h0

/-! ### The field with two elements -/

/-- The algebraic normal form. -/
theorem hasDegreeLE_zmod_two_iff {f : (σ → ZMod 2) → ZMod 2} : HasDegreeLE f d ↔
    ∃ c : Finset σ → ZMod 2, ∀ x, f x = ∑ S : Finset σ with #S ≤ d, c S * ∏ i ∈ S, x i :=
  hasDegreeLEIn_iff_exists_sum rangesOverCube_zmod_two.quadratic

theorem finrank_lowDegree_zmod_two :
    Module.finrank (ZMod 2) (lowDegree σ (ZMod 2) d) = ∑ k ∈ range (d + 1), (Fintype.card σ).choose k :=
  rangesOverCube_zmod_two.finrank

theorem HasDegreeLE.two_pow_le_card [DecidableEq σ] {f : (σ → ZMod 2) → ZMod 2} (hf : HasDegreeLE f d) (h0 : f ≠ 0) :
    2 ^ (Fintype.card σ - d) ≤ #{x | f x ≠ 0} := rangesOverCube_zmod_two.two_pow_le_card hf h0
