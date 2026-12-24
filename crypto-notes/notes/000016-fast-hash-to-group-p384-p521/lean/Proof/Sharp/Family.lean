import Proof.Stepanov.Cover
import Proof.Sharp.Norm
import Proof.FourthRoot.Inverse
import Proof.Derive.Count

/-! # Families of points over a curve w^2 = f(z), and how often P minus a member has a square abscissa -/
namespace HashToGroup.Proof
open NistP Finset Polynomial Stepanov
open scoped Classical

local notation "PC" => Polynomial.C

/-- A map (z, w) ↦ (A / D, Y w / D^2) from the curve w^2 = f(z) to the elliptic curve, with a pole at 0. -/
structure Family (C : Curve) where
  f : C.F[X]
  A : C.F[X]
  D : C.F[X]
  Y : C.F[X]
  pt : C.F × C.F → C.Point
  odd : Odd f.natDegree
  D_lt : D.natDegree < A.natDegree
  D_ne : D ≠ 0
  f_zero : f.eval 0 = 0
  D_zero : D.eval 0 = 0
  A_zero : A.eval 0 ≠ 0
  eqn : f * Y ^ 2 = D * (A ^ 3 - 3 * A * D ^ 2 + PC (C.b : C.F) * D ^ 3)
  isAff : ∀ z w, w ≠ 0 → w ^ 2 = f.eval z → D.eval z ≠ 0 →
    IsAff (pt (z, w)) (A.eval z / D.eval z) (Y.eval z * w / D.eval z ^ 2)

variable {C : Curve}

/-- R is finite and σ (x(R) - c) is a nonzero square. -/
def Hit (σ c : C.F) (R : C.Point) : Prop := R ≠ 0 ∧ xOf R ≠ c ∧ IsSquare (σ * (xOf R - c))

namespace Family
variable (Φ : Family C)

/-- The points of the curve with w ≠ 0. -/
noncomputable def pts : Finset (C.F × C.F) := {c | c.2 ≠ 0 ∧ c.2 ^ 2 = Φ.f.eval c.1}

theorem mem_pts {c : C.F × C.F} : c ∈ Φ.pts ↔ c.2 ≠ 0 ∧ c.2 ^ 2 = Φ.f.eval c.1 := by simp [pts]

theorem card_root_le {G : C.F[X]} (hG : G ≠ 0) {n : ℕ} (hn : G.natDegree ≤ n) :
    #{c ∈ Φ.pts | G.eval c.1 = 0} ≤ 2 * n := by
  refine (card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := {z | G.eval z = 0})
    (fun c hc => by simpa using (mem_filter.1 hc).2) 2 fun z _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · rcases ({c ∈ {c ∈ Φ.pts | G.eval c.1 = 0} | c.1 = z} : Finset _).eq_empty_or_nonempty with e | ⟨c, hc⟩
    · simp [e]
    refine (card_le_card (t := {c, (c.1, -c.2)}) fun d hd => ?_).trans card_le_two
    simp only [mem_filter, mem_pts] at hc hd
    have e := hd.2.trans hc.2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hd.1.1.2.trans (by rw [e, hc.1.1.2])) with h | h
    · exact mem_insert.2 (.inl (Prod.ext e h))
    · exact mem_insert.2 (.inr (mem_singleton.2 (Prod.ext e h)))
  · exact card_eval_eq_zero_le hn hG

/-- Off the roots of G, the indicator of a nonzero square is (1 + χ) / 2. -/
theorem abs_card_sub_le {G : C.F[X]} (hG : G ≠ 0) {n : ℕ} (hn : G.natDegree ≤ n) (H : C.F × C.F → Prop)
    (v : C.F × C.F → C.F) (h : ∀ c ∈ Φ.pts, G.eval c.1 ≠ 0 → v c ≠ 0 ∧ (H c ↔ IsSquare (v c))) :
    |2 * (#{c ∈ Φ.pts | H c} : ℝ) - #Φ.pts - ((∑ c ∈ Φ.pts, quadraticChar C.F (v c) : ℤ) : ℝ)| ≤ 4 * n := by
  have h1 : |2 * (#{c ∈ Φ.pts | H c} : ℤ) - #Φ.pts - ∑ c ∈ Φ.pts, quadraticChar C.F (v c)|
      ≤ 2 * #{c ∈ Φ.pts | G.eval c.1 = 0} := by
    rw [card_filter, card_filter, card_eq_sum_ones Φ.pts]
    push_cast
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
    by_cases hz : G.eval c.1 = 0
    · rcases quadraticChar_isQuadratic C.F (v c) with e | e | e <;> by_cases hH : H c <;> simp [*]
    · obtain ⟨h0, h1⟩ := h c hc hz
      by_cases hH : H c
      · simp [hz, hH, (quadraticChar_one_iff_isSquare h0).2 (h1.1 hH)]
      · simp [hz, hH, quadraticChar_neg_one_iff_not_isSquare.2 (mt h1.2 hH)]
  have h2 : (#{c ∈ Φ.pts | G.eval c.1 = 0} : ℤ) ≤ 2 * n := by exact_mod_cast Φ.card_root_le hG hn
  have : |2 * (#{c ∈ Φ.pts | H c} : ℤ) - #Φ.pts - ∑ c ∈ Φ.pts, quadraticChar C.F (v c)| ≤ 4 * n := by linarith
  exact_mod_cast this

/-- The function (x(P - pt) - c) (u D - A)^2 for P = (u, y). -/
noncomputable def diff (u y c : C.F) : Fn Φ.f :=
  ⟨(PC u * Φ.D + Φ.A) * (PC u * Φ.A - 3 * Φ.D) + 2 * PC (C.b : C.F) * Φ.D ^ 2 - PC c * (PC u * Φ.D - Φ.A) ^ 2,
    2 * PC y * Φ.Y⟩

theorem norm_diff {u y : C.F} (h : y ^ 2 = g C u) (c : C.F) :
    (Φ.diff u y c).norm = normPoly u c Φ.A Φ.D * (PC u * Φ.D - Φ.A) ^ 2 := by
  have h' := congrArg PC h
  simp only [g, map_add, map_mul, map_pow, map_neg, map_ofNat] at h'
  simp only [norm_eq, diff, normPoly, normTwo, normOne, normZero, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  linear_combination -4 * PC y ^ 2 * Φ.eqn - 4 * Φ.D * (Φ.A ^ 3 - 3 * Φ.A * Φ.D ^ 2 + PC (C.b : C.F) * Φ.D ^ 3) * h'

theorem natDegree_sub (u : C.F) : (PC u * Φ.D - Φ.A).natDegree = Φ.A.natDegree :=
  natDegree_sub_eq_right_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt Φ.D_lt)

theorem sub_ne_zero' (u : C.F) : PC u * Φ.D - Φ.A ≠ 0 :=
  ne_zero_of_natDegree_gt (n := Φ.D.natDegree) (by rw [natDegree_sub]; exact Φ.D_lt)

theorem natDegree_norm_diff {u y : C.F} (h : y ^ 2 = g C u) (c : C.F) :
    (Φ.diff u y c).norm.natDegree ≤ 4 * Φ.A.natDegree := by
  rw [Φ.norm_diff h]
  have := natDegree_normPoly_le u c (le_refl Φ.A.natDegree) Φ.D_lt.le
  exact natDegree_mul_le.trans (by rw [natDegree_pow, natDegree_sub]; omega)

theorem eval_diff {P : C.Point} (hP : P ≠ 0) {z w : C.F} (hw : w ≠ 0) (h : w ^ 2 = Φ.f.eval z)
    (hD : Φ.D.eval z ≠ 0) (hL : (PC (xOf P) * Φ.D - Φ.A).eval z ≠ 0) (c : C.F) :
    P - Φ.pt (z, w) ≠ 0 ∧ evalAt h (Φ.diff (xOf P) (yOf P) c)
      = (xOf (P - Φ.pt (z, w)) - c) * (PC (xOf P) * Φ.D - Φ.A).eval z ^ 2 := by
  have a := isAff_xOf_yOf hP
  have b := Φ.isAff z w hw h hD
  simp only [eval_sub, eval_mul, eval_C] at hL
  have hx : xOf P - Φ.A.eval z / Φ.D.eval z ≠ 0 := fun e => hL (by field_simp at e; linear_combination e)
  have r := a.add b.neg (sub_ne_zero.1 hx) (div_mul_cancel₀ _ hx)
  rw [sub_eq_add_neg P]
  refine ⟨r.ne_zero, ?_⟩
  rw [(IsAff.xOf_eq r).1]
  have q1 := a.eqn
  have q2 := b.eqn
  simp only [evalAt_apply, diff, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_ofNat]
  generalize xOf P = u at *
  generalize yOf P = y at *
  obtain ⟨x, hx'⟩ : ∃ x, Φ.A.eval z = x * Φ.D.eval z := ⟨_, (div_mul_cancel₀ _ hD).symm⟩
  obtain ⟨t, ht⟩ : ∃ t, Φ.Y.eval z * w = t * Φ.D.eval z ^ 2 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 2 hD)).symm⟩
  rw [mul_assoc _ _ w, ht, hx']
  rw [ht, hx', mul_div_cancel_right₀ _ hD] at q2
  rw [hx', mul_div_cancel_right₀ _ hD] at hx
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hD)] at q2
  rw [mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ (pow_ne_zero 2 hD)]
  have k : (((y - -t) / (u - x)) ^ 2 - u - x - c) * (u - x) ^ 2 = (y + t) ^ 2 - (u + x + c) * (u - x) ^ 2 := by
    field_simp; ring
  linear_combination -Φ.D.eval z ^ 2 * (k + q1 + q2)

/-- For a finite point P, about half of the members are hits. -/
theorem count_of_ne_zero {P : C.Point} (hP : P ≠ 0) {σ c : C.F} (hσ : σ ≠ 0)
    (hN : ¬IsConstSq (normPoly (xOf P) c Φ.A Φ.D)) :
    |2 * (#{t ∈ Φ.pts | Hit σ c (P - Φ.pt t)} : ℝ) - #Φ.pts|
      ≤ 8 * (4 * Φ.A.natDegree + 3 * Φ.f.natDegree + 2) * √C.p + 20 * Φ.A.natDegree := by
  have hy := (yOf_sq hP).symm
  set h := Φ.diff (xOf P) (yOf P) c with hh
  have e : (PC σ * h.re) ^ 2 - Φ.f * (PC σ * h.im) ^ 2 = h.norm * PC σ ^ 2 := by rw [norm_eq]; ring
  have hN' : ¬IsConstSq ((PC σ * h.re) ^ 2 - Φ.f * (PC σ * h.im) ^ 2) := fun s => by
    rw [e, Φ.norm_diff hy] at s
    exact hN ((s.of_mul_sq (C_ne_zero.2 hσ)).of_mul_sq (Φ.sub_ne_zero' _))
  have h1 := abs_sum_chi_cover_le p_ne_two Φ.odd hN'
  have d1 : h.norm.natDegree ≤ _ := Φ.natDegree_norm_diff hy c
  have d2 : (((PC σ * h.re) ^ 2 - Φ.f * (PC σ * h.im) ^ 2).natDegree : ℝ) ≤ 4 * Φ.A.natDegree := by
    rw [e, ← C_pow, natDegree_mul_C (pow_ne_zero _ hσ)]; exact_mod_cast d1
  have h0 : h.norm ≠ 0 := fun z => ne_zero_of_not_isConstSq hN' (by rw [e, z, zero_mul])
  have h2 := Φ.abs_card_sub_le (G := Φ.D * h.norm) (mul_ne_zero Φ.D_ne h0) (n := 5 * Φ.A.natDegree)
    (natDegree_mul_le.trans (by have := Φ.D_lt; omega)) (fun t => Hit σ c (P - Φ.pt t))
    (fun t => (PC σ * h.re).eval t.1 + (PC σ * h.im).eval t.1 * t.2) fun t ht hG => by
      obtain ⟨hw, ht⟩ := Φ.mem_pts.1 ht
      rw [eval_mul, mul_ne_zero_iff] at hG
      have hL : (PC (xOf P) * Φ.D - Φ.A).eval t.1 ≠ 0 := fun z => hG.2 (by
        rw [Φ.norm_diff hy, eval_mul, eval_pow, z]; simp)
      obtain ⟨r0, r1⟩ := Φ.eval_diff hP hw ht hG.1 hL c
      have v0 := left_ne_zero_of_mul (eval_norm ht h ▸ hG.2)
      have ev : (PC σ * h.re).eval t.1 + (PC σ * h.im).eval t.1 * t.2
          = σ * (xOf (P - Φ.pt t) - c) * (PC (xOf P) * Φ.D - Φ.A).eval t.1 ^ 2 := by
        rw [mul_assoc, ← r1, evalAt_apply, eval_mul, eval_mul, eval_C]; ring
      rw [r1] at v0
      rw [ev, isSquare_mul_sq_iff hL]
      exact ⟨by rw [mul_assoc]; exact mul_ne_zero hσ v0,
        fun h => h.2.2, fun h => ⟨r0, sub_ne_zero.1 (left_ne_zero_of_mul v0), h⟩⟩
  have s0 := Real.sqrt_nonneg (C.p : ℝ)
  have h3 := mul_le_mul_of_nonneg_right d2 s0
  push_cast at h2
  simp only [pts] at h2 ⊢
  push_cast at h1
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sum_pts (a : C.F[X]) : |((∑ t ∈ Φ.pts, quadraticChar C.F (a.eval t.1) : ℤ) : ℝ)
    - (∑ z, quadraticChar C.F (a.eval z) : ℤ) - (∑ z, quadraticChar C.F ((Φ.f * a).eval z) : ℤ)|
      ≤ Φ.f.natDegree := by
  have hF : ringChar C.F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact p_ne_two
  have hf0 : Φ.f ≠ 0 := fun e => by have := Φ.odd; simp [e] at this
  have e : ∑ t ∈ Φ.pts, quadraticChar C.F (a.eval t.1)
      = ∑ z, quadraticChar C.F (a.eval z) + ∑ z, quadraticChar C.F ((Φ.f * a).eval z)
        - ∑ z with Φ.f.eval z = 0, quadraticChar C.F (a.eval z) := by
    rw [pts, sum_filter, sum_filter, Fintype.sum_prod_type, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    dsimp only
    rw [← sum_filter, sum_const, nsmul_eq_mul, eval_mul, map_mul]
    split_ifs with h
    · simp [h]
    · have : ({w | w ≠ 0 ∧ w ^ 2 = Φ.f.eval z} : Finset C.F) = {w | w ^ 2 = Φ.f.eval z}.toFinset := by
        ext w
        simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨And.right, fun hw => ⟨fun e => h (by rw [← hw, e]; simp), hw⟩⟩
      rw [this, quadraticChar_card_sqrts hF]; ring
  have h2 : #{z | Φ.f.eval z = 0} ≤ Φ.f.natDegree := card_eval_eq_zero_le le_rfl hf0
  have h3 := abs_sum_le_card ({z | Φ.f.eval z = 0} : Finset C.F) fun z => a.eval z
  rw [e, Int.cast_sub, Int.cast_add, sub_sub, sub_sub_cancel_left, abs_neg]
  exact h3.trans (by exact_mod_cast h2)

/-- The same for the point at infinity. -/
theorem count_zero {σ c : C.F} (hσ : σ ≠ 0) (h1 : ¬IsConstSq ((Φ.A - PC c * Φ.D) * Φ.D))
    (h2 : ¬IsConstSq (Φ.f * ((Φ.A - PC c * Φ.D) * Φ.D))) :
    |2 * (#{t ∈ Φ.pts | Hit σ c (0 - Φ.pt t)} : ℝ) - #Φ.pts|
      ≤ 8 * (4 * Φ.A.natDegree + 3 * Φ.f.natDegree + 2) * √C.p + 20 * Φ.A.natDegree := by
  set a := PC σ * ((Φ.A - PC c * Φ.D) * Φ.D) with ha
  have n1 : ¬IsConstSq a := not_isConstSq_C_mul hσ h1
  have n2 : ¬IsConstSq (Φ.f * a) := by rw [ha, mul_left_comm]; exact not_isConstSq_C_mul hσ h2
  have d1 : a.natDegree ≤ 2 * Φ.A.natDegree := by
    have := Φ.natDegree_sub c
    rw [← natDegree_neg, neg_sub] at this
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by have := Φ.D_lt; omega))
  have d2 : (Φ.f * a).natDegree ≤ Φ.f.natDegree + 2 * Φ.A.natDegree := natDegree_mul_le.trans (by omega)
  have b1 := abs_sum_chi_le p_ne_two n1
  have b2 := abs_sum_chi_le p_ne_two n2
  have b3 := Φ.sum_pts a
  have b4 := Φ.abs_card_sub_le (ne_zero_of_not_isConstSq n1) d1 (fun t => Hit σ c (0 - Φ.pt t))
    (fun t => a.eval t.1) fun t ht hG => ⟨hG, by
      obtain ⟨hw, ht⟩ := Φ.mem_pts.1 ht
      simp only [ha, eval_mul, eval_sub, eval_C, mul_ne_zero_iff] at hG ⊢
      have r := (Φ.isAff _ _ hw ht hG.2.2).neg
      have e : σ * ((Φ.A.eval t.1 - c * Φ.D.eval t.1) * Φ.D.eval t.1)
          = σ * (Φ.A.eval t.1 / Φ.D.eval t.1 - c) * Φ.D.eval t.1 ^ 2 := by have := hG.2.2; field_simp
      rw [zero_sub, Hit, (IsAff.xOf_eq r).1, e, isSquare_mul_sq_iff hG.2.2]
      exact ⟨fun h => h.2.2, fun h => ⟨r.ne_zero,
        fun z => hG.2.1 (by rw [← z, div_mul_cancel₀ _ hG.2.2, sub_self]), h⟩⟩⟩
  have s1 : 1 ≤ √(C.p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast C.p_prime.one_le)
  have s0 := Real.sqrt_nonneg (C.p : ℝ)
  have d1' := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 d1) s0
  have d2' := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 d2) s0
  have d3 := mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg (α := ℝ) Φ.f.natDegree)
  have d4 : 0 ≤ (Φ.A.natDegree : ℝ) * √C.p := by positivity
  have d5 : 0 ≤ (Φ.A.natDegree : ℝ) := by positivity
  have d6 : 0 ≤ (Φ.f.natDegree : ℝ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at d1' d2' b4
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- Few members make R = P - pt satisfy an equation κ g(x(R)) = z^2 (μ + ν x(R))^3. -/
theorem card_eqn_le (P : C.Point) {κ : C.F} (hκ : κ ≠ 0) (μ ν : C.F) :
    #{t ∈ Φ.pts | P - Φ.pt t ≠ 0 ∧
        κ * g C (xOf (P - Φ.pt t)) = t.1 ^ 2 * (μ + ν * xOf (P - Φ.pt t)) ^ 3}
      ≤ 28 * Φ.A.natDegree + 8 := by
  have := Φ.D_lt
  by_cases hP : P = 0
  · subst hP
    set G := PC κ * (Φ.A ^ 3 - 3 * Φ.A * Φ.D ^ 2 + PC (C.b : C.F) * Φ.D ^ 3) - X ^ 2 * (PC μ * Φ.D + PC ν * Φ.A) ^ 3
      with hG
    have G0 : G ≠ 0 := fun e => by
      have := congrArg (eval 0) e
      simp [hG, Φ.D_zero, Φ.A_zero, hκ] at this
    have dG : G.natDegree ≤ 3 * Φ.A.natDegree + 2 := by
      rw [hG]; compute_degree; omega
    refine (card_le_card fun t ht => ?_).trans ((Φ.card_root_le (mul_ne_zero Φ.D_ne G0)
      (natDegree_mul_le.trans (add_le_add Φ.D_lt.le dG))).trans (by omega))
    obtain ⟨ht, -, e⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨ht, ?_⟩
    obtain ⟨hw, ht⟩ := Φ.mem_pts.1 ht
    rw [eval_mul, mul_eq_zero, or_iff_not_imp_left]
    intro hD
    rw [zero_sub, (IsAff.xOf_eq (Φ.isAff _ _ hw ht hD).neg).1, g] at e
    simp only [hG, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    field_simp at e
    linear_combination e
  haveI := isDomain Φ.odd
  have hy := (yOf_sq hP).symm
  set h := Φ.diff (xOf P) (yOf P) 0 with hh
  set L := PC (xOf P) * Φ.D - Φ.A with hL
  let ι := algebraMap C.F[X] (Fn Φ.f)
  set G := κ • (h ^ 3 + (-3 : C.F) • (h * ι L ^ 4) + (C.b : C.F) • ι L ^ 6)
    + (-1 : C.F) • (ι X ^ 2 * (μ • ι L ^ 2 + ν • h) ^ 3) with hG
  have ev {z w : C.F} (e : w ^ 2 = Φ.f.eval z) (n : C.F[X]) : evalAt e (ι n) = n.eval z := by
    simp [ι, evalAt_apply, QuadraticAlgebra.algebraMap_eq]
  have G0 : G ≠ 0 := fun e => by
    have z0 : (0 : C.F) ^ 2 = Φ.f.eval 0 := by simp [Φ.f_zero]
    have h1 := congrArg (evalAt z0) e
    have h2 : evalAt z0 h = xOf P * Φ.A.eval 0 ^ 2 := by simp [hh, evalAt_apply, diff, Φ.D_zero]; ring
    have h3 : L.eval 0 = -Φ.A.eval 0 := by simp [hL, Φ.D_zero]
    simp only [hG, map_add, map_smul, map_mul, map_pow, ev, h2, h3, smul_eq_mul, eval_X, map_zero] at h1
    exact mul_ne_zero (mul_ne_zero hκ (g_ne_zero (xOf P))) (pow_ne_zero 6 Φ.A_zero)
      (by rw [g]; linear_combination h1)
  have dG : G.norm.natDegree ≤ 12 * Φ.A.natDegree + 4 := by
    let F := coverFrame Φ.odd
    have pw (x : Fn Φ.f) (n) : F.ν (x ^ n) ≤ n * F.ν x := by
      change (x ^ n).norm.natDegree ≤ _
      rw [map_pow]; exact natDegree_pow_le
    have i1 (n : C.F[X]) : F.ν (ι n) = 2 * n.natDegree := by
      change (ι n).norm.natDegree = _
      rw [QuadraticAlgebra.norm_algebraMap, natDegree_pow]
    have n1 : F.ν h ≤ 4 * Φ.A.natDegree := Φ.natDegree_norm_diff hy 0
    have n2 : F.ν (ι L) = 2 * Φ.A.natDegree := by rw [i1, Φ.natDegree_sub]
    have n3 : F.ν (ι X) = 2 := by rw [i1, natDegree_X]
    have n4 : F.ν (μ • ι L ^ 2 + ν • h) ≤ 4 * Φ.A.natDegree :=
      F.ν_add_le ((F.ν_smul _ _).trans ((pw _ _).trans (by omega))) ((F.ν_smul _ _).trans n1)
    refine F.ν_add_le ((F.ν_smul _ _).trans (F.ν_add_le (F.ν_add_le ((pw _ _).trans (by omega))
      ((F.ν_smul _ _).trans ((F.ν_mul_le _ _).trans ?_))) ((F.ν_smul _ _).trans ((pw _ _).trans (by omega)))))
      ((F.ν_smul _ _).trans ((F.ν_mul_le _ _).trans ?_))
    · have := pw (ι L) 4; omega
    · have := pw (ι X) 2
      have := pw (μ • ι L ^ 2 + ν • h) 3
      omega
  refine (card_le_card fun t ht => ?_).trans ((Φ.card_root_le
    (mul_ne_zero (mul_ne_zero Φ.D_ne (Φ.sub_ne_zero' (xOf P))) (norm_ne_zero Φ.odd G0))
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add Φ.D_lt.le (Φ.natDegree_sub _).le)) dG))).trans (by omega))
  obtain ⟨ht, -, e⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨ht, ?_⟩
  obtain ⟨hw, ht⟩ := Φ.mem_pts.1 ht
  rw [eval_mul, eval_mul, mul_eq_zero, or_iff_not_imp_left]
  intro hD
  obtain ⟨hD, hL'⟩ := mul_ne_zero_iff.1 hD
  have r := (Φ.eval_diff hP hw ht hD hL' 0).2
  rw [eval_norm ht, mul_eq_zero]
  left
  rw [← hh, ← hL] at r
  simp only [hG, map_add, map_smul, map_mul, map_pow, ev, r, smul_eq_mul, eval_X]
  rw [g] at e
  linear_combination L.eval t.1 ^ 6 * e

end Family
end HashToGroup.Proof
