import FourSphere.Homotopy.Holonomy

/-!
# Gluing holonomies

Holonomies on the sets of an open cover that agree on the overlaps come from one holonomy on the whole space. This is
the content of van Kampen's theorem.

A path is read by halving it until each piece lies in one of the sets. That the result depends neither on the number of
halvings nor on a homotopy follows from one fact, proved by cutting a triangle into four: the three sides of a triangle
multiply to 1.
-/
noncomputable section

namespace FourSphere.Holonomy

open Set Filter

variable {ι E V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- The image under `φ` of the segment from `a` to `b`, as a curve on the unit interval. -/
private def line (φ : V → E) (a b : V) (t : ℝ) : E := φ (a + t • (b - a))

/-- The product of the values of `v` on the `2 ^ n` equal pieces of a curve. -/
private def bisect (v : (ℝ → E) → G) : ℕ → (ℝ → E) → G
  | 0, γ => v γ
  | n + 1, γ => bisect v n (line γ 0 (1 / 2)) * bisect v n (line γ (1 / 2) 1)

private theorem bisect_line (v : (ℝ → E) → G) (n : ℕ) (φ : V → E) (a b : V) :
    bisect v (n + 1) (line φ a b) = bisect v n (line φ a (midpoint ℝ a b)) * bisect v n (line φ (midpoint ℝ a b) b) := by
  rw [bisect]
  congr 2 <;> funext t <;> simp only [line, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul] <;> congr 1 <;> module

private theorem bisect_congr {v : (ℝ → E) → G} (hv : ∀ γ γ', EqOn γ γ' (Icc 0 1) → v γ = v γ') (n : ℕ) :
    ∀ {γ γ'}, EqOn γ γ' (Icc 0 1) → bisect v n γ = bisect v n γ' := by
  induction n with
  | zero => exact hv _ _
  | succ n ih =>
    intro γ γ' h
    rw [bisect, bisect]
    congr 1 <;> refine ih fun t ht => h ⟨?_, ?_⟩ <;> simp only [smul_eq_mul] <;> linarith [ht.1, ht.2]

/-- If the sides of all small triangles multiply correctly, then after `n` halvings so do the sides of triangles that
are `2 ^ n` times as large. -/
private theorem bisect_triangle {v : (ℝ → E) → G} {φ : V → E} {K : Set V} (convex : Convex ℝ K) {δ : ℝ}
    (small : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ‖b - a‖ < δ → ‖c - a‖ < δ → v (line φ a b) * v (line φ b c) = v (line φ a c))
    (n : ℕ) : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ‖b - a‖ < 2 ^ n * δ → ‖c - b‖ < 2 ^ n * δ → ‖c - a‖ < 2 ^ n * δ →
      bisect v n (line φ a b) * bisect v n (line φ b c) = bisect v n (line φ a c) := by
  induction n with
  | zero => exact fun a ha b hb c hc ab _ ac => small a ha b hb c hc (by simpa using ab) (by simpa using ac)
  | succ n ih =>
    intro a ha b hb c hc ab bc ac
    have mem {a b} (ha : a ∈ K) (hb : b ∈ K) : midpoint ℝ a b ∈ K := convex.midpoint_mem ha hb
    have half {u w : V} (lt : ‖w‖ < 2 ^ (n + 1) * δ) (eq : u = (1 / 2 : ℝ) • w) : ‖u‖ < 2 ^ n * δ := by
      rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [pow_succ] at lt
      linarith
    rw [bisect_line, bisect_line, bisect_line,
      ← ih a ha _ (mem ha hb) _ (mem ha hc) (half ab ?_) (half bc ?_) (half ac ?_),
      ← ih _ (mem ha hc) _ (mem hb hc) c hc (half ab ?_) (half bc ?_) (half ac ?_),
      eq_mul_inv_of_mul_eq (ih _ (mem ha hb) b hb _ (mem hb hc) (half ab ?_) (half bc ?_) (half ac ?_)),
      ← ih _ (mem ha hb) _ (mem ha hc) _ (mem hb hc) (half bc ?_) (half ab ?_) (half ac ?_)]
    · group
    all_goals simp only [midpoint_eq_smul_add, invOf_eq_inv]; module

variable [TopologicalSpace E] {X : Set E} {U : ι → Set E}

/-- A function of curves that extends given holonomies on the sets `U i`. -/
private structure Extends (v : (ℝ → E) → G) (m : ∀ i, Holonomy (U i) G) : Prop where
  congr : ∀ γ γ', EqOn γ γ' (Icc 0 1) → v γ = v γ'
  eq : ∀ i {x y : U i} (p : Path x y), v p.curve = (m i).hol p

variable {v : (ℝ → E) → G} {m : ∀ i, Holonomy (U i) G}

private theorem exists_extends (m : ∀ i, Holonomy (U i) G)
    (agree : ∀ i j {x y : U i} (p : Path x y) (h : ∀ t, ↑(p t) ∈ U j), (m i).hol p = (m j).hol (p.restrict h)) :
    ∃ v, Extends v m := by
  let Value (γ : unitInterval → E) (g : G) : Prop := ∃ (i : ι) (x y : U i) (p : Path x y), (∀ t, p t = γ t) ∧ (m i).hol p = g
  refine ⟨fun γ => Classical.epsilon (Value fun t => γ t), fun γ γ' h => ?_, fun i x y p => ?_⟩
  · exact congrArg (fun γ => Classical.epsilon (Value γ)) (funext fun t => h t.2)
  · obtain ⟨j, _, _, q, eq, h⟩ := Classical.epsilon_spec (p := Value fun t => p.curve t) ⟨_, i, x, y, p, by simp, rfl⟩
    exact h.symm.trans <| (agree j i q fun t => eq t ▸ p.curve_mem t).trans <|
      (m i).hol_congr fun t => (eq t).trans (p.curve_coe t)

/-- A triangle that lies in one of the sets. -/
private theorem Extends.triangle (h : Extends v m) {φ : V → E} {K : Set V} (convex : Convex ℝ K) {i : ι}
    (hφ : IsMap φ K (U i)) {a b c : V} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    v (line φ a b) * v (line φ b c) = v (line φ a c) := by
  have side (a b : K) : v (line φ a b) = ((m i).comap hφ).hol (convex.path a b) := by
    refine (h.congr _ _ fun t ht => ?_).trans (h.eq i _)
    rw [Path.curve_coe _ ⟨t, ht⟩, Path.coe_image_apply, Convex.coe_path_apply, line]
  rw [side ⟨a, ha⟩ ⟨b, hb⟩, side ⟨b, hb⟩ ⟨c, hc⟩, side ⟨a, ha⟩ ⟨c, hc⟩, ← hol_trans]
  exact hol_homotopic _ ((convex.isSimplyConnected ⟨a, ha⟩).homotopic _ _)

/-- Any triangle, after enough halvings. -/
private theorem Extends.eventually_triangle (h : Extends v m) (isOpen : ∀ i, IsOpenIn (U i) X)
    (cover : ∀ x ∈ X, ∃ i, x ∈ U i) {φ : V → E} (hφ : Continuous φ) (mem : ∀ a, φ a ∈ X) [ProperSpace V] (a b c : V) :
    ∀ᶠ n in atTop, bisect v n (line φ a b) * bisect v n (line φ b c) = bisect v n (line φ a c) := by
  let K := Metric.closedBall a (dist b a + dist c a)
  have hK : IsMap φ K X := .of_continuous hφ fun a _ => mem a
  obtain ⟨δ, pos, hδ⟩ := hK.exists_lebesgue (isCompact_closedBall _ _) isOpen cover
  have large (r : ℝ) : ∀ᶠ n in atTop, r < 2 ^ n * δ := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r / δ) (one_lt_two (α := ℝ))
    exact eventually_atTop.2 ⟨N, fun n le => (div_lt_iff₀ pos).1 (hN.trans_le (pow_le_pow_right₀ one_le_two le))⟩
  filter_upwards [large ‖b - a‖, large ‖c - b‖, large ‖c - a‖] with n
  refine bisect_triangle (K := K) (convex_closedBall _ _) (fun a ha b hb c hc ab ac => ?_) n
    a (Metric.mem_closedBall_self (by positivity)) b (by simp [K, dist_nonneg]) c (by simp [K, dist_nonneg])
  obtain ⟨i, hi⟩ := hδ a ha
  exact h.triangle ((convex_closedBall _ _).inter (convex_ball a δ)) (.of_continuous hφ fun b hb => hi b hb.1 hb.2)
    ⟨ha, Metric.mem_ball_self pos⟩ ⟨hb, mem_ball_iff_norm.2 ab⟩ ⟨hc, mem_ball_iff_norm.2 ac⟩

/-- **Holonomies glue.** -/
theorem exists_glue (isOpen : ∀ i, IsOpenIn (U i) X) (cover : ∀ x ∈ X, ∃ i, x ∈ U i) (m : ∀ i, Holonomy (U i) G)
    (agree : ∀ i j {x y : U i} (p : Path x y) (h : ∀ t, ↑(p t) ∈ U j), (m i).hol p = (m j).hol (p.restrict h)) :
    ∃ M : Holonomy X G, ∀ i, M.restrict (isOpen i).subset = m i := by
  obtain ⟨v, hv⟩ := exists_extends m agree
  have whole (γ : ℝ → E) : line γ 0 1 = γ := by funext t; simp [line]
  have stable (x y : X) (p : Path x y) : ∃ g, ∀ᶠ n in atTop, bisect v n p.curve = g := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 <|
      hv.eventually_triangle isOpen cover p.continuous_curve p.curve_mem 0 (midpoint ℝ 0 1) 1
    refine ⟨bisect v N p.curve, eventually_atTop.2 ⟨N, fun n le => ?_⟩⟩
    induction le with
    | refl => rfl
    | step le ih => rw [← ih, ← whole p.curve, bisect_line, hN _ le]
  choose hol spec using stable
  have limit {P : Prop} (h : ∀ᶠ _ : ℕ in atTop, P) : P := h.exists.choose_spec
  refine ⟨⟨hol _ _, fun p q => limit ?_, ?_⟩, fun i => ext fun x y p => limit ?_⟩
  · filter_upwards [spec _ _ p, spec _ _ q, (tendsto_add_atTop_nat 1).eventually (spec _ _ (p.trans q))] with n hp hq h
    rw [← h, ← hp, ← hq, bisect]
    congr 1 <;> refine bisect_congr hv.congr n fun t ht => ?_ <;> simp only [line, Path.curve, smul_eq_mul]
    · rw [Path.extend_trans_of_le_half _ _ (by linarith [ht.2])]; congr 2; ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]; congr 2; ring
  · rintro x y p q ⟨H⟩
    have triangle := hv.eventually_triangle isOpen cover
      (φ := fun a : ℝ × ℝ => (H.eval (projIcc 0 1 zero_le_one a.1)).curve a.2)
      (H.continuous.comp (continuous_projIcc.prodMap continuous_projIcc)).subtype_val fun _ => Path.curve_mem _ _
    refine limit ?_
    filter_upwards [spec _ _ p, spec _ _ q, triangle (0, 0) (0, 1) (1, 1), triangle (0, 0) (0, 1) (0, 1),
      triangle (0, 0) (1, 0) (1, 1), triangle (1, 0) (1, 0) (1, 1)] with n h₀ h₁ upper upper' lower lower'
    have ends (r : Path x y) : r.curve 0 = x ∧ r.curve 1 = y := by simp [Path.curve]
    unfold line at upper upper' lower lower'
    simp [ends] at upper upper' lower lower'
    rw [← h₀, ← h₁]
    simpa [upper', lower'] using upper.trans lower.symm
  · have all (n : ℕ) : ∀ a b, bisect v n (line p.curve a b) = v (line p.curve a b) := by
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro a b
        rw [bisect_line, ih, ih]
        exact hv.triangle convex_univ (.of_continuous p.continuous_curve fun t _ => p.curve_mem t) trivial trivial trivial
    filter_upwards [spec _ _ (p.mono (isOpen i).subset)] with n h
    exact h.symm.trans ((whole p.curve ▸ all n 0 1).trans (hv.eq i p))

/-- Holonomies that agree on the paths inside each set of an open cover are equal. -/
theorem ext_of_cover (isOpen : ∀ i, IsOpenIn (U i) X) (cover : ∀ x ∈ X, ∃ i, x ∈ U i) {m m' : Holonomy X G}
    (h : ∀ i {x y : X} (p : Path x y), (∀ t, ↑(p t) ∈ U i) → m.hol p = m'.hol p) {x y : X} (p : Path x y) :
    m.hol p = m'.hol p :=
  Path.induction_on_cover isOpen cover (P := fun p => m.hol p = m'.hol p) h
    (fun p q hp hq => by rw [m.hol_trans, m'.hol_trans, hp, hq])
    (fun k hp => by rw [← m.hol_homotopic k, ← m'.hol_homotopic k, hp]) p

/-- Local potentials define a holonomy if any two of them differ by a locally constant factor. -/
theorem exists_of_potentials (isOpen : ∀ i, IsOpenIn (U i) X) (cover : ∀ x ∈ X, ∃ i, x ∈ U i) (a : ι → E → G)
    (agree : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, y ∈ U i ∩ U j → (a i x)⁻¹ * a i y = (a j x)⁻¹ * a j y) :
    ∃ m : Holonomy X G, ∀ i {x y : X} (p : Path x y), (∀ t, ↑(p t) ∈ U i) → m.hol p = (a i x)⁻¹ * a i y := by
  refine (exists_glue isOpen cover (fun i => ofPotential _ (a i)) fun i j x y p h => ?_).imp
    fun M hM i x y p h => congrArg (·.hol (p.restrict h)) (hM i)
  choose V hV mem eq using fun z : ↥(U i ∩ U j) => agree i j z.1 z.2
  refine ext_of_cover (U := fun z => V z ∩ (U i ∩ U j)) (m := ofPotential _ (a i)) (m' := ofPotential _ (a j))
    (fun z => ⟨V z, hV z, rfl⟩) (fun z hz => ⟨⟨z, hz⟩, mem _, hz⟩) (fun z x y q hq => ?_)
    (p.restrict (A := U i ∩ U j) fun t => ⟨(p t).2, h t⟩)
  have hx := q.source_mem hq
  have hy := q.target_mem hq
  show (a i x)⁻¹ * a i y = (a j x)⁻¹ * a j y
  rw [eq_mul_of_inv_mul_eq (eq z x hx.1 hx.2), eq_mul_of_inv_mul_eq (eq z y hy.1 hy.2)]
  group

end FourSphere.Holonomy
