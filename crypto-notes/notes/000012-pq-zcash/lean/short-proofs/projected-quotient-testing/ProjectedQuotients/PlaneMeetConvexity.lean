import ProjectedQuotients.StaggeredTestDefinitions
import ProjectedQuotients.FixedListSpreadBound
import Support.Planes
/-! Planes, and the dimensions of the solutions are convex in `e`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)

lemma convex_drop (c : ℕ → ℤ) (h : ∀ t, 2 * c (t + 1) ≤ c t + c (t + 2)) {e T : ℕ} (hT : e ≤ T) (h0 : c T ≤ 0) :
    c e ≤ 0 ∨ c e + e ≤ c 0 := by
  by_cases a : ∀ t < e, c (t + 1) < c t
  · refine .inr ?_
    clear hT
    induction e with
    | zero => simp
    | succ e ih => have := ih fun t ht => a t (by omega); have := a e (by omega); push_cast; omega
  · push Not at a
    obtain ⟨t, t1, t2⟩ := a
    have up : ∀ k, c (t + k) ≤ c (t + k + 1) := fun k => by
      induction k with
      | zero => exact t2
      | succ k ih => have := h (t + k); show c (t + k + 1) ≤ c (t + k + 2); omega
    have : ∀ k, c e ≤ c (e + k) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => have := up (e + k - t); rw [show t + (e + k - t) = e + k by omega] at this; exact ih.trans this
    have := this (T - e)
    rw [show e + (T - e) = T by omega] at this
    exact .inl (this.trans h0)

section
variable {A O : Type} [CommRing A] [IsPrincipalIdealRing A] [Fintype O]
lemma bez_one {p : O → A} (h : ∀ g, (∀ o, g ∣ p o) → g ∣ 1) : ∃ u : O → A, ∑ o, u o * p o = 1 :=
  Ideal.mem_span_range_iff_exists_fun.1 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).2
    (h _ fun o => (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (Ideal.subset_span ⟨o, rfl⟩)))
lemma bez_two {p q : O → A} (h : ∀ g, (∀ o, g ∣ p o) → g ∣ 1) (h' : ∀ g k, (∀ o, g ∣ q o - k * p o) → g ∣ 1)
    (a b : A) : ∃ u : O → A, ∑ o, u o * p o = a ∧ ∑ o, u o * q o = b := by
  obtain ⟨u, hu⟩ := bez_one h
  obtain ⟨u', hu'⟩ := bez_one fun g => h' g (∑ o, u o * q o)
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (∑ o, u o * q o), ← mul_sum] at hu'
  refine ⟨fun o => a * u o + (b - a * ∑ o, u o * q o) * (u' o - (∑ o, u' o * p o) * u o), ?_, ?_⟩ <;>
    simp only [add_mul, sub_mul (u' _), mul_assoc, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  · rw [hu]; ring
  · linear_combination (b - a * ∑ o, u o * q o) * hu'
end

variable {B W : Type} [Field B] [Fintype B] [Fintype W] {d : ℕ}

lemma below_iff {j : ℕ} {a : Vec B W} : Below d j a ↔ a ∈ SampledLists.Lw d j := by
  simp only [Below, degree_lt_iff_coeff_zero, SampledLists.xp_iff]; rfl

theorem isPlane_iff {lam : ℕ} {Pl : Submodule B[X] (Vec B W)} : IsPlane d lam Pl ↔ SampledLists.IsPl d lam Pl := by
  simp only [IsPlane, below_iff, degree_lt_iff_coeff_zero, SampledLists.xp_iff]
  constructor
  · rintro ⟨a, a', N, N', rfl, h1, h2, h3, h4⟩
    refine ⟨a, a', N, N', ⟨h1, ?_, ?_, fun f f' j => (h3 f f' j).1, fun c ⟨f, f0, hf⟩ => h4 f c f0 hf, h2⟩, rfl⟩
    · simpa using (h3 1 0 (N + 1)).2 ⟨fun n e => by rw [coeff_one, ite_eq_right (by omega)], by simp⟩
    · simpa using (h3 0 1 (N' + 1)).2 ⟨by simp, fun n e => by rw [coeff_one, ite_eq_right (by omega)]⟩
  · rintro ⟨a, a', N, N', h, rfl⟩
    exact ⟨a, a', N, N', rfl, h.sum, h.p, fun f f' j => ⟨h.pd f f' j,
      fun k => add_mem (SampledLists.Lw_smul h.m1 k.1) (SampledLists.Lw_smul h.m2 k.2)⟩, fun f c f0 hf => h.sat ⟨f, f0, hf⟩⟩

lemma deg_X_mul {f : B[X]} {n : ℕ} : degree (X * f) < (n + 1 : ℕ) ↔ f.degree < n := by
  simp only [degree_lt_iff_coeff_zero]
  refine ⟨fun h m hm => by simpa using h (m + 1) (by omega), fun h m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using h m (by omega)
lemma rank_degLT (n : ℕ) : finrank B (degreeLT B n) = n := by
  rw [(degreeLTEquiv B n).finrank_eq, finrank_fin_fun]

variable (B W d) in
noncomputable def zIncl (t : ℕ) : degreeLT B (d + t) × (W → degreeLT B t) →ₗ[B] Vec B W :=
  (Submodule.subtype _).prodMap (LinearMap.compLeft (Submodule.subtype _) W)
lemma zIncl_inj (t : ℕ) : Function.Injective (zIncl B W d t) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (funext fun i => Subtype.ext (congrFun (congrArg Prod.snd h) i))
lemma mem_zIncl {t : ℕ} {z : Vec B W} : z ∈ LinearMap.range (zIncl B W d t) ↔
    z.1.degree < (d + t : ℕ) ∧ ∀ i, (z.2 i).degree < t :=
  ⟨by rintro ⟨y, rfl⟩; exact ⟨mem_degreeLT.1 y.1.2, fun i => mem_degreeLT.1 (y.2 i).2⟩,
    fun h => ⟨(⟨z.1, mem_degreeLT.2 h.1⟩, fun i => ⟨z.2 i, mem_degreeLT.2 (h.2 i)⟩), rfl⟩⟩
lemma rank_pi (t : ℕ) : finrank B (W → degreeLT B t) = Fintype.card W * t := by
  have : Module.Finite B (degreeLT B t) := Module.Finite.of_finite
  rw [finrank_pi_fintype]; simp [rank_degLT]

variable {lam N1 N2 : ℕ} {e1 e2 : Vec B W}
lemma lead_indep (h : SampledLists.PB d lam e1 e2 N1 N2) {s t : B} (e : s • SampledLists.ld d N1 e1 + t • SampledLists.ld d N2 e2 = 0) :
    s = 0 ∧ t = 0 := by
  obtain ⟨a1, a2⟩ := SampledLists.xp_c (j := N1 + N2) (N := N1) (s := s) (.inl (by omega))
  obtain ⟨b1, b2⟩ := SampledLists.xp_c (j := N1 + N2) (N := N2) (s := t) (.inl (by omega))
  have := h.pd _ _ _ (SampledLists.ld_zero (add_mem (SampledLists.Lw_smul h.m1 a1) (SampledLists.Lw_smul h.m2 b1)) (by
    rw [map_add, SampledLists.ld_smul h.m1 a1, SampledLists.ld_smul h.m2 b1, a2, b2, e]))
  exact ⟨a2 ▸ SampledLists.xp_iff.2 this.1 _ le_rfl, b2 ▸ SampledLists.xp_iff.2 this.2 _ le_rfl⟩

lemma phi_apply (z : Vec B W) : defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1) z =
    (∑ i, z.2 i * e1.2 i - z.1 * e1.1, ∑ i, z.2 i * e2.2 i - z.1 * e2.1) := by
  rw [defect_apply]; ext1 <;> simp [Prod.fst_sum, Prod.snd_sum]

lemma phi_onto (h : SampledLists.PB d lam e1 e2 N1 N2) (y : B[X] × B[X]) :
    ∃ z : Vec B W, defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1) z = y := by
  have key : ∀ g c1 c2 : B[X], (∀ o : Option W, g ∣ c1 * o.elim e1.1 e1.2 + c2 * o.elim e2.1 e2.2) →
      g ∣ c1 ∧ g ∣ c2 := fun g c1 c2 k => by
    choose a ha using k
    have e : g • ((a none, fun i => a (some i)) : Vec B W) = c1 • e1 + c2 • e2 :=
      Prod.ext (ha none).symm (funext fun i => (ha (some i)).symm)
    by_cases g0 : g = 0
    · rw [g0, zero_smul] at e
      simpa [g0] using SampledLists.ind_of h.pd c1 c2 e.symm
    · exact h.dvd g0 e
  obtain ⟨u, u1, u2⟩ := bez_two (p := fun o : Option W => o.elim e1.1 e1.2) (q := fun o => o.elim e2.1 e2.2)
    (fun g k => (key g 1 0 fun o => by simpa using k o).1)
    (fun g c k => (key g (-c) 1 fun o => by convert k o using 1; ring).2) y.1 y.2
  refine ⟨(-u none, fun i => u (some i)), ?_⟩
  rw [Fintype.sum_option] at u1 u2
  rw [phi_apply]
  ext1
  · simpa [add_comm] using u1
  · simpa [add_comm] using u2

lemma lower_one {a : Vec B W} {N t : ℕ} (ha : a ∈ SampledLists.Lw d (N + 1)) {u : Option W → B} {y : B[X]}
    (hy : y.degree < (t + 1 + N : ℕ)) (hu : ∑ o, u o * SampledLists.ld d N a o = y.coeff (t + N)) :
    degree (y - (∑ i, X ^ t * C (u (some i)) * a.2 i - X ^ t * (-C (u none) * X ^ d) * a.1)) < (t + N : ℕ) := by
  have e : ∑ i, X ^ t * C (u (some i)) * a.2 i - X ^ t * (-C (u none) * X ^ d) * a.1 =
      X ^ t * ∑ o, C (u o) * SampledLists.emb d a o := by
    rw [Fintype.sum_option, mul_add, mul_sum]
    simp only [SampledLists.emb, Option.elim, mul_assoc]; ring
  rw [e]
  rw [degree_lt_iff_coeff_zero] at hy ⊢
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + t := ⟨m - t, by omega⟩
  rw [coeff_sub, coeff_X_pow_mul, finsetSum_coeff]
  simp only [coeff_C_mul]
  rcases (show k = N ∨ N + 1 ≤ k by omega) with rfl | c
  · rw [add_comm, ← hu]; exact sub_self _
  · rw [hy _ (by omega), sum_eq_zero fun o _ => by rw [SampledLists.mem_Lw.1 ha o k c, mul_zero], sub_self]

lemma phi_big (h : SampledLists.PB d lam e1 e2 N1 N2) (e : ℕ) : ∃ T, e ≤ T ∧
    (degreeLT B (T + N1)).prod (degreeLT B (T + N2)) ≤ (LinearMap.range (zIncl B W d T)).map
      ((defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1)).restrictScalars B) := by
  choose z hz using phi_onto h
  obtain ⟨T0, hT0⟩ := Finite.exists_le fun y : degreeLT B (0 + N1) × degreeLT B (0 + N2) =>
    (z (y.1, y.2)).1.natDegree + ∑ i, ((z (y.1, y.2)).2 i).natDegree + 1
  refine ⟨T0 + e, by omega, ?_⟩
  suffices ∀ t ≤ T0 + e, (degreeLT B (t + N1)).prod (degreeLT B (t + N2)) ≤ (LinearMap.range
    (zIncl B W d (T0 + e))).map ((defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1)).restrictScalars B) from
    this _ le_rfl
  intro t
  induction t with
  | zero =>
    intro _ y hy
    have : (z y).1.natDegree + ∑ i, ((z y).2 i).natDegree + 1 ≤ T0 := hT0 (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)
    refine ⟨z y, mem_zIncl.2 ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega)), fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr ?_)⟩, hz y⟩
    have := single_le_sum (f := fun i => ((z y).2 i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  | succ t ih =>
    intro ht y hy
    obtain ⟨u, u1, u2⟩ := bez_two (p := SampledLists.ld d N1 e1) (q := SampledLists.ld d N2 e2)
      (fun g k => (Ne.isUnit fun g0 => one_ne_zero (lead_indep h (s := 1) (t := 0)
        (funext fun o => by simpa [g0] using k o)).1).dvd)
      (fun g c k => (Ne.isUnit fun g0 => one_ne_zero (lead_indep h (s := -c) (t := 1) (funext fun o => by
        have := k o
        rw [g0, zero_dvd_iff] at this
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination this)).2).dvd) (y.1.coeff (t + N1)) (y.2.coeff (t + N2))
    let w : Vec B W := (X ^ t * (-C (u none) * X ^ d), fun i => X ^ t * C (u (some i)))
    have hw : w ∈ LinearMap.range (zIncl B W d (T0 + e)) := mem_zIncl.2
      ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (lt_of_le_of_lt (b := t + d) (by dsimp only [w]; compute_degree) (by omega))),
        fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (lt_of_le_of_lt (b := t) (by dsimp only [w]; compute_degree) (by omega)))⟩
    have := ih (by omega) (x := y - defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1) w) (by
      rw [phi_apply]
      exact ⟨mem_degreeLT.2 (lower_one h.m1 (mem_degreeLT.1 hy.1) u1),
        mem_degreeLT.2 (lower_one h.m2 (mem_degreeLT.1 hy.2) u2)⟩)
    simpa using add_mem this (Submodule.mem_map_of_mem hw)

/-- the probability that a plane meets the sampled solutions is at most `1 / |B| ^ (e + min lam e)` -/
theorem meets_le {lam e : ℕ} {Pl : Submodule B[X] (Vec B W)} (h : SampledLists.IsPl d lam Pl) :
    Pr (Meets d (e := e) Pl) ≤ 1 / (Fintype.card B : ℝ) ^ (e + min lam e) := by
  obtain ⟨e1, e2, N1, N2, h, rfl⟩ := h
  have fin : ∀ t, Module.Finite B (degreeLT B t) := fun t => Module.Finite.of_finite
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Vec B W →ₗ[B[X]] B[X] × B[X], Φ = defect (fun i => (e1.2 i, e2.2 i)) (e1.1, e2.1) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Submodule B (Vec B W),
    ∀ t, S t = LinearMap.range (zIncl B W d t) ⊓ LinearMap.ker (Φ.restrictScalars B) := ⟨_, fun _ => rfl⟩
  have mS : ∀ {t z}, z ∈ S t ↔ (z.1.degree < (d + t : ℕ) ∧ ∀ i, (z.2 i).degree < t) ∧ Φ z = 0 := by
    intro t z; rw [hS, ← mem_zIncl]; rfl
  have fS : ∀ t, FiniteDimensional B (S t) := fun t => by rw [hS]; infer_instance
  set mX : Vec B W →ₗ[B] Vec B W := Algebra.lsmul B B (Vec B W) (X : B[X]) with hX
  have inj : Function.Injective mX := (injective_iff_map_eq_zero _).2 fun u k =>
    (smul_eq_zero.1 k).resolve_left X_ne_zero
  have mXS : ∀ {t z}, mX z ∈ S (t + 1) ↔ z ∈ S t := by
    intro t z
    rw [mS, mS, show Φ (mX z) = (X : B[X]) • Φ z from Φ.map_smul _ _, smul_eq_zero, or_iff_right X_ne_zero,
      ← deg_X_mul (n := d + t), forall_congr' fun i => (deg_X_mul (f := z.2 i) (n := t)).symm]
    rfl
  have conv : ∀ t, 2 * finrank B (S (t + 1)) ≤ finrank B (S t) + finrank B (S (t + 2)) := fun t => by
    have r1 := Submodule.finrank_sup_add_finrank_inf_eq (S (t + 1)) ((S (t + 1)).map mX)
    have r2 := (Submodule.equivMapOfInjective _ inj (S (t + 1))).finrank_eq
    have r3 : finrank B (S (t + 1) ⊓ (S (t + 1)).map mX : Submodule B _) ≤ finrank B (S t) :=
      le_trans (Submodule.finrank_mono (by rintro _ ⟨h1, a, -, rfl⟩; exact ⟨a, mXS.1 h1, rfl⟩))
        (Submodule.finrank_map_le mX (S t))
    have r4 : finrank B (S (t + 1) ⊔ (S (t + 1)).map mX : Submodule B _) ≤ finrank B (S (t + 2)) :=
      Submodule.finrank_mono (sup_le (fun z hz => mS.2 ⟨⟨PolyMultLevels.deg_lt_mono (mS.1 hz).1.1 (by omega),
        fun i => PolyMultLevels.deg_lt_mono ((mS.1 hz).1.2 i) (by omega)⟩, (mS.1 hz).2⟩)
        (by rintro _ ⟨a, ha, rfl⟩; exact mXS.2 ha))
    omega
  have s0 : finrank B (S 0) = 0 := Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun z hz => by
    obtain ⟨⟨-, a⟩, b⟩ := mS.1 hz
    have a : z.2 = 0 := funext fun i => by simpa using a i
    rw [hΦ, phi_apply, a] at b
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_sub, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero] at b
    exact Prod.ext (h.p.elim b.1.resolve_right b.2.resolve_right) a)
  obtain ⟨T, T1, T2⟩ := phi_big h e
  have r1 := SampledLists.rank_null (Φ.restrictScalars B) (LinearMap.range (zIncl B W d T))
  rw [← hS, LinearMap.finrank_range_of_inj (zIncl_inj T), finrank_prod, rank_pi, rank_degLT] at r1
  have r2 := Submodule.finrank_mono T2
  rw [← hΦ, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, rank_degLT, rank_degLT] at r2
  have r3 := h.sum
  have key := convex_drop (fun t => finrank B (S t) + t + lam - (Fintype.card W * t : ℕ))
    (fun t => by have := conv t; push_cast; nlinarith) T1 (by omega)
  simp only [s0, mul_zero] at key
  have q := Q_gt (B := B)
  let U' := ((S e).comap (zIncl B W d e)).map (LinearMap.snd B _ _)
  have r4 : finrank B U' ≤ finrank B (S e) := (Submodule.finrank_map_le _ _).trans
    ((Submodule.equivMapOfInjective _ (zIncl_inj e) _).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _)))
  refine (PolyMultLevels.Pr_mono (F := fun z => z ∈ U') ?_).trans ?_
  · rintro z ⟨z₀, h0, hz⟩
    refine ⟨(⟨z₀, h0⟩, z), mS.2 ⟨mem_zIncl.1 ⟨_, rfl⟩, ?_⟩, rfl⟩
    have a : ∑ i, e1.2 i * (z i).1 - e1.1 * z₀ = 0 := hz SampledLists.sp1
    have b : ∑ i, e2.2 i * (z i).1 - e2.1 * z₀ = 0 := hz SampledLists.sp2
    rw [hΦ, phi_apply]
    simp only [mul_comm (e1.2 _), mul_comm (e2.2 _), mul_comm e1.1, mul_comm e2.1] at a b
    exact Prod.ext a b
  · rw [Pr_cast, SampledLists.Pr_subm, rank_pi]
    push_cast
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by omega))
end ProjQuotientTest
