/- The sharing lemma (Lemma 4) for the outputs of a family of maps, counted up to real scalars. -/
import Mathlib
namespace SharedCoinWalk.SharedAcceptedCoins
open Finset
open scoped RealInnerProductSpace

section Main
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product core: two outputs T1, T2 that both pass the test in direction u = T1 - T2 are within 2t. -/
theorem core (T1 T2 m : E) (t : ℝ) (ht : 0 ≤ t)
    (h1 : |⟪T1 - m, T1 - T2⟫| ≤ t * ‖T1 - T2‖) (h2 : |⟪T2 - m, T1 - T2⟫| ≤ t * ‖T1 - T2‖) :
    ‖T1 - T2‖ ≤ 2 * t := by
  have e : ‖T1 - T2‖ ^ 2 = ⟪T1 - m, T1 - T2⟫ - ⟪T2 - m, T1 - T2⟫ := by
    rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]; congr 1; abel
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  by_contra hc
  have hc' : 2 * t < ‖T1 - T2‖ := lt_of_not_ge hc
  nlinarith

/-- Map form: T' = Psi T + y, Psi any map, y arbitrary. -/
theorem core_map {A : Type*} (Ψ : A → E) (y m : E) (T T0 : A) (t : ℝ) (ht : 0 ≤ t)
    (h1 : |⟪(Ψ T + y) - m, Ψ T - Ψ T0⟫| ≤ t * ‖Ψ T - Ψ T0‖)
    (h2 : |⟪(Ψ T0 + y) - m, Ψ T0 - Ψ T⟫| ≤ t * ‖Ψ T0 - Ψ T‖) :
    ‖Ψ T - Ψ T0‖ ≤ 2 * t := by
  have e : Ψ T - Ψ T0 = (Ψ T + y) - (Ψ T0 + y) := by abel
  have e2 : Ψ T0 - Ψ T = -(Ψ T - Ψ T0) := by abel
  rw [e2, inner_neg_right, abs_neg, norm_neg] at h2
  rw [e] at h1 h2 ⊢
  exact core _ _ m t ht h1 h2

/-- The tail test along c • u - c • v implies the test along u - v. -/
theorem unscale (c t : ℝ) (w u v : E) (h : t * ‖c • u - c • v‖ < |⟪w, c • u - c • v⟫|) :
    t * ‖u - v‖ < |⟪w, u - v⟫| := by
  rw [← smul_sub, norm_smul, real_inner_smul_right, abs_mul, Real.norm_eq_abs, mul_left_comm] at h
  exact lt_of_mul_lt_mul_left h (abs_nonneg c)
end Main

/-- indicator -/
noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; simp [h]
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; simp [h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg q

/-- The setting of the sharing lemma for one fixed c. A = valid inputs T over c, R = coins, C = output headers c',
I = index set of the maps that occur for (c,c'), up to the real scalar sc r.
Output on (T,r): (cp r, sc r • Psi (cp r) (ix r) T + y r). -/
structure Sys (A R C I E : Type*) [Fintype A] [Fintype R] where
  μ : A → ℝ
  ν : R → ℝ
  a : A → R → ℝ
  W : ℝ
  cp : R → C
  ix : R → I
  sc : R → ℝ
  y : R → E
  Ψ : C → I → A → E
  μ0 : ∀ T, 0 ≤ μ T
  μ1 : ∑ T, μ T = 1
  ν0 : ∀ r, 0 ≤ ν r
  ν1 : ∑ r, ν r = 1
  a0 : ∀ T r, 0 ≤ a T r
  aW : ∀ T r, a T r ≤ W
  a1 : ∀ T, ∑ r, ν r * a T r = 1

variable {A R C I E : Type*} [Fintype A] [Fintype R] [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Sys A R C I E)

namespace Sys
/-- the map used by coins r: a real multiple of a map of the family -/
def X (r : R) (T : A) : E := S.sc r • S.Ψ (S.cp r) (S.ix r) T
def out (r : R) (T : A) : C × E := (S.cp r, S.X r T + S.y r)
/-- abar = E_T a_T; accepted coins have law nu * abar -/
def abar (r : R) : ℝ := ∑ T, S.μ T * S.a T r
/-- the conclusion of the sharing lemma for coins r (T0 and the counted T are even accepted by r) -/
def Share (d t : ℝ) (r : R) : Prop :=
  ∃ T0, 0 < S.μ T0 ∧ 0 < S.a T0 r ∧
    d / (2 * S.W) ≤ ∑ T, S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t)
/-- the output of T fails the test in direction X T - X T0 -/
def bad (m : C → E) (t : ℝ) (r : R) (T T0 : A) : Prop :=
  t * ‖S.X r T - S.X r T0‖ < |⟪(S.out r T).2 - m (S.cp r), S.X r T - S.X r T0⟫|

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem one_le_W : 1 ≤ S.W := by
  have hne : (univ : Finset A).Nonempty := by
    by_contra h
    have := S.μ1
    rw [not_nonempty_iff_eq_empty.mp h] at this; simp at this
  obtain ⟨T, _⟩ := hne
  calc (1:ℝ) = ∑ r, S.ν r * S.a T r := (S.a1 T).symm
    _ ≤ ∑ r, S.ν r * S.W := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (S.aW T r) (S.ν0 r)
    _ = S.W := by rw [← sum_mul, S.ν1, one_mul]

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem accepted_law : ∑ r, S.ν r * S.abar r = 1 := by
  unfold abar
  simp_rw [mul_sum]
  rw [sum_comm]
  have : ∀ T, ∑ r, S.ν r * (S.μ T * S.a T r) = S.μ T := fun T => by
    have : ∀ r, S.ν r * (S.μ T * S.a T r) = S.μ T * (S.ν r * S.a T r) := fun r => by ring
    simp_rw [this]; rw [← mul_sum, S.a1, mul_one]
  simp_rw [this]; exact S.μ1

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- coins with abar < d weigh at most d -/
theorem light (d : ℝ) (hd : 0 ≤ d) : ∑ r, S.ν r * S.abar r * ind (S.abar r < d) ≤ d := by
  calc _ ≤ ∑ r, S.ν r * d := sum_le_sum fun r _ => by
        by_cases h : S.abar r < d
        · rw [ind_pos h, mul_one]; exact mul_le_mul_of_nonneg_left h.le (S.ν0 r)
        · rw [ind_neg h, mul_zero]; exact mul_nonneg (S.ν0 r) hd
    _ = d := by rw [← sum_mul, S.ν1, one_mul]

omit [Fintype I] in
/-- density W/d, both outputs pass, Markov: one coin value -/
theorem heavy (m : C → E) (d t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (r : R)
    (h1 : d ≤ S.abar r) (h2 : ¬ S.Share d t r) :
    d * S.abar r ≤ 4 * S.W * ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  set w : A → ℝ := fun T => S.μ T * S.a T r with hw
  have w0 : ∀ T, 0 ≤ w T := fun T => mul_nonneg (S.μ0 T) (S.a0 T r)
  have ab : S.abar r = ∑ T, w T := rfl
  -- for each accepted T0 the far mass is at least abar/2
  have far : ∀ T0, w T0 * (S.abar r / 2) ≤
      w T0 * ∑ T, w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) := by
    intro T0
    rcases (w0 T0).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hμ : 0 < S.μ T0 := lt_of_le_of_ne (S.μ0 T0) (fun h => by simp [hw, ← h] at h0)
    have ha : 0 < S.a T0 r := lt_of_le_of_ne (S.a0 T0 r) (fun h => by simp [hw, ← h] at h0)
    have hs : ∑ T, S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t) < d / (2 * S.W) := by
      by_contra hc; exact h2 ⟨T0, hμ, ha, le_of_not_gt hc⟩
    apply mul_le_mul_of_nonneg_left _ h0.le
    have key : ∀ T, w T ≤ S.W * (S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t))
        + w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) := by
      intro T
      have i1 := ind_nonneg (S.bad m t r T T0)
      have i2 := ind_nonneg (S.bad m t r T0 T)
      have i3 := mul_nonneg hW.le (mul_nonneg (S.μ0 T)
        (ind_nonneg (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t)))
      have := w0 T
      by_cases b1 : S.bad m t r T T0
      · rw [ind_pos b1]; nlinarith
      by_cases b2 : S.bad m t r T0 T
      · rw [ind_pos b2]; nlinarith
      have near : ‖S.X r T - S.X r T0‖ ≤ 2 * t :=
        core_map (S.X r) (S.y r) (m (S.cp r)) T T0 t ht (le_of_not_gt b1) (le_of_not_gt b2)
      rcases (S.a0 T r).eq_or_lt with hz | hz
      · have : w T = 0 := by simp [hw, ← hz]
        rw [this]; linarith
      · rw [ind_pos (p := 0 < S.a T r ∧ _) ⟨hz, near⟩, ind_neg b1, ind_neg b2]
        have := mul_le_mul_of_nonneg_left (S.aW T r) (S.μ0 T)
        simp only [hw]; nlinarith
    have k2 := sum_le_sum (s := univ) fun T _ => key T
    rw [sum_add_distrib, ← mul_sum, ← ab] at k2
    have k3 := mul_lt_mul_of_pos_left hs hW
    have k4 : S.W * (d / (2 * S.W)) = d / 2 := by field_simp
    linarith
  have s1 := sum_le_sum (s := univ) fun T0 _ => far T0
  rw [← sum_mul, ← ab] at s1
  set Z := ∑ T0, ∑ T, w T0 * (w T * ind (S.bad m t r T T0)) with hZ
  have s2 : ∑ T0, w T0 * ∑ T, w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) = 2 * Z := by
    have : ∑ T0, ∑ T, w T0 * (w T * ind (S.bad m t r T0 T)) = Z := by
      rw [hZ, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [mul_add, sum_add_distrib, mul_add, mul_sum, sum_add_distrib]
    rw [this]; ring
  have s3 : Z ≤ S.W * ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) := by
    rw [hZ, mul_sum]; refine sum_le_sum fun T0 _ => ?_
    rw [mul_sum]; refine sum_le_sum fun T _ => ?_
    have j := mul_nonneg (w0 T) (ind_nonneg (S.bad m t r T T0))
    have j2 := mul_le_mul_of_nonneg_left (S.aW T0 r) (S.μ0 T0)
    have j3 := mul_le_mul_of_nonneg_right j2 j
    simp only [hw] at j3 ⊢; nlinarith
  have ab0 : 0 ≤ S.abar r := hd.le.trans h1
  nlinarith

/-- law of the real output (c',T') jointly with the input: Pr[(c',T') ∈ B T] -/
noncomputable def joint (B : A → Set (C × E)) : ℝ :=
  ∑ T, ∑ r, S.μ T * (S.ν r * S.a T r * ind (S.out r T ∈ B T))
end Sys

/-- a law of pairs (c',T'), as a set function (any probability measure is one: Law.ofMeasure) -/
structure Law {C E : Type*} [Fintype C] (Q : Set (C × E) → ℝ) : Prop where
  empty : Q ∅ = 0
  mono : ∀ B B', B ⊆ B' → Q B ≤ Q B'
  union : ∀ B B', Q (B ∪ B') ≤ Q B + Q B'
  fib : ∑ c, Q {z | z.1 = c} ≤ 1

theorem Law.sub {C E J : Type*} [Fintype C] [Fintype J] {Q : Set (C × E) → ℝ} (h : Law Q)
    (B : J → Set (C × E)) : Q (⋃ j, B j) ≤ ∑ j, Q (B j) := by
  classical
  have : ∀ s : Finset J, Q (⋃ j ∈ s, B j) ≤ ∑ j ∈ s, Q (B j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h.empty]
    | insert j s hj ih =>
      rw [sum_insert hj, Finset.set_biUnion_insert]
      exact (h.union _ _).trans (by linarith)
  simpa using this univ

theorem Law.ofMeasure {C E : Type*} [Fintype C] [MeasurableSpace (C × E)]
    (ρ : MeasureTheory.Measure (C × E)) [MeasureTheory.IsProbabilityMeasure ρ]
    (hm : ∀ c, MeasurableSet {z : C × E | z.1 = c}) : Law ρ.real where
  empty := by simp
  mono := fun _ _ h => MeasureTheory.measureReal_mono h
  union := fun _ _ => MeasureTheory.measureReal_union_le _ _
  fib := by
    rw [← MeasureTheory.measureReal_iUnion_fintype]
    · exact MeasureTheory.measureReal_le_one
    · intro c c' hne
      exact Set.disjoint_left.mpr fun z h1 h2 => hne (h1.symm.trans h2)
    · exact hm

variable [Fintype C]

/-- given c', the tail of T' about m c' at radius t in every unit direction is at most δ -/
def Tail (Q : Set (C × E) → ℝ) (m : C → E) (t δ : ℝ) : Prop :=
  ∀ c u, ‖u‖ = 1 → Q {z | z.1 = c ∧ t < |⟪z.2 - m c, u⟫|} ≤ δ * Q {z | z.1 = c}

theorem tail_dir {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {t δ : ℝ} (hδ : 0 ≤ δ)
    (hT : Tail Q m t δ) (u : C → E) :
    Q {z | t * ‖u z.1‖ < |⟪z.2 - m z.1, u z.1⟫|} ≤ δ := by
  have nn : ∀ B, 0 ≤ Q B := fun B => hQ.empty ▸ hQ.mono _ _ (Set.empty_subset B)
  have each : ∀ c, Q {z | z.1 = c ∧ t * ‖u c‖ < |⟪z.2 - m c, u c⟫|} ≤ δ * Q {z | z.1 = c} := by
    intro c
    by_cases h0 : u c = 0
    · have : {z : C × E | z.1 = c ∧ t * ‖u c‖ < |⟪z.2 - m c, u c⟫|} = ∅ := by
        ext z; simp [h0]
      rw [this, hQ.empty]; exact mul_nonneg hδ (nn _)
    · have hn : 0 < ‖u c‖ := norm_pos_iff.mpr h0
      refine le_trans (hQ.mono _ _ ?_) (hT c ((‖u c‖⁻¹) • u c) ?_)
      · rintro z ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul,
          lt_div_iff₀ hn]
        exact h2
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  calc _ ≤ Q (⋃ c, {z | z.1 = c ∧ t * ‖u c‖ < |⟪z.2 - m c, u c⟫|}) :=
        hQ.mono _ _ fun z hz => Set.mem_iUnion.mpr ⟨z.1, rfl, hz⟩
    _ ≤ ∑ c, δ * Q {z | z.1 = c} := (hQ.sub _).trans (sum_le_sum fun c _ => each c)
    _ ≤ δ := by rw [← mul_sum]; nlinarith [hQ.fib]

namespace Sys
/-- (input, output) is eps-close to mu x Q (one side of total variation is enough) -/
def Close (Q : Set (C × E) → ℝ) (eps : ℝ) : Prop :=
  ∀ B : A → Set (C × E), S.joint B ≤ ∑ T, S.μ T * Q (B T) + eps

omit [Fintype I] in
/-- the true output marginal is a Law (so Q may be the marginal or an ideal law) -/
theorem law_marg : Law (fun B => S.joint fun _ => B) := by
  have w0 : ∀ T r, 0 ≤ S.ν r * S.a T r := fun T r => mul_nonneg (S.ν0 r) (S.a0 T r)
  refine ⟨by simp [joint, ind_neg], fun B B' h => ?_, fun B B' => ?_, ?_⟩
  · exact sum_le_sum fun T _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ind_mono fun hz => h hz) (w0 T r)) (S.μ0 T)
  · simp only [joint]
    rw [← sum_add_distrib]; refine sum_le_sum fun T _ => ?_
    rw [← sum_add_distrib]; refine sum_le_sum fun r _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (w0 T r)) (S.μ0 T)
    have i1 := ind_nonneg (S.out r T ∈ B)
    have i2 := ind_nonneg (S.out r T ∈ B')
    by_cases h : S.out r T ∈ B ∪ B'
    · rw [ind_pos h]
      rcases h with h | h
      · rw [ind_pos h]; linarith
      · rw [ind_pos h]; linarith
    · rw [ind_neg h]; linarith
  · simp only [joint]
    rw [sum_comm]
    refine le_of_eq (Eq.trans (sum_congr rfl fun T _ => ?_) S.μ1)
    rw [sum_comm]
    have : ∀ r, ∑ c, S.μ T * (S.ν r * S.a T r * ind (S.out r T ∈ {z : C × E | z.1 = c}))
        = S.μ T * (S.ν r * S.a T r) := fun r => by
      rw [← mul_sum, ← mul_sum, sum_eq_single (S.out r T).1]
      · rw [ind_pos (p := S.out r T ∈ {z : C × E | z.1 = (S.out r T).1}) rfl, mul_one]
      · intro c _ hc; exact ind_neg fun h => hc (Eq.symm h)
      · simp
    simp_rw [this]; rw [← mul_sum, S.a1, mul_one]

/-- the one event the proof tests: some map of the family fails in direction Psi T - Psi T0 -/
def test (m : C → E) (t : ℝ) (T0 T : A) : Set (C × E) := ⋃ i : I,
  {z | t * ‖S.Ψ z.1 i T - S.Ψ z.1 i T0‖ < |⟪z.2 - m z.1, S.Ψ z.1 i T - S.Ψ z.1 i T0⟫|}

/-- union bound over the family, against an output independent of (T,T0) -/
theorem test_le {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {t δ : ℝ} (hδ : 0 ≤ δ)
    (hT : Tail Q m t δ) (T0 T : A) : Q (S.test m t T0 T) ≤ Fintype.card I * δ := by
  refine (hQ.sub _).trans ?_
  refine (sum_le_sum fun i _ => tail_dir hQ hδ hT fun c => S.Ψ c i T - S.Ψ c i T0).trans ?_
  simp

omit [Fintype I] [Fintype C] in
/-- light coins + density W/d + both outputs pass + Markov; no hypothesis on the output law -/
theorem frame_core (m : C → E) {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤
      d + 4 * S.W / d * ∑ T0, S.μ T0 * S.joint (S.test m t T0) := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  set β : ℝ := ∑ T0, S.μ T0 * S.joint (S.test m t T0) with hβ
  set Z : R → ℝ := fun r => ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) with hZ
  have Z0 : ∀ r, 0 ≤ Z r := fun r => sum_nonneg fun T0 _ => sum_nonneg fun T _ =>
    mul_nonneg (S.μ0 T0) (mul_nonneg (mul_nonneg (S.μ0 T) (S.a0 T r)) (ind_nonneg _))
  have ab0 : ∀ r, 0 ≤ S.abar r := fun r => sum_nonneg fun T _ => mul_nonneg (S.μ0 T) (S.a0 T r)
  have pt : ∀ r, d * (S.ν r * S.abar r * ind (¬ S.Share d t r)) ≤
      d * (S.ν r * S.abar r * ind (S.abar r < d)) + 4 * S.W * (S.ν r * Z r) := by
    intro r
    have n1 := mul_nonneg (S.ν0 r) (Z0 r)
    have n2 := mul_nonneg (S.ν0 r) (ab0 r)
    have n3 := mul_nonneg hW.le n1
    have n4 := mul_nonneg hd.le n2
    by_cases hs : S.Share d t r
    · rw [ind_neg (not_not.mpr hs)]
      have := mul_nonneg n4 (ind_nonneg (S.abar r < d)); nlinarith
    rw [ind_pos hs]
    by_cases hl : S.abar r < d
    · rw [ind_pos hl]; nlinarith
    · rw [ind_neg hl]
      have := mul_le_mul_of_nonneg_left (S.heavy m d t hd ht r (le_of_not_gt hl) hs) (S.ν0 r)
      simp only [hZ]; nlinarith
  have tot : ∑ r, S.ν r * Z r ≤ β := by
    have e : ∑ r, S.ν r * Z r =
        ∑ T0, S.μ T0 * ∑ T, ∑ r, S.μ T * (S.ν r * S.a T r * ind (S.bad m t r T T0)) := by
      simp only [hZ, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun T0 _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    refine sum_le_sum fun T0 _ => mul_le_mul_of_nonneg_left ?_ (S.μ0 T0)
    exact sum_le_sum fun T _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ind_mono fun hb => Set.mem_iUnion.mpr ⟨S.ix r, unscale _ _ _ _ _ hb⟩)
          (mul_nonneg (S.ν0 r) (S.a0 T r))) (S.μ0 T)
  have s := sum_le_sum (s := univ) fun r _ => pt r
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
  have l := mul_le_mul_of_nonneg_left (S.light d hd.le) hd.le
  have t2 := mul_le_mul_of_nonneg_left tot (by positivity : (0:ℝ) ≤ 4 * S.W)
  have e2 : d * (d + 4 * S.W / d * β) = d * d + 4 * S.W * β := by field_simp
  have : d * ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤ d * (d + 4 * S.W / d * β) := by
    linarith
  exact le_of_mul_le_mul_left this hd

/-- closeness is used on one distinguisher: draw T, T0 from mu, test the output
(it reads the family, t and the centre m). -/
theorem frame_test {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t δ eps : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ)
    (hC : ∑ T0, S.μ T0 * S.joint (S.test m t T0) ≤
      ∑ T0, S.μ T0 * ∑ T, S.μ T * Q (S.test m t T0 T) + eps) :
    ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤
      d + 4 * S.W / d * (Fintype.card I * δ + eps) := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  have h1 : ∑ T0, S.μ T0 * ∑ T, S.μ T * Q (S.test m t T0 T) ≤ Fintype.card I * δ := by
    calc _ ≤ ∑ T0, S.μ T0 * ∑ T, S.μ T * (Fintype.card I * δ) := sum_le_sum fun T0 _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun T _ =>
            mul_le_mul_of_nonneg_left (S.test_le hQ hδ hT T0 T) (S.μ0 T)) (S.μ0 T0)
      _ = _ := by rw [← sum_mul, ← sum_mul, S.μ1, one_mul, one_mul]
  have h2 := mul_le_mul_of_nonneg_left (hC.trans (add_le_add_left h1 eps))
    (by positivity : (0:ℝ) ≤ 4 * S.W / d)
  have h3 := S.frame_core m hd ht
  linarith

/-- the bound is linear in eps (so it averages over c) -/
theorem frame_lin {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t δ eps : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ) (hC : S.Close Q eps) :
    ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤
      d + 4 * S.W / d * (Fintype.card I * δ + eps) := by
  refine S.frame_test hQ hδ hd ht hT ?_
  calc _ ≤ ∑ T0, S.μ T0 * (∑ T, S.μ T * Q (S.test m t T0 T) + eps) :=
        sum_le_sum fun T0 _ => mul_le_mul_of_nonneg_left (hC _) (S.μ0 T0)
    _ = _ := by simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, S.μ1, one_mul]

theorem frame {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t δ eps : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ) (hC : S.Close Q eps)
    (hb : Fintype.card I * δ + eps ≤ d ^ 2 / (4 * S.W)) :
    ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤ 2 * d := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  have h := S.frame_lin hQ hδ hd ht hT hC
  have b := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4 * S.W / d)
  have e : 4 * S.W / d * (d ^ 2 / (4 * S.W)) = d := by field_simp
  linarith

/-- The sharing lemma, with its constants. -/
theorem sh {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t s F eps : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (hF : (Fintype.card I : ℝ) ≤ 2 ^ F)
    (hT : Tail Q m t (2 * Real.exp (-(Real.pi * t ^ 2 / s ^ 2)))) (hC : S.Close Q eps)
    (he : eps ≤ d ^ 2 / (8 * S.W))
    (hts : Real.pi * t ^ 2 / s ^ 2 = F * Real.log 2 + Real.log (16 * S.W / d ^ 2)) :
    ∑ r, S.ν r * S.abar r * ind (¬ S.Share d t r) ≤ 2 * d := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  refine S.frame hQ (by positivity) hd ht hT hC ?_
  have p2 : (0:ℝ) < 2 ^ F := by positivity
  have e : Real.exp (-(Real.pi * t ^ 2 / s ^ 2)) = (2 ^ F * (16 * S.W / d ^ 2))⁻¹ := by
    rw [hts, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm F]
  have b := mul_le_mul_of_nonneg_right hF
    (by positivity : (0:ℝ) ≤ 2 * Real.exp (-(Real.pi * t ^ 2 / s ^ 2)))
  have e3 : (2:ℝ) ^ F * (2 * Real.exp (-(Real.pi * t ^ 2 / s ^ 2))) = d ^ 2 / (8 * S.W) := by
    rw [e]; field_simp; norm_num
  have e4 : d ^ 2 / (4 * S.W) = d ^ 2 / (8 * S.W) + d ^ 2 / (8 * S.W) := by field_simp; norm_num
  linarith
end Sys

namespace Sys
omit [Fintype I] [Fintype C] in
/-- per-input unlinkability (each output law eps-close to Q) gives Close -/
theorem close_of_each {Q : Set (C × E) → ℝ} {eps : ℝ}
    (h : ∀ T B, ∑ r, S.ν r * S.a T r * ind (S.out r T ∈ B) ≤ Q B + eps) : S.Close Q eps := by
  intro B
  calc S.joint B = ∑ T, S.μ T * ∑ r, S.ν r * S.a T r * ind (S.out r T ∈ B T) := by
        simp only [joint, mul_sum]
    _ ≤ ∑ T, S.μ T * (Q (B T) + eps) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T _) (S.μ0 T)
    _ = _ := by simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, S.μ1, one_mul]

end Sys

namespace ShareControls
/-- T in {0,1}; one map and a secret scalar +-1 (F=0), shifts y, rejection with W=3/2; output uniform on {1,2}. -/
noncomputable def S0 : Sys (Fin 2) (Fin 6) Unit Unit ℝ where
  μ := fun _ => 1/2
  ν := fun _ => 1/6
  a := ![![0, 3/2, 3/2, 3/2, 3/2, 0], ![3/2, 3/2, 0, 0, 3/2, 3/2]]
  W := 3/2
  cp := fun _ => ()
  ix := fun _ => ()
  sc := ![1, 1, 1, -1, -1, -1]
  y := ![0, 1, 2, 1, 2, 3]
  Ψ := fun _ _ => ![0, 1]
  μ0 := by intro; norm_num
  μ1 := by simp
  ν0 := by intro; norm_num
  ν1 := by simp
  a0 := by intro T r; fin_cases T <;> fin_cases r <;> simp <;> norm_num
  aW := by intro T r; fin_cases T <;> fin_cases r <;> simp <;> norm_num
  a1 := by intro T; fin_cases T <;> simp [Fin.sum_univ_succ] <;> norm_num

noncomputable def Q0 (B : Set (Unit × ℝ)) : ℝ := (ind (((), 1) ∈ B) + ind (((), 2) ∈ B)) / 2

theorem each (T : Fin 2) (B : Set (Unit × ℝ)) :
    ∑ r, S0.ν r * S0.a T r * ind (S0.out r T ∈ B) = Q0 B := by
  fin_cases T <;> simp [S0, Sys.out, Sys.X, Q0, Fin.sum_univ_succ] <;> norm_num <;> ring

theorem law : Law Q0 := by
  have : Q0 = fun B => S0.joint fun _ => B := by
    funext B
    simp only [Sys.joint, ← mul_sum, each]
    rw [← sum_mul, S0.μ1, one_mul]
  rw [this]; exact S0.law_marg

/-- 2-subgaussian about 3/2 at EVERY radius -/
theorem tail (τ : ℝ) (hτ : 0 ≤ τ) :
    Tail Q0 (fun _ => 3/2) τ (2 * Real.exp (-(Real.pi * τ ^ 2 / 2 ^ 2))) := by
  intro c u hu
  have f : Q0 {z | z.1 = c} = 1 := by
    unfold Q0; rw [ind_pos (by simp), ind_pos (by simp)]; norm_num
  rw [f, mul_one]
  by_cases h : τ < 1/2
  · have e := Real.add_one_le_exp (-(Real.pi * τ ^ 2 / 2 ^ 2))
    have p := Real.pi_le_four
    have p0 := Real.pi_pos
    have q : τ ^ 2 ≤ 1/4 := by nlinarith
    have q2 : Real.pi * τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ]
    have := law.mono {z | z.1 = c ∧ τ < |⟪z.2 - (3/2 : ℝ), u⟫|} {z | z.1 = c} fun z hz => hz.1
    refine (this.trans (le_of_eq f)).trans ?_
    linarith
  · have b : ∀ x : ℝ, |x - 3/2| ≤ 1/2 → ¬ τ < |⟪x - (3/2 : ℝ), u⟫| := fun x hx hc => by
      have := abs_real_inner_le_norm (x - 3/2) u
      rw [hu, mul_one, Real.norm_eq_abs] at this; linarith
    unfold Q0
    rw [ind_neg fun hc => b 1 (by norm_num [abs_le]) hc.2,
      ind_neg fun hc => b 2 (by norm_num [abs_le]) hc.2]
    have := Real.exp_pos (-(Real.pi * τ ^ 2 / 2 ^ 2))
    linarith

/-- all hypotheses of sh hold with d=1/4, F=0, s=2, eps=0; the exception 2d=1/2 is below the total mass 1
(satisfiability with rejection, W=3/2; Share is easy here since mu(T0)=1/2) -/
theorem nonvac : ∃ t : ℝ, 0 ≤ t ∧ Law Q0 ∧ S0.Close Q0 0 ∧
    Tail Q0 (fun _ => 3/2) t (2 * Real.exp (-(Real.pi * t ^ 2 / 2 ^ 2))) ∧
    Real.pi * t ^ 2 / 2 ^ 2 = 0 * Real.log 2 + Real.log (16 * S0.W / (1/4) ^ 2) ∧
    ∑ r, S0.ν r * S0.abar r * ind (¬ S0.Share (1/4) t r) ≤ 1/2 ∧ ∑ r, S0.ν r * S0.abar r = 1 := by
  have l : 0 ≤ 0 * Real.log 2 + Real.log (16 * S0.W / (1/4) ^ 2) := by
    have := Real.log_nonneg (by norm_num [S0] : (1:ℝ) ≤ 16 * S0.W / (1/4) ^ 2)
    linarith
  have p0 := Real.pi_pos
  set L := 0 * Real.log 2 + Real.log (16 * S0.W / (1/4) ^ 2) with hL
  have ht := Real.sqrt_nonneg (4 * L / Real.pi)
  have e : Real.pi * Real.sqrt (4 * L / Real.pi) ^ 2 / 2 ^ 2 = L := by
    rw [Real.sq_sqrt (by positivity)]; field_simp; ring
  have c : S0.Close Q0 0 := S0.close_of_each fun T B => by rw [each]; simp
  refine ⟨_, ht, law, c, tail _ ht, e, ?_, S0.accepted_law⟩
  have := S0.sh law (d := 1/4) (F := 0) (by norm_num) ht (by simp) (tail _ ht) c
    (by norm_num [S0]) e
  linarith

/-- the factor 2 of core is attained: tail 0 at t=1/2, and coins r=1 accept both inputs at distance 2t -/
theorem tight : Tail Q0 (fun _ => 3/2) (1/2) 0 ∧ 0 < S0.a 0 1 ∧ 0 < S0.a 1 1 ∧
    ‖S0.X 1 1 - S0.X 1 0‖ = 2 * (1/2) := by
  refine ⟨fun c u hu => ?_, by simp [S0], by simp [S0], by simp [S0, Sys.X]⟩
  have b : ∀ x : ℝ, |x - 3/2| ≤ 1/2 → ¬ (1/2 : ℝ) < |⟪x - (3/2 : ℝ), u⟫| := fun x hx hc => by
    have := abs_real_inner_le_norm (x - 3/2) u
    rw [hu, mul_one, Real.norm_eq_abs] at this; linarith
  rw [zero_mul]; unfold Q0
  rw [ind_neg fun hc => b 1 (by norm_num [abs_le]) hc.2,
    ind_neg fun hc => b 2 (by norm_num [abs_le]) hc.2]
  norm_num

end ShareControls
end SharedCoinWalk.SharedAcceptedCoins
#print axioms SharedCoinWalk.SharedAcceptedCoins.core
#print axioms SharedCoinWalk.SharedAcceptedCoins.core_map
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.light
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.heavy
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.test_le
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.frame_core
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.frame_test
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.frame_lin
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.sh
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.law_marg
#print axioms SharedCoinWalk.SharedAcceptedCoins.Law.ofMeasure
#print axioms SharedCoinWalk.SharedAcceptedCoins.Sys.close_of_each
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareControls.nonvac
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareControls.tight

namespace SharedCoinWalk.SharedAcceptedCoins
open Finset MeasureTheory
open scoped RealInnerProductSpace
/-- constants for a tail K exp(-x): x >= F ln 2 + ln(8KW/d^2) -/
theorem const_K {N K F W d x eps : ℝ} (hK : 0 < K) (hW : 0 < W) (hd : 0 < d) (hF : N ≤ 2 ^ F)
    (he : eps ≤ d ^ 2 / (8 * W)) (hx : F * Real.log 2 + Real.log (8 * K * W / d ^ 2) ≤ x) :
    d + 4 * W / d * (N * (K * Real.exp (-x)) + eps) ≤ 2 * d := by
  have p2 : (0:ℝ) < 2 ^ F := by positivity
  have e : Real.exp (-(F * Real.log 2 + Real.log (8 * K * W / d ^ 2)))
      = (2 ^ F * (8 * K * W / d ^ 2))⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm F]
  have l : Real.exp (-x) ≤ (2 ^ F * (8 * K * W / d ^ 2))⁻¹ := e ▸ Real.exp_le_exp.mpr (by linarith)
  have b := mul_le_mul_of_nonneg_right hF (by positivity : (0:ℝ) ≤ K * Real.exp (-x))
  have b1 := mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ 2 ^ F * K)
  have e3 : (2:ℝ) ^ F * K * (2 ^ F * (8 * K * W / d ^ 2))⁻¹ = d ^ 2 / (8 * W) := by field_simp
  have hb : N * (K * Real.exp (-x)) + eps ≤ 2 * (d ^ 2 / (8 * W)) := by nlinarith
  have b2 := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4 * W / d)
  have e4 : 4 * W / d * (2 * (d ^ 2 / (8 * W))) = d := by field_simp; norm_num
  linarith

/-- The same setting with countable coins (e.g. finitely many c', X; y in a lattice coset):
nu is a probability measure on a discrete space; the hop may abort (total density <= 1). -/
structure SysM (A R C I E : Type*) [Fintype A] [MeasurableSpace R] where
  μ : A → ℝ
  ν : Measure R
  a : A → R → ℝ
  W : ℝ
  cp : R → C
  ix : R → I
  sc : R → ℝ
  y : R → E
  Ψ : C → I → A → E
  μ0 : ∀ T, 0 ≤ μ T
  μ1 : ∑ T, μ T = 1
  ν1 : IsProbabilityMeasure ν
  a0 : ∀ T r, 0 ≤ a T r
  aW : ∀ T r, a T r ≤ W
  a1 : ∀ T, ∫ r, a T r ∂ν ≤ 1
  W1 : 1 ≤ W

variable {A R C I E : Type*} [Fintype A] [MeasurableSpace R] [DiscreteMeasurableSpace R] [Fintype I]
  [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SysM A R C I E)

namespace SysM
/-- the map used by coins r: a real multiple of a map of the family -/
def X (r : R) (T : A) : E := S.sc r • S.Ψ (S.cp r) (S.ix r) T
def out (r : R) (T : A) : C × E := (S.cp r, S.X r T + S.y r)
/-- abar = E_T a_T; accepted coins have law nu * abar -/
def abar (r : R) : ℝ := ∑ T, S.μ T * S.a T r
/-- the conclusion of the sharing lemma for coins r (T0 and the counted T are even accepted by r) -/
def Share (d t : ℝ) (r : R) : Prop :=
  ∃ T0, 0 < S.μ T0 ∧ 0 < S.a T0 r ∧
    d / (2 * S.W) ≤ ∑ T, S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t)
/-- the output of T fails the test in direction X T - X T0 -/
def bad (m : C → E) (t : ℝ) (r : R) (T T0 : A) : Prop :=
  t * ‖S.X r T - S.X r T0‖ < |⟪(S.out r T).2 - m (S.cp r), S.X r T - S.X r T0⟫|

omit [Fintype I] [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem intg (f : R → ℝ) (b : ℝ) (h0 : ∀ r, 0 ≤ f r) (h1 : ∀ r, f r ≤ b) : Integrable f S.ν := by
  have := S.ν1
  exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 r)]; exact h1 r)

omit [DiscreteMeasurableSpace R] [Fintype I] [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem one_le_W : 1 ≤ S.W := S.W1

omit [DiscreteMeasurableSpace R] [Fintype I] [Fintype C] in
/-- density W/d, both outputs pass, Markov: one coin value -/
theorem heavy (m : C → E) (d t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (r : R)
    (h1 : d ≤ S.abar r) (h2 : ¬ S.Share d t r) :
    d * S.abar r ≤ 4 * S.W * ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) := by
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  set w : A → ℝ := fun T => S.μ T * S.a T r with hw
  have w0 : ∀ T, 0 ≤ w T := fun T => mul_nonneg (S.μ0 T) (S.a0 T r)
  have ab : S.abar r = ∑ T, w T := rfl
  -- for each accepted T0 the far mass is at least abar/2
  have far : ∀ T0, w T0 * (S.abar r / 2) ≤
      w T0 * ∑ T, w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) := by
    intro T0
    rcases (w0 T0).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hμ : 0 < S.μ T0 := lt_of_le_of_ne (S.μ0 T0) (fun h => by simp [hw, ← h] at h0)
    have ha : 0 < S.a T0 r := lt_of_le_of_ne (S.a0 T0 r) (fun h => by simp [hw, ← h] at h0)
    have hs : ∑ T, S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t) < d / (2 * S.W) := by
      by_contra hc; exact h2 ⟨T0, hμ, ha, le_of_not_gt hc⟩
    apply mul_le_mul_of_nonneg_left _ h0.le
    have key : ∀ T, w T ≤ S.W * (S.μ T * ind (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t))
        + w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) := by
      intro T
      have i1 := ind_nonneg (S.bad m t r T T0)
      have i2 := ind_nonneg (S.bad m t r T0 T)
      have i3 := mul_nonneg hW.le (mul_nonneg (S.μ0 T)
        (ind_nonneg (0 < S.a T r ∧ ‖S.X r T - S.X r T0‖ ≤ 2 * t)))
      have := w0 T
      by_cases b1 : S.bad m t r T T0
      · rw [ind_pos b1]; nlinarith
      by_cases b2 : S.bad m t r T0 T
      · rw [ind_pos b2]; nlinarith
      have near : ‖S.X r T - S.X r T0‖ ≤ 2 * t :=
        core_map (S.X r) (S.y r) (m (S.cp r)) T T0 t ht (le_of_not_gt b1) (le_of_not_gt b2)
      rcases (S.a0 T r).eq_or_lt with hz | hz
      · have : w T = 0 := by simp [hw, ← hz]
        rw [this]; linarith
      · rw [ind_pos (p := 0 < S.a T r ∧ _) ⟨hz, near⟩, ind_neg b1, ind_neg b2]
        have := mul_le_mul_of_nonneg_left (S.aW T r) (S.μ0 T)
        simp only [hw]; nlinarith
    have k2 := sum_le_sum (s := univ) fun T _ => key T
    rw [sum_add_distrib, ← mul_sum, ← ab] at k2
    have k3 := mul_lt_mul_of_pos_left hs hW
    have k4 : S.W * (d / (2 * S.W)) = d / 2 := by field_simp
    linarith
  have s1 := sum_le_sum (s := univ) fun T0 _ => far T0
  rw [← sum_mul, ← ab] at s1
  set Z := ∑ T0, ∑ T, w T0 * (w T * ind (S.bad m t r T T0)) with hZ
  have s2 : ∑ T0, w T0 * ∑ T, w T * (ind (S.bad m t r T T0) + ind (S.bad m t r T0 T)) = 2 * Z := by
    have : ∑ T0, ∑ T, w T0 * (w T * ind (S.bad m t r T0 T)) = Z := by
      rw [hZ, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [mul_add, sum_add_distrib, mul_add, mul_sum, sum_add_distrib]
    rw [this]; ring
  have s3 : Z ≤ S.W * ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) := by
    rw [hZ, mul_sum]; refine sum_le_sum fun T0 _ => ?_
    rw [mul_sum]; refine sum_le_sum fun T _ => ?_
    have j := mul_nonneg (w0 T) (ind_nonneg (S.bad m t r T T0))
    have j2 := mul_le_mul_of_nonneg_left (S.aW T0 r) (S.μ0 T0)
    have j3 := mul_le_mul_of_nonneg_right j2 j
    simp only [hw] at j3 ⊢; nlinarith
  have ab0 : 0 ≤ S.abar r := hd.le.trans h1
  nlinarith

/-- the one event the proof tests: some map of the family fails in direction Psi T - Psi T0 -/
def test (m : C → E) (t : ℝ) (T0 T : A) : Set (C × E) := ⋃ i : I,
  {z | t * ‖S.Ψ z.1 i T - S.Ψ z.1 i T0‖ < |⟪z.2 - m z.1, S.Ψ z.1 i T - S.Ψ z.1 i T0⟫|}

omit [DiscreteMeasurableSpace R] in
/-- union bound over the family, against an output independent of (T,T0) -/
theorem test_le {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {t δ : ℝ} (hδ : 0 ≤ δ)
    (hT : Tail Q m t δ) (T0 T : A) : Q (S.test m t T0 T) ≤ Fintype.card I * δ := by
  refine (hQ.sub _).trans ?_
  refine (sum_le_sum fun i _ => tail_dir hQ hδ hT fun c => S.Ψ c i T - S.Ψ c i T0).trans ?_
  simp

/-- Pr[(c',T') ∈ B T] -/
noncomputable def joint (B : A → Set (C × E)) : ℝ :=
  ∑ T, S.μ T * ∫ r, S.a T r * ind (S.out r T ∈ B T) ∂S.ν
def Close (Q : Set (C × E) → ℝ) (eps : ℝ) : Prop :=
  ∀ B : A → Set (C × E), S.joint B ≤ ∑ T, S.μ T * Q (B T) + eps

/-- closeness is used only on the tests -/
theorem frame_test {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t δ eps : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ)
    (hC : ∀ T0, S.joint (S.test m t T0) ≤ ∑ T, S.μ T * Q (S.test m t T0 T) + eps) :
    ∫ r, S.abar r * ind (¬ S.Share d t r) ∂S.ν ≤ d + 4 * S.W / d * (Fintype.card I * δ + eps) := by
  have := S.ν1
  have hW : 0 < S.W := lt_of_lt_of_le one_pos S.one_le_W
  set g : A → A → R → ℝ := fun T0 T r => S.a T r * ind (S.out r T ∈ S.test m t T0 T) with hg
  have g0 : ∀ T0 T r, 0 ≤ g T0 T r := fun T0 T r => mul_nonneg (S.a0 T r) (ind_nonneg _)
  have gi : ∀ T0 T, Integrable (g T0 T) S.ν := fun T0 T => S.intg _ S.W (g0 T0 T) fun r =>
    (mul_le_of_le_one_right (S.a0 T r) (ind_le_one _)).trans (S.aW T r)
  have gi2 : ∀ T0, Integrable (fun r => ∑ T, S.μ T * g T0 T r) S.ν := fun T0 =>
    integrable_finsetSum _ fun T _ => (gi T0 T).const_mul _
  set Z : R → ℝ := fun r => ∑ T0, S.μ T0 * ∑ T, S.μ T * g T0 T r with hZ
  have Zi : Integrable Z S.ν := integrable_finsetSum _ fun T0 _ => (gi2 T0).const_mul _
  have Z0 : ∀ r, 0 ≤ Z r := fun r => sum_nonneg fun T0 _ => mul_nonneg (S.μ0 T0)
    (sum_nonneg fun T _ => mul_nonneg (S.μ0 T) (g0 T0 T r))
  have ab0 : ∀ r, 0 ≤ S.abar r := fun r => sum_nonneg fun T _ => mul_nonneg (S.μ0 T) (S.a0 T r)
  have c0 : (0:ℝ) ≤ 4 * S.W / d := by positivity
  have pt : ∀ r, S.abar r * ind (¬ S.Share d t r) ≤ d + 4 * S.W / d * Z r := by
    intro r
    have n := mul_nonneg c0 (Z0 r)
    by_cases hs : S.Share d t r
    · rw [ind_neg (not_not.mpr hs)]; linarith
    rw [ind_pos hs, mul_one]
    by_cases hl : S.abar r < d
    · linarith
    have h := S.heavy m d t hd ht r (le_of_not_gt hl) hs
    have h2 : ∑ T0, ∑ T, S.μ T0 * (S.μ T * S.a T r * ind (S.bad m t r T T0)) ≤ Z r := by
      refine sum_le_sum fun T0 _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun T _ => ?_) (S.μ0 T0)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ind_mono fun hb => Set.mem_iUnion.mpr ⟨S.ix r, unscale _ _ _ _ _ hb⟩) (S.a0 T r)) (S.μ0 T)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * S.W)
    have h4 : S.abar r ≤ 4 * S.W / d * Z r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
    linarith
  have eZ : ∫ r, Z r ∂S.ν = ∑ T0, S.μ T0 * S.joint (S.test m t T0) := by
    rw [hZ, integral_finsetSum _ fun T0 _ => (gi2 T0).const_mul _]
    refine sum_congr rfl fun T0 _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun T _ => (gi T0 T).const_mul _]
    simp only [integral_const_mul, joint, hg]
  have bZ : ∫ r, Z r ∂S.ν ≤ Fintype.card I * δ + eps := by
    rw [eZ]
    calc _ ≤ ∑ T0, S.μ T0 * (Fintype.card I * δ + eps) := sum_le_sum fun T0 _ => by
          refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (S.μ0 T0)
          have := sum_le_sum (s := univ) fun T _ =>
            mul_le_mul_of_nonneg_left (S.test_le hQ hδ hT T0 T) (S.μ0 T)
          rw [← sum_mul, S.μ1, one_mul] at this
          linarith
      _ = _ := by rw [← sum_mul, S.μ1, one_mul]
  have mono := integral_mono_of_nonneg (μ := S.ν)
    (Filter.Eventually.of_forall fun r => mul_nonneg (ab0 r) (ind_nonneg (¬ S.Share d t r)))
    ((integrable_const d).add (Zi.const_mul (4 * S.W / d))) (Filter.Eventually.of_forall pt)
  have e2 : ∫ r, (d + 4 * S.W / d * Z r) ∂S.ν = d + 4 * S.W / d * ∫ r, Z r ∂S.ν := by
    rw [integral_add (integrable_const d) (Zi.const_mul _), integral_const_mul]; simp
  have b2 := mul_le_mul_of_nonneg_left bZ c0
  exact mono.trans (e2.le.trans (by linarith))

theorem frame_lin {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t δ eps : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ) (hC : S.Close Q eps) :
    ∫ r, S.abar r * ind (¬ S.Share d t r) ∂S.ν ≤ d + 4 * S.W / d * (Fintype.card I * δ + eps) :=
  S.frame_test hQ hδ hd ht hT fun _ => hC _

/-- tail K exp(-pi t^2/s^2), any larger t -/
theorem shK {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E} {d t s F K eps : ℝ} (hK : 0 < K)
    (hd : 0 < d) (ht : 0 ≤ t) (hF : (Fintype.card I : ℝ) ≤ 2 ^ F)
    (hT : Tail Q m t (K * Real.exp (-(Real.pi * t ^ 2 / s ^ 2)))) (hC : S.Close Q eps)
    (he : eps ≤ d ^ 2 / (8 * S.W))
    (hts : F * Real.log 2 + Real.log (8 * K * S.W / d ^ 2) ≤ Real.pi * t ^ 2 / s ^ 2) :
    ∫ r, S.abar r * ind (¬ S.Share d t r) ∂S.ν ≤ 2 * d :=
  (S.frame_lin hQ (by positivity) hd ht hT hC).trans
    (const_K hK (lt_of_lt_of_le one_pos S.one_le_W) hd hF he hts)
end SysM

/-- Lemma 4. The input header k has law p, and the pair of input (k, T) and output is eps-close to an input
paired with an independent sample of Q. -/
theorem shared_randomness {K C I E : Type*} [Fintype K] [Fintype C] [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A R : K → Type*} [∀ k, Fintype (A k)] [∀ k, MeasurableSpace (R k)]
    [∀ k, DiscreteMeasurableSpace (R k)]
    (p : K → ℝ) (p0 : ∀ k, 0 ≤ p k) (p1 : ∑ k, p k = 1) (S : ∀ k, SysM (A k) (R k) C I E) (W : ℝ)
    (hW : ∀ k, (S k).W = W) {Q : Set (C × E) → ℝ} (hQ : Law Q) {m : C → E}
    {d t δ eps : ℝ} (hδ : 0 ≤ δ) (hd : 0 < d) (ht : 0 ≤ t) (hT : Tail Q m t δ)
    (hC : ∀ B : ∀ k, A k → Set (C × E),
      ∑ k, p k * (S k).joint (B k) ≤ ∑ k, p k * ∑ T, (S k).μ T * Q (B k T) + eps) :
    ∑ k, p k * ∫ r, (S k).abar r * ind (¬ (S k).Share d t r) ∂(S k).ν ≤
      d + 4 * W / d * (Fintype.card I * δ + eps) := by
  let g : ∀ k, A k → ℝ := fun k T0 =>
    (S k).joint ((S k).test m t T0) - ∑ T, (S k).μ T * Q ((S k).test m t T0 T)
  have mx : ∀ k, ∃ T1, ∀ T0, g k T0 ≤ g k T1 := fun k => by
    have : Nonempty (A k) := by
      by_contra h
      have := (S k).μ1
      rw [not_nonempty_iff] at h
      simp at this
    exact Finite.exists_max (g k)
  choose T1 hT1 using mx
  have h1 : ∑ k, p k * g k (T1 k) ≤ eps := by
    have := hC fun k => (S k).test m t (T1 k)
    simp only [g, mul_sub, sum_sub_distrib]; linarith
  have c0 : 0 ≤ 4 * W / d := by
    obtain ⟨k⟩ : Nonempty K := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at p1
    have := hW k ▸ (S k).W1
    positivity
  calc _ ≤ ∑ k, p k * (d + 4 * W / d * (Fintype.card I * δ + g k (T1 k))) := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hW k ▸ (S k).frame_test hQ hδ hd ht hT fun T0 => by
          have := hT1 k T0; simp only [g] at this ⊢; linarith) (p0 k)
    _ = ∑ k, (p k * (d + 4 * W / d * (Fintype.card I * δ)) + 4 * W / d * (p k * g k (T1 k))) :=
        sum_congr rfl fun k _ => by ring
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, p1]
        have := mul_le_mul_of_nonneg_left h1 c0
        linarith

namespace ShareTailBounds
abbrev V := EuclideanSpace ℝ (Fin 100)
noncomputable def e (i : Fin 100) : V := EuclideanSpace.single i 1
noncomputable def Qunit (B : Set (Unit × V)) : ℝ := ∑ i : Fin 100, 1/100 * ind (((), e i) ∈ B)
/-- 100 inputs, 100 secret maps (shifts), output e_(T+r): perfectly hiding, W = 1 -/
noncomputable def S2 : Sys (Fin 100) (Fin 100) Unit (Fin 100) V where
  μ := fun _ => 1/100
  ν := fun _ => 1/100
  a := fun _ _ => 1
  W := 1
  cp := fun _ => ()
  ix := fun r => r
  sc := fun _ => 1
  y := fun _ => 0
  Ψ := fun _ i T => e (T + i)
  μ0 := by intro; norm_num
  μ1 := by simp
  ν0 := by intro; norm_num
  ν1 := by simp
  a0 := by intro _ _; norm_num
  aW := by intro _ _; norm_num
  a1 := by intro _; simp
/-- one map, output e_T: same marginal, no hiding -/
noncomputable def S3 : Sys (Fin 100) Unit Unit Unit V where
  μ := fun _ => 1/100
  ν := fun _ => 1
  a := fun _ _ => 1
  W := 1
  cp := fun _ => ()
  ix := fun _ => ()
  sc := fun _ => 1
  y := fun _ => 0
  Ψ := fun _ _ T => e T
  μ0 := by intro; norm_num
  μ1 := by simp
  ν0 := by intro; norm_num
  ν1 := by simp
  a0 := by intro _ _; norm_num
  aW := by intro _ _; norm_num
  a1 := by intro _; simp

theorem marg3 : Qunit = fun B => S3.joint fun _ => B := by
  funext B; simp [Qunit, Sys.joint, S3, Sys.out, Sys.X]
theorem law : Law Qunit := by rw [marg3]; exact S3.law_marg
theorem close2 : S2.Close Qunit 0 := S2.close_of_each fun T B => by
  rw [add_zero]
  refine le_of_eq (Fintype.sum_equiv (Equiv.addLeft T) _ _ fun r => ?_)
  simp [S2, Sys.out, Sys.X]
theorem inner_e (i : Fin 100) (u : V) : ⟪e i - 0, u⟫ = u i := by
  simp [e, EuclideanSpace.inner_single_left]
theorem fib (c : Unit) : Qunit {z | z.1 = c} = 1 := by simp [Qunit, ind_pos]
theorem tail_half : Tail Qunit (fun _ => 0) (1/2) (1/25) := by
  intro c u hu
  rw [fib, mul_one]
  have n : ∑ i, u i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu]; norm_num
  calc _ ≤ ∑ i : Fin 100, (1/25 : ℝ) * u i ^ 2 := sum_le_sum fun i _ => by
        by_cases h : (1/2 : ℝ) < |u i|
        · have := ind_le_one (((), e i) ∈ {z : Unit × V | z.1 = c ∧ 1/2 < |⟪z.2 - 0, u⟫|})
          have q : 1/4 ≤ u i ^ 2 := by rw [← sq_abs]; nlinarith
          exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by linarith)
        · rw [ind_neg fun hc => h (inner_e i u ▸ hc.2), mul_zero]; positivity
    _ = 1/25 := by rw [← mul_sum, n, mul_one]
theorem tail_one {t δ : ℝ} (ht : 1 ≤ t) (hδ : 0 ≤ δ) : Tail Qunit (fun _ => 0) t δ := by
  intro c u hu
  rw [fib, mul_one]
  refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) hδ
  rw [ind_neg, mul_zero]
  rintro ⟨_, h⟩
  have := abs_real_inner_le_norm (e i - 0) u
  have n : ‖e i - 0‖ = 1 := by simp [e]
  rw [n, hu] at this
  have h' : t < |⟪e i - 0, u⟫| := h
  linarith
theorem far {i j : Fin 100} (h : ‖e i - e j‖ ≤ 2 * (1/2)) : i = j := by
  by_contra hne
  have a := norm_sub_sq_real (e i) (e j)
  have b : ⟪e i, e j⟫ = 0 := by
    have := inner_e i (e j); rw [sub_zero] at this; rw [this]; simp [e, hne]
  have n : ∀ k, ‖e k‖ = 1 := fun k => by simp [e]
  rw [b, n, n] at a
  nlinarith [norm_nonneg (e i - e j)]
theorem noshare {R I : Type*} [Fintype R] (S : Sys (Fin 100) R Unit I V) (r : R)
    (hμ : ∀ T, S.μ T = 1/100) (hW : S.W = 1)
    (k : ∀ T T0, ‖S.X r T - S.X r T0‖ ≤ 2 * (1/2) → T = T0) : ¬ S.Share (2/5) (1/2) r := by
  rintro ⟨T0, _, _, h⟩
  rw [sum_eq_single T0 (fun T _ hT => by rw [ind_neg fun hc => hT (k T T0 hc.2), mul_zero])
    (by simp), hμ, hW] at h
  have := ind_le_one (0 < S.a T0 r ∧ ‖S.X r T0 - S.X r T0‖ ≤ 2 * (1/2))
  linarith

/-- control: every hypothesis of frame but Close (Qunit is the true marginal); Share fails on all coins -/
theorem ctl_close : Law Qunit ∧ Tail Qunit (fun _ => 0) (1/2) (1/25) ∧
    (Fintype.card Unit : ℝ) * (1/25) + 0 ≤ (2/5) ^ 2 / (4 * S3.W) ∧ ∀ r, ¬ S3.Share (2/5) (1/2) r :=
  ⟨law, tail_half, by norm_num [S3], fun r => noshare S3 r (fun _ => rfl) rfl fun _ _ h =>
    far (by simpa only [S3, Sys.X, one_smul] using h)⟩
/-- control: perfect hiding, same tail, but 100 maps; Share fails on all coins (F is needed) -/
theorem ctl_F : Law Qunit ∧ Tail Qunit (fun _ => 0) (1/2) (1/25) ∧ S2.Close Qunit 0 ∧
    ∀ r, ¬ S2.Share (2/5) (1/2) r :=
  ⟨law, tail_half, close2, fun r => noshare S2 r (fun _ => rfl) rfl fun T T0 h =>
    add_right_cancel (far (i := T + r) (j := T0 + r) (by simpa only [S2, Sys.X, one_smul] using h))⟩
/-- all hypotheses of sh hold on S2 (d=2/5, F=7, s=1, eps=0), and mu(T0) < d/2W, so Share counts other inputs -/
theorem nonvac : ∃ t : ℝ, 0 ≤ t ∧ S2.Close Qunit 0 ∧
    Tail Qunit (fun _ => 0) t (2 * Real.exp (-(Real.pi * t ^ 2 / 1 ^ 2))) ∧
    Real.pi * t ^ 2 / 1 ^ 2 = 7 * Real.log 2 + Real.log (16 * S2.W / (2/5) ^ 2) ∧
    ∑ r, S2.ν r * S2.abar r * ind (¬ S2.Share (2/5) t r) ≤ 4/5 ∧
    ∀ T0, S2.μ T0 < (2/5) / (2 * S2.W) := by
  have l : 4 ≤ 7 * Real.log 2 + Real.log (16 * S2.W / (2/5) ^ 2) := by
    have := Real.log_two_gt_d9
    have := Real.log_nonneg (by norm_num [S2] : (1:ℝ) ≤ 16 * S2.W / (2/5) ^ 2)
    linarith
  have p0 := Real.pi_pos
  set L := 7 * Real.log 2 + Real.log (16 * S2.W / (2/5) ^ 2) with hL
  have h1 : 1 ≤ L / Real.pi := by rw [le_div_iff₀ p0]; linarith [Real.pi_le_four]
  have ht : 1 ≤ Real.sqrt (L / Real.pi) := Real.one_le_sqrt.mpr h1
  have e1 : Real.pi * Real.sqrt (L / Real.pi) ^ 2 / 1 ^ 2 = L := by
    rw [Real.sq_sqrt (by linarith)]; field_simp
  have tl := tail_one ht
    (by positivity : (0:ℝ) ≤ 2 * Real.exp (-(Real.pi * Real.sqrt (L / Real.pi) ^ 2 / 1 ^ 2)))
  refine ⟨_, by linarith, close2, tl, e1, ?_, fun _ => by norm_num [S2]⟩
  have := S2.sh law (d := 2/5) (F := 7) (by norm_num) (by linarith) (by norm_num) tl close2
    (by norm_num [S2]) e1
  linarith

/-- the same instance as a SysM (coins from a probability measure) -/
noncomputable def M2 : SysM (Fin 100) (Fin 100) Unit (Fin 100) V where
  μ := fun _ => 1/100
  ν := (PMF.uniformOfFintype (Fin 100)).toMeasure
  a := fun _ _ => 1
  W := 1
  cp := fun _ => ()
  ix := fun r => r
  sc := fun _ => 1
  y := fun _ => 0
  Ψ := fun _ i T => e (T + i)
  μ0 := by intro; norm_num
  μ1 := by simp
  ν1 := inferInstance
  a0 := by intro _ _; norm_num
  aW := by intro _ _; norm_num
  a1 := by intro _; simp
  W1 := le_rfl
theorem nonvacM : Law Qunit ∧ M2.Close Qunit 0 ∧ (∀ t δ : ℝ, 1 ≤ t → 0 ≤ δ → Tail Qunit (fun _ => 0) t δ) ∧
    ∫ r, M2.abar r ∂M2.ν = 1 := by
  refine ⟨law, fun B => ?_, fun _ _ => tail_one, by simp [M2, SysM.abar]⟩
  rw [add_zero]
  refine le_of_eq (sum_congr rfl fun T _ => ?_)
  congr 1
  show ∫ r, _ ∂(PMF.uniformOfFintype (Fin 100)).toMeasure = _
  rw [PMF.integral_eq_sum]
  refine Fintype.sum_equiv (Equiv.addLeft T) _ _ fun r => ?_
  simp [M2, SysM.out, SysM.X]

/-- control for countable coins: Share fails on all coins of M2 at t = 1/2 -/
theorem ctl_M : ∀ r, ¬ M2.Share (2/5) (1/2) r := fun r => ctl_F.2.2.2 r
/-- shared_randomness applied to M2 with one header, t = 1 and d = 2/5 -/
theorem shared_M : ∫ r, M2.abar r * ind (¬ M2.Share (2/5) 1 r) ∂M2.ν ≤ 2/5 := by
  simpa using shared_randomness (K := Unit) (fun _ => 1) (by simp) (by simp) (fun _ => M2) 1 (fun _ => rfl) law
    (d := 2/5) (eps := 0) le_rfl (by norm_num) zero_le_one (tail_one le_rfl le_rfl)
    fun B => by simpa using nonvacM.2.1 (B ())

/-- two far clusters of 100 inputs, coins accept one cluster (W = 2), 100 maps, shifts y -/
noncomputable def S4 : Sys (Fin 2 × Fin 100) (Fin 2 × Fin 100) Unit (Fin 100) V where
  μ := fun _ => 1/200
  ν := fun _ => 1/200
  a := fun T r => if r.1 = T.1 then 2 else 0
  W := 2
  cp := fun _ => ()
  ix := fun r => r.2
  sc := fun _ => 1
  y := fun r => -((((r.1 : ℕ) : ℝ) * 1000) • e 0)
  Ψ := fun _ i T => e (T.2 + i) + (((T.1 : ℕ) : ℝ) * 1000) • e 0
  μ0 := by intro; norm_num
  μ1 := by simp
  ν0 := by intro; norm_num
  ν1 := by simp
  a0 := by intro _ _; split_ifs <;> norm_num
  aW := by intro _ _; split_ifs <;> norm_num
  a1 := by
    intro T
    rw [Fintype.sum_prod_type, sum_eq_single T.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp; norm_num
theorem close4 : S4.Close Qunit 0 := S4.close_of_each fun T B => by
  rw [add_zero, Fintype.sum_prod_type,
    sum_eq_single T.1 (fun b _ hb => by simp [S4, hb]) (by simp)]
  refine le_of_eq (Fintype.sum_equiv (Equiv.addLeft T.2) _ _ fun r => ?_)
  have o : S4.out (T.1, r) T = ((), e (T.2 + r)) := by simp [S4, Sys.out, Sys.X]
  have w : S4.ν (T.1, r) * S4.a T (T.1, r) = 1/100 := by simp [S4]; norm_num
  rw [o, w]; rfl
/-- all hypotheses of frame hold (t=1, d=2/5); Share comes neither from T=T0 nor from the diameter -/
theorem nonvac4 : Tail Qunit (fun _ => 0) 1 0 ∧ S4.Close Qunit 0 ∧
    ∑ r, S4.ν r * S4.abar r * ind (¬ S4.Share (2/5) 1 r) ≤ 4/5 ∧
    (∀ T0, S4.μ T0 < (2/5) / (2 * S4.W)) ∧ ∀ r j, ‖S4.X r (1, j) - S4.X r (0, j)‖ = 1000 := by
  refine ⟨tail_one le_rfl le_rfl, close4, ?_, fun _ => by norm_num [S4], fun r j => ?_⟩
  · have := S4.frame law (d := 2/5) le_rfl (by norm_num) zero_le_one (tail_one le_rfl le_rfl) close4
      (by norm_num [S4])
    linarith
  · have : S4.X r (1, j) - S4.X r (0, j) = (1000 : ℝ) • e 0 := by simp [S4, Sys.X]
    rw [this, norm_smul]; simp [e]
end ShareTailBounds
end SharedCoinWalk.SharedAcceptedCoins
#print axioms SharedCoinWalk.SharedAcceptedCoins.shared_randomness
#print axioms SharedCoinWalk.SharedAcceptedCoins.SysM.frame_lin
#print axioms SharedCoinWalk.SharedAcceptedCoins.SysM.shK
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.ctl_close
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.ctl_F
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.nonvac
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.nonvacM
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.ctl_M
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.shared_M
#print axioms SharedCoinWalk.SharedAcceptedCoins.ShareTailBounds.nonvac4
