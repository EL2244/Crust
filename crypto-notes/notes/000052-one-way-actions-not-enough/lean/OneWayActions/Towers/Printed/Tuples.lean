import OneWayActions.Towers.Printed.OnePiece
import OneWayActions.Towers.Printed.Subspaces
import OneWayActions.Background.Bonferroni
import OneWayActions.LinearGroups.RandomMatrices

/-!
# From one piece to tuples of pieces

This is Lemma 7.3, with the constant `2 * 10 ^ 4` for its `O`. The first pieces of a family are again a family, so the bound
on the last list is the bound on all of them.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix Classical
open Fintype (card)

variable {F : Type} [Field F] [Fintype F]
variable {Ω D : Type} {classes : D → Setoid Ω} {μ μ' : Law D} {given : D → Law D} {ε ε' θ : ℝ}

/-- **Chebyshev's inequality.** The mean of a probability given `ω'` is usually close to its mean. -/
theorem CorrelationLe.pr_far_le (correlation : CorrelationLe μ μ' given ε') (nonneg : 0 ≤ ε') {a : D → ℝ}
    (lower : ∀ ω, 0 ≤ a ω) (upper : ∀ ω, a ω ≤ 1) {η : ℝ} (pos : 0 < η) :
    (μ'.pr fun ω' => μ.ex a + η ≤ (given ω').ex a) ≤ ε' / η ^ 2 := by
  have mean (ν : Law D) : (ν.cex fun ω => ((a ω - μ.ex a : ℝ) : ℂ)) = (ν.ex a - μ.ex a : ℝ) := by
    rw [Law.cex_ofReal, Law.ex_sub, Law.ex_const]
  have bound := correlation _ ((mean μ).trans (by simp))
  simp only [mean, Complex.norm_real, Real.norm_eq_abs, sq_abs] at bound
  have variance : (μ.ex fun ω => (a ω - μ.ex a) ^ 2) ≤ 1 := μ.ex_le_const fun ω =>
    (sq_le_one_iff_abs_le_one _).2 (abs_le.2
      ⟨by linarith [lower ω, μ.ex_le_const upper], by linarith [upper ω, μ.ex_nonneg _ lower]⟩)
  refine (Law.pr_mono _ fun ω' far => ?_).trans ((μ'.pr_ge_le (φ := fun ω' => ((given ω').ex a - μ.ex a) ^ 2)
    (fun _ => sq_nonneg _) (pow_pos pos 2)).trans
      (div_le_div_of_nonneg_right (bound.trans (mul_le_of_le_one_right nonneg variance)) (sq_nonneg η)))
  exact pow_le_pow_left₀ pos.le (by linarith) 2

/-- Two distinct functionals rarely have the same restriction. -/
theorem Piece.pr_agreeOn_le (P : Piece F classes μ μ' given ε ε') {u v : Fin P.N → F} (ne : u ≠ v) :
    (μ.pr fun ω => AgreeOn (P.B ω) u v) ≤ 1 / card F ^ P.ρ := by
  let V := LinearMap.ker (dotProductBilin F F (u - v))
  have proper : ¬⊤ ≤ V := fun le => ne <| sub_eq_zero.1 <| dotProduct_eq_zero _ fun x => le (Submodule.mem_top (x := x))
  have bound := pr_between_le proper (r := P.ρ) (by simpa using P.dimensions.1.trans P.dimensions.2)
  rw [← P.uniform, Law.pr_map] at bound
  refine le_trans (Law.pr_mono _ fun ω agree x mem => ?_) bound
  simpa [V, dotProduct_comm x] using sub_eq_zero.2 (agree x mem)

/-- The space of the coarse descriptor lies in that of the fine one. -/
theorem Piece.le_of_mem (P : Piece F classes μ μ' given ε ε') {ω ω' : D} (fine : ω' ∈ μ'.support)
    (coarse : ω ∈ (given ω').support) : P.B ω ≤ P.B ω' := by
  have dimension : finrank F (P.B ω') = P.m :=
    ((mem_support_between bot_le (by simp) (by simpa using P.dimensions.2)).1
      (P.uniform' ▸ Law.mem_support_map.2 ⟨ω', fine, rfl⟩)).2.2
  exact ((mem_support_between bot_le (by simp) (P.dimensions.1.trans dimension.ge)).1
    (P.nested ω' fine ▸ Law.mem_support_map.2 ⟨ω, coarse, rfl⟩)).2.1

variable {r : ℕ} (P : Fin r → Piece F classes μ μ' given ε ε') (Φ : D → Law (Option Ω))

/-- The tuples whose restrictions are the pieces of `Φ ω` with probability at least `θ / 2`. This is the paper's `Λᵣ`. -/
def popularTuples {r : ℕ} (P : Fin r → Piece F classes μ μ' given ε ε') (Φ : D → Law (Option Ω)) (θ : ℝ) :
    Set (∀ i, Fin (P i).N → F) :=
  {t | θ / 2 ≤ μ.ex fun ω => (Φ ω).pr fun vote => ∃ z, vote = some z ∧ ∀ i, AgreeOn ((P i).B ω) (t i) ((P i).l z)}

/-- The probability that `Φ ω` has the restrictions of `t` as its pieces with an index in `s`. -/
def agreement (s : Finset (Fin r)) (t : ∀ i, Fin (P i).N → F) (ω : D) : ℝ :=
  (Φ ω).pr fun vote => ∃ z, vote = some z ∧ ∀ i ∈ s, AgreeOn ((P i).B ω) (t i) ((P i).l z)

/-- The popular tuples for these pieces alone, filled up with zeros. -/
def popularOn (s : Finset (Fin r)) (θ : ℝ) : Finset (∀ i, Fin (P i).N → F) :=
  Finset.univ.filter fun t => (∀ i ∉ s, t i = 0) ∧ θ / 2 ≤ μ.ex (agreement P Φ s t)

/-- They are few, by the Bonferroni bound. -/
theorem card_popularOn_le (s : Finset (Fin r)) (pos : 0 < θ) (wide : ∀ i, 64 / θ ^ 2 ≤ card F ^ (P i).ρ) :
    (popularOn P Φ s θ).card ≤ 8 / θ := by
  have few := card_le_of_rarely_meet (μ.bind fun ω => (Φ ω).map (Prod.mk ω)) (popularOn P Φ s θ)
    (fun t p => ∃ z, p.2 = some z ∧ ∀ i ∈ s, AgreeOn ((P i).B p.1) (t i) ((P i).l z)) (half_pos pos)
    (fun t mem => (Finset.mem_filter.1 mem).2.2) fun t mem t' mem' ne => by
      obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
      have inside : i ∈ s := by
        by_contra outside
        exact differ (((Finset.mem_filter.1 mem).2.1 i outside).trans ((Finset.mem_filter.1 mem').2.1 i outside).symm)
      calc _ ≤ (μ.bind fun ω => (Φ ω).map (Prod.mk ω)).pr fun p => AgreeOn ((P i).B p.1) (t i) (t' i) := by
            refine Law.pr_mono _ ?_
            rintro p ⟨⟨z, vote, agree⟩, z', vote', agree'⟩ x hx
            obtain rfl : z = z' := Option.some.inj (vote.symm.trans vote')
            exact (agree i inside x hx).trans (agree' i inside x hx).symm
        _ = μ.pr fun ω => AgreeOn ((P i).B ω) (t i) (t' i) :=
            μ.ex_congr fun ω => (Φ ω).ex_const (if AgreeOn ((P i).B ω) (t i) (t' i) then 1 else 0)
        _ ≤ 1 / (64 / θ ^ 2) := ((P i).pr_agreeOn_le differ).trans (one_div_le_one_div_of_le (by positivity) (wide i))
        _ ≤ (θ / 2) ^ 2 / 2 := by rw [one_div_div]; linarith [sq_nonneg θ]
  refine few.trans ?_
  rw [div_div_eq_mul_div]
  gcongr
  norm_num

/-- A tuple that gives the pieces of a heavy class is popular, unless it is overrated given `ω'`. -/
theorem pr_overrated_le (correlation : CorrelationLe μ μ' given ε') (pos : 0 < θ) (nonneg : 0 ≤ ε') (s : Finset (Fin r))
    (T : Finset (∀ i, Fin (P i).N → F)) :
    (μ'.pr fun ω' => ∃ t ∈ T, μ.ex (agreement P Φ s t) < θ / 2 ∧ ∃ u, θ ≤ share classes Φ (given ω') u ∧
      ∀ i ∈ s, AgreeOn ((P i).B ω') (t i) ((P i).l u)) ≤ T.card * (ε' / (θ / 2) ^ 2) := by
  refine (Law.pr_exists_mem_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_).trans_eq (nsmul_eq_mul _ _))
  refine le_trans (Law.pr_mono_support _ fun ω' fine ⟨rare, u, heavy, agree⟩ => ?_)
    (correlation.pr_far_le nonneg (a := agreement P Φ s t) (fun _ => Law.pr_nonneg _ _) (fun _ => Law.pr_le_one _ _)
      (half_pos pos))
  have : share classes Φ (given ω') u ≤ (given ω').ex (agreement P Φ s t) :=
    Law.ex_mono_support _ fun ω coarse => Law.pr_mono _ fun vote ⟨z, eq, same⟩ => ⟨z, eq, fun i mem x hx =>
      (agree i mem x ((P i).le_of_mem fine coarse hx)).trans ((P i).determines ω u z same x hx)⟩
  linarith

/-- Add the pieces one at a time. After each step, the list is pruned back to the popular tuples. -/
theorem exists_list_on (coupled : Coupled classes μ μ' given) (correlation : CorrelationLe μ μ' given ε') (pos : 0 < θ)
    (le_one : θ ≤ 1) (small : 0 < ε' ∧ ε' ≤ 1) (wide : ∀ i, 64 / θ ^ 2 ≤ card F ^ (P i).ρ) (s : Finset (Fin r)) :
    ∃ Λ : Finset (∀ i, Fin (P i).N → F), Λ.card ≤ 8 / θ ∧ (∀ t ∈ Λ, ∀ i ∉ s, t i = 0) ∧
      (s.Nonempty → Λ = popularOn P Φ s θ) ∧
      (μ'.pr fun ω' => ∃ u, θ ≤ share classes Φ (given ω') u ∧
        ∀ t ∈ Λ, ¬∀ i ∈ s, AgreeOn ((P i).B ω') (t i) ((P i).l u)) ≤
        s.card * (2 * 10 ^ 4 / θ ^ 4 * ε' ^ (1 / 3 : ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ?_, by simp, by simp, (Law.pr_eq_zero _ (by simp)).trans_le (by simp)⟩
    rw [Finset.card_singleton, Nat.cast_one, le_div_iff₀ pos]
    linarith
  | insert i s new ih =>
    obtain ⟨Λ, short, zero, -, unlisted⟩ := ih
    obtain ⟨G, few, missed⟩ := (P i).exists_list coupled pos small (wide i) fun ω => (Φ ω).map (Option.map (P i).l)
    let T := (Λ ×ˢ G).image fun p => Function.update p.1 i p.2
    have overrated := pr_overrated_le P Φ correlation pos small.1.le (insert i s) T
    set x := ε' ^ (1 / 3 : ℝ)
    have xpos : 0 < x := Real.rpow_pos_of_pos small.1 _
    have xle : x ≤ 1 := Real.rpow_le_one small.1.le small.2 (by norm_num)
    have cube : ε' = x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul small.1.le]
      norm_num
    have size : (T.card : ℝ) ≤ 8 / θ * (1 / x) :=
      (Nat.cast_le.2 Finset.card_image_le).trans (by
        rw [Finset.card_product, Nat.cast_mul]
        exact mul_le_mul short few (Nat.cast_nonneg _) (by positivity))
    have prune : T.card * (ε' / (θ / 2) ^ 2) ≤ 10 ^ 4 / θ ^ 4 * x :=
      calc _ ≤ 8 / θ * (1 / x) * (x ^ 3 / (θ / 2) ^ 2) :=
          mul_le_mul size (div_le_div_of_nonneg_right cube.le (sq_nonneg _)) (div_nonneg small.1.le (sq_nonneg _))
            (by positivity)
        _ = 32 * (θ * x) / θ ^ 4 * x := by field_simp; ring
        _ ≤ _ := by
          gcongr
          linarith [mul_le_one₀ le_one xpos.le xle]
    refine ⟨popularOn P Φ (insert i s) θ, card_popularOn_le P Φ _ pos wide, fun t mem => (Finset.mem_filter.1 mem).2.1,
      fun _ => rfl, ?_⟩
    refine (Law.pr_mono _ ?_).trans (((Law.pr_or_le _ _ _).trans
      (add_le_add unlisted ((Law.pr_or_le _ _ _).trans (add_le_add missed (overrated.trans prune))))).trans_eq ?_)
    · rintro ω' ⟨u, heavy, unpopular⟩
      by_cases old : ∀ t ∈ Λ, ¬∀ j ∈ s, AgreeOn ((P j).B ω') (t j) ((P j).l u)
      · exact .inl ⟨u, heavy, old⟩
      by_cases next : ∀ g ∈ G, ¬AgreeOn ((P i).B ω') g ((P i).l u)
      · refine .inr (.inl ⟨(P i).l u, heavy.trans (Law.ex_mono _ fun ω => Law.pr_mono (Φ ω) ?_), next⟩)
        rintro _ ⟨z, rfl, same⟩
        exact ⟨_, rfl, fun y hy => ((P i).determines ω u z same y hy).symm⟩
      obtain ⟨t, ht, agree⟩ : ∃ t ∈ Λ, ∀ j ∈ s, AgreeOn ((P j).B ω') (t j) ((P j).l u) :=
        not_not.1 fun none => old fun t ht agree => none ⟨t, ht, agree⟩
      obtain ⟨g, hg, agree'⟩ : ∃ g ∈ G, AgreeOn ((P i).B ω') g ((P i).l u) :=
        not_not.1 fun none => next fun g hg agree => none ⟨g, hg, agree⟩
      have both : ∀ j ∈ insert i s, AgreeOn ((P j).B ω') (Function.update t i g j) ((P j).l u) := by
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨by rwa [Function.update_self], fun j mem => ?_⟩
        rw [Function.update_of_ne (ne_of_mem_of_not_mem mem new)]
        exact agree j mem
      refine .inr (.inr ⟨_, Finset.mem_image.2 ⟨(t, g), Finset.mem_product.2 ⟨ht, hg⟩, rfl⟩, not_le.1 fun popular =>
        unpopular _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j outside => ?_, popular⟩) both, u, heavy, both⟩)
      rw [Finset.mem_insert, not_or] at outside
      rw [Function.update_of_ne outside.1]
      exact zero t ht j outside.2
    · rw [Finset.card_insert_of_notMem new]
      push_cast
      ring

/-- **Lemma 7.3.** There are few popular tuples, and usually every heavy class has the restrictions of one of them as its
pieces. -/
theorem tuples {r : ℕ} (one : 1 ≤ r) (P : Fin r → Piece F classes μ μ' given ε ε') (coupled : Coupled classes μ μ' given)
    (correlation : CorrelationLe μ μ' given ε') (pos : 0 < θ) (small : 0 < ε' ∧ ε' ≤ 1)
    (wide : ∀ i, 64 / θ ^ 2 ≤ card F ^ (P i).ρ) (Φ : D → Law (Option Ω)) :
    (popularTuples P Φ θ).ncard ≤ 8 / θ ∧
      (μ'.pr fun ω' => ∃ u, θ ≤ share classes Φ (given ω') u ∧
        ∀ t ∈ popularTuples P Φ θ, ¬∀ i, AgreeOn ((P i).B ω') (t i) ((P i).l u)) ≤
        2 * 10 ^ 4 * r / θ ^ 4 * ε' ^ (1 / 3 : ℝ) := by
  have same : popularTuples P Φ θ = popularOn P Φ .univ θ := by
    ext t
    simp only [popularTuples, popularOn, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, not_true_eq_false,
      false_imp_iff, implies_true, true_and]
    exact iff_of_eq (congrArg (θ / 2 ≤ μ.ex ·) (funext fun ω => by simp [agreement]))
  rw [same]
  refine ⟨by simpa using card_popularOn_le P Φ .univ pos wide, ?_⟩
  by_cases le_one : θ ≤ 1
  · obtain ⟨Λ, -, -, eq, bound⟩ := exists_list_on P Φ coupled correlation pos le_one small wide .univ
    rw [eq ⟨⟨0, one⟩, Finset.mem_univ _⟩, Finset.card_univ, Fintype.card_fin] at bound
    refine (Law.pr_mono _ fun ω' ⟨u, heavy, unlisted⟩ => ⟨u, heavy, fun t mem agree =>
      unlisted t mem fun i => agree i (Finset.mem_univ i)⟩).trans (bound.trans_eq (by ring))
  · have := Real.rpow_nonneg small.1.le (1 / 3 : ℝ)
    exact (Law.pr_eq_zero _ fun ω' ⟨u, heavy, _⟩ => le_one (heavy.trans
      (Law.ex_le_const _ fun _ => Law.pr_le_one _ _))).trans_le (by positivity)

end OneWayActions.Printed
