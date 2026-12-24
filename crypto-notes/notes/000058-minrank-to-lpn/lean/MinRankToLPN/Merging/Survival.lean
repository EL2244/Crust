import MinRankToLPN.Merging.Generations
import Shared.Probability.Basic

/-!
# One step of the branching process (the proof of Lemma 11.3)

Let every product deal one bit to a random factor. Tracing the bit back from a set of cross terms is a critical branching process.
At each step, either its size really fluctuates, or the heights in the set draw closer together, and the second cannot go on for ever.

The paper runs a submartingale backwards through all generations. We state the same estimate as an invariant of one generation
(`Rarely`), so that there is only one step to prove.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset Real

/-- Jensen's inequality for one random bit, with a gain in proportion to its variance. -/
theorem exp_mul_gain_le {t x : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    exp (-t * x) * (1 + t ^ 2 / 4 * (x * (1 - x))) ≤ x * exp (-t) + (1 - x) * 1 := by
  have square (y : ℝ) (h : -2 ≤ y) : (y / 2 + 1) ^ 2 ≤ exp y :=
    (pow_le_pow_left₀ (by linarith) (add_one_le_exp _) 2).trans_eq (by rw [pow_two, ← exp_add, add_halves])
  calc _ = exp (-t * x) * (x * ((t * x - t) / 2 + 1) ^ 2 + (1 - x) * (t * x / 2 + 1) ^ 2) := by ring
    _ ≤ exp (-t * x) * (x * exp (t * x - t) + (1 - x) * exp (t * x)) := by
      have := mul_nonneg t0 x0
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (square _ (by linarith)) x0)
        (mul_le_mul_of_nonneg_left (square _ (by linarith)) (by linarith))) (exp_pos _).le
    _ = x * exp (-t * x + (t * x - t)) + (1 - x) * exp (-t * x + t * x) := by rw [exp_add, exp_add]; ring
    _ = _ := by rw [show -t * x + (t * x - t) = -t by ring, show -t * x + t * x = 0 by ring, exp_zero]

namespace Generation
variable {g : ℕ} [NeZero g] {Idx : Type} [Fintype Idx] {Γ : Generation} {t γ δ : ℝ}

/-- The heights in `T` differ by less than `Δ`. -/
def Within (Γ : Generation) (T : Finset Γ.Node) (Δ : ℕ) : Prop := ∀ P ∈ T, ∀ Q ∈ T, Γ.height P < Γ.height Q + Δ

open Classical

/-- The factors that the cross terms in `T` take from the product `β`. -/
def places (T : Finset (Γ.next g Idx).Node) (β : Γ.Node × Idx) : Finset (Fin g) := {u | ∃ w ∈ T, parent w u = β}

/-- The parents that would pass the bit down to `T`, if they read it. -/
def sources (T : Finset (Γ.next g Idx).Node) (colour : Γ.Node × Idx → Fin g) : Finset Γ.Node :=
  image Prod.fst {β | colour β ∈ places T β}

variable {T : Finset (Γ.next g Idx).Node} {colour : Γ.Node × Idx → Fin g} {Δ : ℕ}

theorem mem_places {β : Γ.Node × Idx} {u : Fin g} : u ∈ places T β ↔ ∃ w ∈ T, parent w u = β := by simp [places]

theorem exists_of_mem_sources {P : Γ.Node} (h : P ∈ sources T colour) : ∃ w ∈ T, Γ.height (parent w 0).1 = Γ.height P := by
  obtain ⟨β, hβ, rfl⟩ := mem_image.1 h
  obtain ⟨w, hw, eq⟩ := mem_places.1 (mem_filter.1 hβ).2
  exact ⟨w, hw, by rw [height_parent w 0 (colour β), eq]⟩

/-- The process is critical: on average each cross term has one source. -/
theorem sum_places_le (T : Finset (Γ.next g Idx).Node) : ∑ β, #(places T β) ≤ #T * g := calc
  _ = ∑ u : Fin g, #(T.image (parent · u)) := by
    simp only [places, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext β; simp
  _ ≤ ∑ _u : Fin g, #T := sum_le_sum fun _ _ => card_image_le
  _ = _ := by simp [mul_comm]

/-- A convex function of the number of sources gains from the variance of any one candidate. -/
theorem le_ex_exp_sources (t0 : 0 ≤ t) (t1 : t ≤ 1) (T : Finset (Γ.next g Idx).Node) (β₀ : Γ.Node × Idx) :
    exp (-t * #T) * (1 + t ^ 2 / 4 * (#(places T β₀) / g * (1 - #(places T β₀) / g))) ≤
      ((unif (Fin g)).iid _).ex fun colour => exp (-t * #(sources T colour)) := by
  let x (β : Γ.Node × Idx) : ℝ := (unif (Fin g)).pr (· ∈ places T β)
  have hx (β) : x β = #(places T β) / g := by simp only [x, pr_unif_mem, Fintype.card_fin]
  have gain (β) : 1 ≤ 1 + t ^ 2 / 4 * (x β * (1 - x β)) :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (Law.pr_nonneg _ _) (sub_nonneg.2 (Law.pr_le_one _ _))))
  have mean : ∑ β, x β ≤ #T := by
    simp only [hx, ← sum_div]
    exact (div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos g))).2 (by exact_mod_cast sum_places_le T)
  calc _ ≤ ∏ β, exp (-t * x β) * (1 + t ^ 2 / 4 * (x β * (1 - x β))) := by
        rw [prod_mul_distrib, ← exp_sum, ← mul_sum, ← hx, ← mul_prod_erase univ _ (mem_univ β₀)]
        have nonneg := zero_le_one.trans (gain β₀)
        exact mul_le_mul (exp_le_exp.2 (by nlinarith)) (le_mul_of_one_le_right nonneg
          (one_le_prod₀ fun β _ => gain β)) nonneg (exp_pos _).le
    _ ≤ ∏ β, (unif (Fin g)).ex fun u => if u ∈ places T β then exp (-t) else 1 :=
        prod_le_prod₀ (fun β _ => mul_nonneg (exp_pos _).le (zero_le_one.trans (gain β))) fun β _ =>
          (exp_mul_gain_le t0 t1 (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans (Law.ex_ite _ _ _ _).ge
    _ ≤ _ := by
        rw [← Law.ex_pi_prod]
        refine Law.ex_mono _ fun colour => ?_
        rw [← prod_filter, prod_const, ← exp_nat_mul, mul_comm]
        exact exp_le_exp.2 (mul_le_mul_of_nonpos_left (Nat.cast_le.2 card_image_le) (by linarith))

theorem within_sources_succ (h : Within _ T Δ) : Γ.Within (sources T colour) (Δ + 1) := fun P hP Q hQ => by
  obtain ⟨w, hw, eq⟩ := exists_of_mem_sources hP
  obtain ⟨w', hw', eq'⟩ := exists_of_mem_sources hQ
  have : Γ.height (parent w 0).1 ≤ (Γ.next g Idx).height w := Nat.le_add_right _ _
  have := height_next_le w'
  have := h w hw w' hw'
  omega

/-- **The purpose of the heights.** Suppose that every candidate supplies a first factor. In each class, the least candidate then has
a child that rises and the greatest has one that does not. So the heights of the candidates are closer together than those in `T`. -/
theorem within_sources (first : ∀ w ∈ T, ∀ u, 0 ∈ places T (parent w u)) (h : Within _ T (Δ + 1)) :
    Γ.Within (sources T colour) Δ := fun P hP Q hQ => by
  let children (P : Γ.Node) := T.filter fun w => Γ.height (parent w 0).1 = Γ.height P
  have some {P} (hP : P ∈ sources T colour) : (children P).Nonempty := (exists_of_mem_sources hP).imp fun _ => mem_filter.2
  have again {P w} (hw : w ∈ children P) (u) : ∃ w' ∈ children P, parent w' 0 = parent w u := by
    obtain ⟨w', hw', eq⟩ := mem_places.1 (first w (mem_filter.1 hw).1 u)
    exact ⟨w', mem_filter.2 ⟨hw', by rw [eq, height_parent w u 0, (mem_filter.1 hw).2]⟩, eq⟩
  obtain ⟨w, hw, least⟩ := (children P).exists_min_image (fun w => Fintype.equivFin _ (parent w 0)) (some hP)
  obtain ⟨w', hw', greatest⟩ := (children Q).exists_max_image (fun w => Fintype.equivFin _ (parent w 0)) (some hQ)
  have rises := height_of_least (w := w) fun u => (again hw u).elim fun v hv => hv.2 ▸ least v hv.1
  have stays := height_of_greatest (w := w') fun u => (again hw' u).elim fun v hv => hv.2 ▸ greatest v hv.1
  have := h w (mem_filter.1 hw).1 w' (mem_filter.1 hw').1
  rw [rises, stays, (mem_filter.1 hw).2, (mem_filter.1 hw').2] at this
  omega

theorem exists_heir_iff {readers : Set Γ.Node} : (∃ w ∈ T, w ∈ heirs colour readers) ↔ ∃ P ∈ sources T colour, P ∈ readers := by
  constructor
  · rintro ⟨w, hw, u, reads, dealt⟩
    exact ⟨(parent w u).1, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, mem_places.2 ⟨w, hw, by rw [dealt]⟩⟩), reads⟩
  · rintro ⟨P, hP, reads⟩
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hP
    obtain ⟨w, hw, eq⟩ := mem_places.1 (mem_filter.1 hβ).2
    exact ⟨w, hw, colour β, by rwa [eq], by rw [eq]⟩

/-- A candidate that supplies some factor, but never a first one, has a variance of at least `1 / 2g`. -/
theorem le_variance {U : Finset (Fin g)} (some : U.Nonempty) (absent : 0 ∉ U) : (1 / (2 * g) : ℝ) ≤ #U / g * (1 - #U / g) := by
  have lower : (1 : ℝ) ≤ #U := Nat.one_le_cast.2 (card_pos.2 some)
  have upper : (#U + 1 : ℝ) ≤ g := by
    exact_mod_cast (card_lt_univ_of_notMem absent).trans_eq (Fintype.card_fin g)
  generalize (#U : ℝ) = x at lower upper
  have pos : (0 : ℝ) < g := by linarith
  calc (1 / (2 * g) : ℝ) = g / 2 / g ^ 2 := by field_simp
    _ ≤ x * (g - x) / g ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp

/-- Under `μ`, a set of nodes is hardly more likely to read the bit than if each did so independently, with a probability of about `t`.
The relative error is `δ`, and grows with the spread of their heights. -/
def Rarely (Γ : Generation) (t γ δ : ℝ) (μ : Law (Set Γ.Node)) : Prop :=
  ∀ T Δ, Γ.Within T Δ → (1 - δ * γ ^ Δ) * (μ.pr fun readers => ∃ P ∈ T, P ∈ readers) ≤ 1 - exp (-t * #T)

theorem rarely_one (t0 : 0 ≤ t) (γ1 : 1 ≤ γ) (μ : Law (Set Γ.Node)) : Γ.Rarely t γ 1 μ := fun T Δ _ => by
  have : exp (-t * #T) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [one_le_pow₀ γ1 (n := Δ)]) (μ.pr_nonneg _)).trans (sub_nonneg.2 this)

theorem Rarely.pr_mem_le {μ : Law (Set Γ.Node)} (h : Γ.Rarely t γ δ μ) (half : δ * γ ≤ 1 / 2) (P : Γ.Node) :
    μ.pr (P ∈ ·) ≤ 2 * t := by
  have := h {P} 1 (by simp [Within])
  simp only [card_singleton, Nat.cast_one, mul_one, mem_singleton, exists_eq_left, pow_one] at this
  linarith [add_one_le_exp (-t), mul_le_mul_of_nonneg_right half (μ.pr_nonneg (P ∈ ·))]

/-- **One step of Lemma 11.3.** With random colours, the error shrinks by the factor `γ` in every generation. -/
theorem Rarely.next {μ : Law (Set Γ.Node)} (h : Γ.Rarely t γ (δ * γ) μ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (γ1 : 1 ≤ γ)
    (small : γ ^ 2 ≤ 1 + t ^ 2 / 4 * (1 / (2 * g))) :
    (Γ.next g Idx).Rarely t γ δ (((unif (Fin g)).iid _).bind fun colour => μ.map (heirs colour)) := by
  intro T Δ within
  rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  generalize eq : Law.pr _ (fun readers : Set (Γ.next g Idx).Node => ∃ P ∈ T, P ∈ readers) = p
  have back (Δ') (close : ∀ colour, Γ.Within (sources T colour) Δ') :
      (1 - δ * γ * γ ^ Δ') * p ≤ 1 - ((unif (Fin g)).iid _).ex fun colour => exp (-t * #(sources T colour)) := by
    simpa only [← eq, Law.pr_bind, Law.pr_map, exists_heir_iff, Law.ex_sub, Law.ex_const, Law.ex_const_mul] using
      ((unif (Fin g)).iid (Γ.Node × Idx)).ex_mono fun colour => h _ _ (close colour)
  by_cases first : ∀ w ∈ T, ∀ u, 0 ∈ places T (parent w u)
  · -- The heights draw together.
    obtain ⟨Δ, rfl⟩ : ∃ Δ', Δ = Δ' + 1 := ⟨Δ - 1, by have := within w₀ hw₀ w₀ hw₀; omega⟩
    rw [pow_succ', ← mul_assoc]
    refine (back Δ fun _ => within_sources first within).trans (sub_le_sub_left ?_ 1)
    refine le_trans (le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right ?_)) (le_ex_exp_sources t0 t1 T (parent w₀ 0))
    refine mul_nonneg (by positivity) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) g.cast_nonneg)
      (sub_nonneg.2 ((div_le_one (Nat.cast_pos.2 (NeZero.pos g))).2 ?_)))
    simpa using card_le_univ (places T (parent w₀ 0))
  · -- Some candidate may or may not be a source.
    simp only [not_forall] at first
    obtain ⟨w, hw, u, absent⟩ := first
    have variance := mul_le_mul_of_nonneg_left (le_variance ⟨u, mem_places.2 ⟨w, hw, rfl⟩⟩ absent) (show 0 ≤ t ^ 2 / 4 by positivity)
    have gain := (mul_le_mul_of_nonneg_left (small.trans (add_le_add le_rfl variance)) (exp_pos (-t * #T)).le).trans
      (le_ex_exp_sources t0 t1 T (parent w u))
    have spread := back _ fun _ => within_sources_succ within
    have square : 1 ≤ γ ^ 2 := one_le_pow₀ γ1
    have missed : 0 ≤ 1 - p := sub_nonneg.2 (eq ▸ Law.pr_le_one _ _)
    refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le square)
    rw [pow_succ] at spread
    linarith [le_mul_of_one_le_right missed square]

end Generation
end MinRankToLPN.Merging
