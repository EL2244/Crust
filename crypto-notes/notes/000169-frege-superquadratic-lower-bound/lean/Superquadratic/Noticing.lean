import Superquadratic.Hiding.Independence
import Superquadratic.Noticing.BaseValues
/-!
# An expression rarely notices two places (Proposition 10.6)

Let ν be the probability that an expression notices a new random decoy. Two distant places look like two independent
decoys, so both are noticed with probability at most ν². To be noticed, a decoy must change the base value of an atom,
which Khrapchenko's bound makes rare, or collide with λ₀, or tear a lower node. Tearing means noticing two places, and so
is rare by induction on the level.
-/
noncomputable section
namespace Superquadratic
variable [Parameters] {T : Tables} {E : Expression Variable} {x y : Site}

/-- A random decoy shares a bucket with a given labeling with probability O(μ / N). -/
theorem pr_collides_le (T : Tables) (l₀ : Labeling) :
    ((unif Seed).pr fun d => Collides (decoy T d) l₀) ≤ area * ((21 * μ + 2) / (N : ℝ)) :=
  calc _ ≤ (unif Seed).pr fun d => ∃ x, ∃ ℓ : Fin (21 * μ + 2), SendsTo (decoy T d) ⟨x, ℓ, address ℓ (tile l₀ x)⟩ :=
        Law.pr_mono _ fun _ ⟨B, sends, sends₀⟩ => ⟨B.site, ⟨min B.stage (14 * μ), by omega⟩,
          Eq.trans (sendsTo_min_stage.2 sends) (Eq.symm (sendsTo_min_stage.2 sends₀))⟩
    _ ≤ Fintype.card Site * (Fintype.card (Fin (21 * μ + 2)) * (1 / (N : ℝ))) :=
        Law.pr_exists_le_card_mul_const _ fun _ => Law.pr_exists_le_card_mul_const _ fun _ => (pr_decoy_sendsTo T _).le
    _ = _ := by rw [card_site, Fintype.card_fin]; push_cast; ring

namespace Scene
variable (S : Scene) (E)

/-- ν: the probability that E notices some place of a new random decoy. -/
def noticeProb : ℝ := (unif Seed).pr fun d => ∃ x, S.Notices E (decoy S.tables d) x

/-- The probability that a new random decoy tears E. -/
def tearProb : ℝ := (unif Seed).pr fun d => S.Tears (decoy S.tables d) E

variable {E}

/-- By Lemma 10.4, a decoy that is noticed tears a bracket, collides with λ₀, or changes the base value of an atom. -/
theorem noticeProb_le (level : E.level ≤ s) : S.noticeProb E ≤
    ∑ F ∈ E.enclosed, S.tearProb F + (area * ((21 * μ + 2) / (N : ℝ)) + ∑ α ∈ E.atoms, S.sensitivity α) := by
  refine le_trans ?_ (add_le_add (Law.pr_exists_mem_le _ _ _)
    ((Law.pr_or_le _ _ _).trans (add_le_add (pr_collides_le S.tables S.planted) (Law.pr_exists_mem_le _ _ _))))
  refine Law.pr_le_add _ fun d ⟨x, α, hα, flips⟩ => ?_
  refine or_iff_not_imp_left.2 fun whole => or_iff_not_imp_left.2 fun free => ⟨α, hα, ?_⟩
  have predicts := whole_decoy free ((Expression.level_le_of_mem_atoms hα).trans level) fun F hF tears =>
    whole ⟨F, Expression.mem_enclosed_iff.2 ⟨α, hα, hF⟩, tears⟩
  rw [predicts.base_add, negateOn, ite_eq_left ⟨x, flips⟩]
  exact Bool.not_ne_self _

/-- The same, squared. The probability of tearing enters linearly, because ν is at most 1. -/
theorem noticeProb_sq_le (balanced : E.Balanced u s) : S.noticeProb E ^ 2 ≤ 2 * (∑ F ∈ E.enclosed, S.tearProb F +
    (area * ((21 * μ + 2) / (N : ℝ))) ^ 2 + u * ∑ α ∈ E.atoms, S.sensitivity α ^ 2) := by
  have square {ν β γ η : ℝ} (h₀ : 0 ≤ ν) (h₁ : ν ≤ 1) (hβ : 0 ≤ β) (h : ν ≤ β + (γ + η)) :
      ν ^ 2 ≤ 2 * (β + γ ^ 2 + η ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h h₀, mul_le_mul_of_nonneg_left h₁ hβ, sq_nonneg (ν - γ - η), sq_nonneg (γ - η)]
  refine (square (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _)
    (S.noticeProb_le balanced.level_le)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sq_sum_le_card_mul_sum_sq.trans ?_)) zero_le_two
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (E.card_atoms_le.trans balanced.fanIn_le))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Scene

/-- The mean of ν² over the background and the planted seed. -/
def noticeSquare (T : Tables) (E : Expression Variable) : ℝ :=
  (unif Seeds).ex fun σ => (World.scene (T, σ)).noticeProb E ^ 2

/-- By locality, noticing a place is a test. So two places that look like two decoys are both noticed with probability at
most ν². -/
theorem pr_notices_both_le {l l' : Seed → Seed → Labeling} (h : LikeTwoDecoys T E.level l x l' y) :
    ((unif Seeds).ex fun σ => (unif Seed).pr fun d =>
      (World.scene (T, σ)).Notices E (l σ.2 d) x ∧ (World.scene (T, σ)).Notices E (l' σ.2 d) y) ≤ noticeSquare T E := by
  rw [noticeSquare, ex_unif_pair, ex_unif_pair (Ξ := Fin (N - 1) → Seed)]
  refine Law.ex_mono _ fun seeds => ?_
  have test (x : Site) : IsTest E.level x fun l₀ l => Scene.Notices ⟨T, background T seeds, l₀⟩ E l x :=
    fun _ _ _ _ low near => Scene.notices_congr fun α hα =>
      (Scene.locality (Expression.level_le_of_mem_atoms hα) (by exact ⟨rfl, rfl, low⟩)).2 _ _ x near
  refine (h _ _ (test x) (test y)).trans_le (Law.ex_mono _ fun seed => ?_)
  rw [pow_two]
  exact mul_le_mul (Law.pr_mono _ fun _ h => ⟨x, h⟩) (Law.pr_mono _ fun _ h => ⟨y, h⟩) (Law.pr_nonneg _ _)
    (Law.pr_nonneg _ _)

theorem noticeSquare_nonneg : 0 ≤ noticeSquare T E := Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- Tearing is noticing two places as in case (i) or (ii) of Lemma 9.4. -/
theorem mean_tearProb_le (level : E.level ≤ s) :
    ((unif Seeds).ex fun σ => (World.scene (T, σ)).tearProb E) ≤ 2 * (area : ℝ) ^ 2 * noticeSquare T E := by
  have guarded {p : Prop} {A : Seeds × Seed → Prop}
      (h : p → ((unif Seeds).ex fun σ => (unif Seed).pr fun d => A (σ, d)) ≤ noticeSquare T E) :
      ((unif (Seeds × Seed)).pr fun ω => p ∧ A ω) ≤ noticeSquare T E := by
    by_cases hp : p
    · exact (Law.pr_mono _ fun _ => And.right).trans ((pr_unif_prod A).trans_le (h hp))
    · exact (Law.pr_eq_zero _ fun _ h => hp h.1).trans_le noticeSquare_nonneg
  calc _ = (unif (Seeds × Seed)).pr fun ω => (World.scene (T, ω.1)).Tears (decoy T ω.2) E := (pr_unif_prod _).symm
    _ ≤ Fintype.card Site * (Fintype.card Site * (noticeSquare T E + noticeSquare T E)) := by
        refine Law.pr_exists_le_card_mul_const _ fun x => Law.pr_exists_le_card_mul_const _ fun y => ?_
        refine (Law.pr_or_le _ _ _).trans (add_le_add (guarded fun far => ?_) (guarded fun height => ?_))
        · exact pr_notices_both_le (likeTwoDecoys_decoy T level far)
        · exact pr_notices_both_le (likeTwoDecoys_planted T level height.1 height.2)
    _ = _ := by rw [card_site]; ring

/-- The factor by which the implied constant grows from one level to the next. It does not depend on b. -/
def noticeFactor : ℕ := 2 * (2 * area ^ 2 * s + area ^ 2 + leafFactor s)

/-- u μ² / N², up to a constant. -/
def noticeUnit : ℝ := u * ((21 * μ + 2) / (N : ℝ)) ^ 2

/-- The step of the induction on the level. -/
theorem noticeSquare_le_of_enclosed (balanced : E.Balanced u s) {c : ℝ} (hc : noticeUnit ≤ c)
    (ih : ∀ F ∈ E.enclosed, noticeSquare T F ≤ c * F.size) : noticeSquare T E ≤ noticeFactor * c * E.size := by
  have c_nonneg : 0 ≤ c := le_trans (by unfold noticeUnit; positivity) hc
  have tearing : ∑ F ∈ E.enclosed, ((unif Seeds).ex fun σ => (World.scene (T, σ)).tearProb F) ≤
      2 * (area : ℝ) ^ 2 * (c * (s * E.size)) :=
    calc _ ≤ ∑ F ∈ E.enclosed, 2 * (area : ℝ) ^ 2 * (c * F.size) := Finset.sum_le_sum fun F hF =>
          (mean_tearProb_le (balanced.of_mem_enclosed hF).level_le).trans (by have := ih F hF; gcongr)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          exact_mod_cast E.sum_size_enclosed_le.trans (Nat.mul_le_mul_right _ balanced.level_le)
  have colliding : (area * ((21 * μ + 2) / (N : ℝ))) ^ 2 ≤ (area : ℝ) ^ 2 * (c * E.size) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ noticeUnit := le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast u_pos)
      _ ≤ c := hc
      _ ≤ c * E.size := le_mul_of_one_le_right c_nonneg (by exact_mod_cast E.size_pos)
  have changing : u * ∑ α ∈ E.atoms, ((unif Seeds).ex fun σ => (World.scene (T, σ)).sensitivity α ^ 2) ≤
      leafFactor s * (c * E.size) :=
    calc _ ≤ (u : ℝ) * ∑ α ∈ E.atoms, leafFactor s * ((21 * μ + 2) / (N : ℝ) ^ 2) * α.size := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α hα => ?_) (Nat.cast_nonneg _)
          rw [ex_unif_pair, Law.ex_comm]
          exact Law.ex_le_const _ fun seed =>
            mean_sq_sensitivity_le T (planted seed) ((Expression.level_le_of_mem_atoms hα).trans balanced.level_le)
      _ ≤ u * (leafFactor s * ((21 * μ + 2) ^ 2 / (N : ℝ) ^ 2) * E.size) := by
          rw [← Finset.mul_sum]
          gcongr
          · exact_mod_cast Nat.le_self_pow two_ne_zero (21 * μ + 2)
          · exact_mod_cast E.sum_size_atoms_le
      _ = leafFactor s * (noticeUnit * E.size) := by unfold noticeUnit; ring
      _ ≤ _ := by gcongr
  refine (Law.ex_mono _ fun σ => (World.scene (T, σ)).noticeProb_sq_le balanced).trans ?_
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_sum, Law.ex_const, noticeFactor]
  push_cast
  linarith

/-- **Proposition 10.6.** The mean of ν² is O(u μ² size(E) / N²). By `pr_notices_both_le`, so is the probability of
noticing two places as in any case of Lemma 9.4. -/
theorem noticeSquare_le (balanced : E.Balanced u s) :
    noticeSquare T E ≤ noticeFactor ^ (s + 1) * noticeUnit * E.size := by
  suffices ∀ t, E.level < t → noticeSquare T E ≤ noticeFactor ^ t * noticeUnit * E.size from
    this _ (Nat.lt_succ_of_le balanced.level_le)
  have factor : 1 ≤ noticeFactor := Nat.succ_le_of_lt (by unfold noticeFactor leafFactor; positivity)
  intro t level
  induction t generalizing E with
  | zero => omega
  | succ t ih =>
    rw [pow_succ', mul_assoc (noticeFactor : ℝ)]
    refine noticeSquare_le_of_enclosed balanced ?_ fun F hF => ?_
    · exact le_mul_of_one_le_left (by unfold noticeUnit; positivity) (by exact_mod_cast Nat.one_le_pow t _ factor)
    · exact ih (balanced.of_mem_enclosed hF) (by have := Expression.level_lt_of_mem_enclosed hF; omega)

end Superquadratic
