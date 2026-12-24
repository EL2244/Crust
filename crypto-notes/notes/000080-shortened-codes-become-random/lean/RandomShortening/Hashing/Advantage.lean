import RandomShortening.Hashing.Bets
import RandomShortening.Runs

/-!
# The advantage of a distinguisher

The minor is known from the linear relations that the kept vectors satisfy modulo the pool. We write the kept vectors
as a linear map `J`, so that the relations modulo `U` form the space `U.comap J`. A *test* is a property of that space, and
its *advantage* says how well it tells whether the last member of the pool was a row or a uniform vector.

Two things are proved. If the advantage is noticeable, then nearly every row has a high score. And the advantage is a
martingale under shortening, so with noticeable probability it survives a run.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V W X : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup X] [Module F X]

/-- Dividing by a part of the pool does not change the relations. -/
theorem relations_map (J : X →ₗ[F] V) (ψ : V →ₗ[F] W) (U : Submodule F V) :
    (U.map ψ).comap (ψ ∘ₗ J) = (LinearMap.ker ψ ⊔ U).comap J := by
  rw [comap_comp, comap_map_eq, sup_comm]

/-- A subspace of codimension `ω` is the kernel of a map onto dimension `ω`. -/
theorem exists_onto_ker_eq {K ω : ℕ} (U : Submodule F (Fin K → F)) (h : finrank F U + ω = K) :
    ∃ ψ : Map F K ω, Function.Surjective ψ ∧ LinearMap.ker ψ = U := by
  have e : ((Fin K → F) ⧸ U) ≃ₗ[F] Fin ω → F :=
    .ofFinrankEq _ _ (by simp only [finrank_quotient_eq_codim, codim, finrank_fin_fun]; omega)
  exact ⟨e.toLinearMap ∘ₗ U.mkQ, e.surjective.comp U.mkQ_surjective, by ext x; simp⟩

variable [Finite V] [Finite W]

theorem unif_map_onto {ψ : V →ₗ[F] W} (onto : Function.Surjective ψ) : (unif V).map ψ = unif W :=
  law_of_surjective ψ.toAddMonoidHom onto

variable (test : Submodule F X → Prop)

open Classical in
/-- The bet that the test passes after shortening at `x`. -/
def betOn (J : X →ₗ[F] V) : Bet F V where
  gain U x := (if test ((U ⊔ span F {x}).comap J) then 1 else 0) - (unif V).pr fun y => test ((U ⊔ span F {y}).comap J)
  bounded U x := by
    have := (unif V).pr_nonneg fun y => test ((U ⊔ span F {y}).comap J)
    have := (unif V).pr_le_one fun y => test ((U ⊔ span F {y}).comap J)
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  residue U x y h := by
    have le {x y : V} (h : x - y ∈ U) : U ⊔ span F {x} ≤ U ⊔ span F {y} :=
      sup_le le_sup_left <| (span_singleton_le_iff_mem _ _).2 <|
        mem_sup.2 ⟨_, h, y, mem_span_singleton_self y, sub_add_cancel x y⟩
    rw [le_antisymm (le h) (le (neg_sub x y ▸ U.neg_mem h))]
  fair U := by rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq, sub_self]

/-- How much more often the test passes if the vector that follows `b` rows is a row than if it is uniform. -/
def advantage (J : X →ₗ[F] V) (ν : Law V) (b : ℕ) : ℝ := ν.ex ((betOn test J).score ν b)

theorem score_betOn (J : X →ₗ[F] V) (ν : Law V) (b : ℕ) (x : V) :
    (betOn test J).score ν b x = (randomSpan F ν b).pr (fun U => test ((U ⊔ span F {x}).comap J)) -
      (randomSpan F ν b).ex fun U => (unif V).pr fun y => test ((U ⊔ span F {y}).comap J) :=
  Law.ex_sub ..

/-- **Nearly every row has a high score**, since the last row is only one of `b + 1`. -/
theorem pr_low_score_le (J : X →ₗ[F] V) (ν : Law V) (b : ℕ) {ε : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ advantage test J ν b) :
    ν.pr (fun x => (betOn test J).score ν b x < ε) ≤ 1 / (b + 1) / ε ^ 2 := by
  have variance : ν.variance ((betOn test J).score ν b) ≤ 1 / (b + 1) := by
    refine le_of_eq_of_le ?_ (variance_one_row_le ν (fun U => test (U.comap J)) b)
    rw [funext (score_betOn test J ν b)]
    simp only [Law.variance, Law.ex_sub, Law.ex_const, sub_sub_sub_cancel_right]
  refine ((ν.pr_mono fun x hx => ?_).trans (ν.chebyshev ((betOn test J).score ν b) hε)).trans (by gcongr)
  exact le_abs.2 (.inr (by unfold advantage at h; linarith))

/-- The advantage of a shortened code is the advantage of the original one, given that part of the pool. -/
theorem advantage_map (J : X →ₗ[F] V) (ν : Law V) (b : ℕ) {ψ : V →ₗ[F] W} (onto : Function.Surjective ψ) :
    advantage test (ψ ∘ₗ J) (ν.map ψ) b =
      ν.ex fun x => (randomSpan F ν b).ex fun U => (betOn test J).gain (LinearMap.ker ψ ⊔ U) x := by
  have same (U : Submodule F V) (x : V) :
      (U.map ψ ⊔ span F {ψ x}).comap (ψ ∘ₗ J) = (LinearMap.ker ψ ⊔ U ⊔ span F {x}).comap J := by
    rw [sup_assoc, ← relations_map, Submodule.map_sup, map_span, Set.image_singleton]
  simp only [advantage, Bet.score, randomSpan_map, Law.ex_map, betOn, ← unif_map_onto onto, Law.pr_map, same]
  exact Law.ex_congr _ fun x => Law.ex_congr _ fun U => by rw [same]

theorem advantage_equiv (J : X →ₗ[F] V) (ν : Law V) (b : ℕ) (e : V ≃ₗ[F] W) :
    advantage test (e.toLinearMap ∘ₗ J) (ν.map e) b = advantage test J ν b := by
  refine (advantage_map test J ν b (ψ := e.toLinearMap) e.surjective).trans ?_
  simp only [LinearEquiv.ker, bot_sup_eq]
  rfl

/-- **The advantage survives a run.** The last term allows for rows that are linearly dependent. -/
theorem advantage_survives [Finite F] {K ω r : ℕ} {β t : ℝ} {ν : Law (Fin K → F)} (flat : Flat F β ν) (hβ : 0 ≤ β)
    (J : X →ₗ[F] Fin K → F) (hr : r ≤ ω) (hω : ω ≤ K) (ht : 0 ≤ t) :
    advantage test J ν (K - r) ≤
      t + runPr ν ω (fun ψ => t ≤ advantage test (ψ ∘ₗ J) (ν.map ψ) (ω - r)) + 2 * (2⁻¹ ^ ω + K * β) := by
  let given (u : Fin (K - ω) → Fin K → F) : ℝ :=
    ν.ex fun x => (randomSpan F ν (ω - r)).ex fun U => (betOn test J).gain (rowSpan F u ⊔ U) x
  have martingale : advantage test J ν (K - r) = (ν.iid (Fin (K - ω))).ex given := by
    rw [show K - r = K - ω + (ω - r) by omega, Law.ex_comm]
    exact ν.ex_congr fun x => by rw [Bet.score, randomSpan_add]; rfl
  have markov : (ν.iid (Fin (K - ω))).ex given ≤ t + (ν.iid (Fin (K - ω))).pr (t ≤ given ·) :=
    Law.ex_le_add_pr _ ht (fun u => Law.ex_le_const _ fun x => Law.ex_le_const _ fun U => (abs_le.1 (Bet.bounded ..)).2)
      fun u h => (not_le.1 h).le
  have dependent := flat.pr_dependent_le (ι := Fin (K - ω)) hβ ⊥ (room := ω) (by simp [codim]; omega)
  have rows : (Fintype.card (Fin (K - ω)) : ℝ) * β ≤ K * β := by gcongr; simp
  refine le_trans (b := t + (runPr ν ω (fun ψ => t ≤ advantage test (ψ ∘ₗ J) (ν.map ψ) (ω - r)) +
    2 * (2⁻¹ ^ ω + Fintype.card (Fin (K - ω)) * β))) ?_ (by linarith)
  refine (martingale.trans_le markov).trans (add_le_add le_rfl ((Law.pr_le_add _ ?_).trans (add_le_add le_rfl dependent)))
  refine fun u high => or_iff_not_imp_right.2 fun independent => ?_
  rw [not_not, bot_sup_eq, finrank_bot, Fintype.card_fin] at independent
  obtain ⟨ψ, onto, ker⟩ := exists_onto_ker_eq (ω := ω) (rowSpan F u) (by omega)
  refine ⟨ψ, onto, fun i => ker.ge (subset_span ⟨i, rfl⟩), ?_⟩
  dsimp only
  rwa [advantage_map test J ν _ onto, ker]

end RandomShortening
