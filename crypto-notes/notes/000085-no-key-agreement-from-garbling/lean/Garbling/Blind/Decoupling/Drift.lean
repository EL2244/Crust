import Garbling.Blind.Decoupling.Shrinking
import Garbling.Blind.Decoupling.Cleanup

/-!
# The potentials after a decoupling step (Lemma A.21)

One bound serves for both potentials. For `Φ` the targets are the sets of light queries that a fresh view holds. For `Ψ`
they are the heavy queries one at a time: a fresh view holds each of them with probability `ε`, and at most `n` of them
in all.
-/

noncomputable section
namespace Garbling.Blind.State
open Classical Crowd

variable {σ : Setting} {S : State σ} {P : Seating} {ε ε₁ ε₂ ρ : ℝ} {p : Party} {bad : Party → View σ → Prop}

/-- Aborts only lower `ψ`. -/
theorem ex_ψ_abortIf_le (d : ℕ) (X : Query → Prop) :
    (((S.abortIf bad).sample d).ex fun Y => S.board.ψ Y X) ≤ (S.sample d).ex fun Y => S.board.ψ Y X := by
  refine (congrArg (·.ex fun Y => S.board.ψ Y X)
    (Law.pi_map (fun i : Party × Fin d => S.law i.1) fun i => View.abortIf (bad i.1))).trans_le ?_
  refine (S.sample d).ex_mono fun Y => min_le_min le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Law.pr_mono _ fun H ⟨q, mem, hq⟩ => ⟨q, ?_, hq⟩)
  have kept {b : View σ → Prop} {w : View σ} (alive : (w.abortIf b).alive) : w.abortIf b = w := by
    unfold View.abortIf at alive ⊢
    split_ifs at alive ⊢
    exacts [alive.elim, rfl]
  have compatible : S.board.Compatible
      (Party.alice.pair ((Y (.alice, i)).abortIf (bad .alice)) ((Y (.bob, j)).abortIf (bad .bob))) :=
    by_contra fun h => by simp [Board.future, h] at mem
  simpa only [kept (compatible.alive .alice), kept (w := Y (.bob, j)) (compatible.alive .bob)] using mem

variable (S P ε p) in
/-- The conclusion of `Transfer`, with the bound `b`: after the learning, `ψ` has total at most `b` on any targets that
can be placed inside what a fresh view of the party `p` holds. -/
def Counted (b : ℝ) : Prop := ∀ L : (S.crowd P).Record → Targets ε,
  (∀ r : (S.crowd P).Run, (L r.final).Dominated (r.final.posterior p) S.board.Carries) →
    ((S.crowd P).runs.ex fun r =>
      r.final.resample.ex fun Y => (L r.final).total (newHits (S.newFuture P) r.final Y)) ≤ b

/-- The bound survives the aborts. -/
theorem Counted.ex_total_le {b : ℝ} (counted : S.Counted P ε p b) (L : State σ → Targets ε)
    (dominated : ∀ r : (S.crowd P).Run, let S' := (S.learn P r.final).cleanup P.threshold ε₂ ρ
      (L S').Dominated (S'.law p) S'.board.Carries) :
    ((S.decoupled P ε₂ ρ).ex fun S' => (L S').total fun X => (S'.sample P.d).ex fun Y => S'.board.ψ Y X) ≤ b := by
  refine le_trans ((S.crowd P).runs.ex_mono fun r => ?_) (counted (fun R => L ((S.learn P R).cleanup P.threshold ε₂ ρ))
    fun r f nonneg mono => (dominated r f nonneg mono).trans ?_)
  · rw [← Targets.total_ex]
    refine Targets.total_mono _ fun X => (ex_ψ_abortIf_le (S := S.learn P _) P.d X).trans (Law.ex_mono _ fun Y => ?_)
    simp only [newHits, newRun, newFuture, Board.future_overlay, Fintype.sum_prod_type]
    exact le_rfl
  · exact (r.final.posterior p).ex_mono fun w => mono fun q h => ⟨(Board.holds_abortIf.1 h.1).2.of_publish, h.2⟩

/-! ## The potential `Φ` -/

/-- The sets of light queries that the views of the party `p` hold, each weighted by the probability of its view. -/
def lightTargets (nonneg : 0 ≤ ε) (p : Party) (S : State σ) : Targets ε where
  ι := View σ
  index := (S.law p).support
  weight := (S.law p).mass
  set := S.lightlyHeld ε
  nonneg := Law.mass_nonneg _
  light q := by
    rw [← Law.ex_eq_sum_support, ex_indicator]
    by_cases light : S.weight p q ≤ ε
    · exact (Law.pr_mono _ fun _ => And.left).trans light
    · exact (Law.pr_eq_zero _ fun _ h => light (h.2.2 p)).trans_le nonneg

/-- **The first half of Lemma A.21.** -/
theorem ex_Φ_le {b : Party → ℝ} (nonneg : 0 ≤ ε) (counted : ∀ p, S.Counted P ε p (b p)) :
    (S.decoupled P ε₂ ρ).ex (·.Φ P.d ε) ≤ ∑ p, b p := by
  simp only [Φ, Law.ex_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have total (S' : State σ) (f) : (lightTargets nonneg p S').total f = (S'.law p).ex fun w => f (S'.lightlyHeld ε w) :=
    (Law.ex_eq_sum_support _ _).symm
  simpa only [total] using (counted p).ex_total_le (ε₂ := ε₂) (ρ := ρ) (lightTargets nonneg p) fun r f _ mono =>
    (total _ f).trans_le (Law.ex_mono _ fun w => mono fun q h => ⟨h.1, h.2.1⟩)

/-! ## The potential `Ψ` -/

/-- The queries that are heavy for the party `p`, one at a time, each with the weight `ε / n`. -/
abbrev heavyTargets (pos : 0 < ε) (n_pos : 0 < σ.n) (p : Party) (S : State σ) : Targets ε where
  ι := Query
  index := (S.heavy ε).filter (ε < S.weight p ·)
  weight _ := ε / σ.n
  set q q' := q' = q
  nonneg _ := div_nonneg pos.le σ.n.cast_nonneg
  light q := by
    simp only [indicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs
    exacts [div_le_self pos.le (mod_cast n_pos), pos.le]

/-- A view of a decoupled state holds at most `n` heavy queries (Lemma A.7(c)). -/
theorem Decoupled.card_heavy_le {W : Finset GarbledPair} (h : S.Decoupled W ε₁ ε₂) (proper : S.Proper)
    (le₁ : ε₁ ≤ ε) (le₂ : ε₂ ≤ ε) {w : View σ} (mem : w ∈ (S.law p).support) :
    ((S.heavy ε).filter (S.board.Holds w)).card ≤ σ.n := by
  refine le_trans ((Finset.card_le_card fun q hq => ?_).trans (Finset.card_image_le (f := Query.eval)))
    ((proper.views p w mem).card_held_le (W := W.filter (.eval · ∉ S.board.deferred)) ?_
      fun e he => (Finset.mem_filter.1 he).2)
  · simp only [heavy, Finset.mem_filter] at hq
    obtain ⟨⟨-, deferred, p', lt⟩, holds⟩ := hq
    obtain ⟨e, rfl⟩ : ∃ e, q = .eval e := by_contra fun none =>
      ((h.plain p' q deferred fun e eq => absurd ⟨e, eq⟩ none).trans le₁).not_gt lt
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨by_contra fun out => ((h.rest p' e out deferred).trans le₂).not_gt lt, deferred⟩, holds⟩)
  · rintro ⟨z, e, he, e', he', rest⟩
    exact h.once p w mem ⟨z, e, (Finset.mem_filter.1 he).1, e',
      Finset.mem_union.2 ((Finset.mem_union.1 he').imp_left fun h => (Finset.mem_filter.1 h).1), rest⟩

/-- A view holds each of these queries with probability `ε`. If it never holds more than `n` of them, then it has room
for them all. -/
theorem heavyTargets_dominated (pos : 0 < ε) (n_pos : 0 < σ.n)
    (few : ∀ w ∈ (S.law p).support, ((S.heavy ε).filter (S.board.Holds w)).card ≤ σ.n) :
    (heavyTargets pos n_pos p S).Dominated (S.law p) S.board.Carries := by
  intro f nonneg mono
  let V := (S.heavy ε).filter (ε < S.weight p ·)
  have each (q) (mem : q ∈ V) :
      ε / σ.n * f (· = q) ≤ (S.law p).ex fun w => if S.board.Holds w q then f (S.board.Carries w) / σ.n else 0 := by
    obtain ⟨heavy, lt⟩ := Finset.mem_filter.1 mem
    calc _ = ε * (f (· = q) / σ.n) := by ring
      _ ≤ S.weight p q * (f (· = q) / σ.n) := mul_le_mul_of_nonneg_right lt.le (div_nonneg (nonneg _) σ.n.cast_nonneg)
      _ = (S.law p).ex fun w => indicator (S.board.Holds w q) * (f (· = q) / σ.n) := by rw [Law.ex_mul_const]; rfl
      _ ≤ _ := Law.ex_mono _ fun w => by
        split_ifs with holds
        · rw [indicator_pos holds, one_mul]
          exact div_le_div_of_nonneg_right (mono fun q' e => e ▸ ⟨holds, (Finset.mem_filter.1 heavy).2.1⟩)
            σ.n.cast_nonneg
        · rw [indicator_neg holds, zero_mul]
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Law.ex_sum]
  refine Law.ex_mono_support _ fun w mem => ?_
  have held : (V.filter (S.board.Holds w)).card ≤ σ.n :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (few w mem)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' (Nat.cast_pos.2 n_pos)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 held) (nonneg _)

/-- Every heavy query is heavy for one of the parties. -/
theorem Ψ_le_total (pos : 0 < ε) (n_pos : 0 < σ.n) (d : ℕ) (S : State σ) :
    S.Ψ d ε * (ε / σ.n) ≤ ∑ p, (heavyTargets pos n_pos p S).total fun X => (S.sample d).ex fun Y => S.board.ψ Y X := by
  simp only [Targets.total, Finset.sum_filter]
  rw [Finset.sum_comm, Ψ, Finset.sum_mul]
  refine Finset.sum_le_sum fun q heavy => ?_
  obtain ⟨p, lt⟩ := (Finset.mem_filter.1 heavy).2.2
  have : 0 ≤ ε / σ.n * (S.sample d).ex fun Y => S.board.ψ Y (· = q) := mul_nonneg (div_nonneg pos.le σ.n.cast_nonneg)
    (Law.ex_nonneg _ _ fun Y => le_min zero_le_one (Finset.sum_nonneg fun _ _ => sum_pr_nonneg _ _))
  rw [Party.sum_eq p, ite_eq_left lt]
  split_ifs <;> linarith

/-- **The second half of Lemma A.21.** -/
theorem ex_Ψ_le {b : Party → ℝ} (proper : S.Proper) (pos : 0 < ε) (n_pos : 0 < σ.n) (le₁ : P.threshold ≤ ε₂)
    (le₂ : ε₂ ≤ ε) (counted : ∀ p, S.Counted P ε p (b p)) :
    (S.decoupled P ε₂ ρ).ex (·.Ψ P.d ε) ≤ σ.n / ε * ∑ p, b p := by
  have each (p : Party) := (counted p).ex_total_le (ε₂ := ε₂) (ρ := ρ) (heavyTargets pos n_pos p) fun r =>
    have learned := proper.learn (P := P) ((S.crowd P).time r.1) r.2
    heavyTargets_dominated pos n_pos fun _ =>
      (learned.decoupled P.threshold_pos.le le₁).card_heavy_le (learned.abortIf _) (le₁.trans le₂) le₂
  rw [← inv_div, inv_mul_eq_div, le_div_iff₀ (div_pos pos (Nat.cast_pos.2 n_pos)), ← Law.ex_mul_const]
  refine (Law.ex_mono _ (Ψ_le_total pos n_pos P.d)).trans ?_
  rw [Law.ex_sum]
  exact Finset.sum_le_sum fun p _ => each p

end Garbling.Blind.State
