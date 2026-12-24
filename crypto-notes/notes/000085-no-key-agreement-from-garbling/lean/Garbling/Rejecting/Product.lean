import Garbling.Rejecting.Invariants

/-!
# Disjoint views might as well have separate tables

This is Lemma 6.2(a): given the state and that the views are disjoint, they have the law `α × β` conditioned on
disjointness. We include the entries that the acting party is about to read, which are fresh as long as the other party
does not hold them.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

/-- A mean is a sum over the values of any random variable. -/
theorem ex_eq_sum_fibers {Ω V : Type} (μ : Law Ω) (X : Ω → V) (f : Ω → V → ℝ) :
    (μ.ex fun ω => f ω (X ω)) = ∑ v ∈ μ.support.image X, μ.ex fun ω => if X ω = v then f ω v else 0 := by
  rw [← Law.ex_sum]
  exact Law.ex_congr_support _ fun ω h => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem X h)]

variable {σ : Setting} {S : State σ}

theorem eval_eq_error {H : Table} (h : H ∈ σ.table.support) (e : GarbledPair) : H (.eval e) = .error := by
  have := mem_support_tableOn.1 h (.eval e)
  split_ifs at this
  · simpa [entry] using this
  · exact this

/-- The seed is consistent with the state, and leads to the view `w`. -/
def State.Gives (S : State σ) (p : Party) (m : σ.C.Mem) (H : Table) (w : View σ) : Prop :=
  S.Consistent p (m, H) ∧ S.view p (m, H) = w

/-- Beyond what is published, a view depends only on the entries that it holds. -/
theorem State.Sound.gives (sound : S.Sound) {p : Party} {m : σ.C.Mem} {H H' : Table} {w : View σ} (h : S.Gives p m H w)
    (published : S.board.pub.TrueOf H') (evals : ∀ e, H' (.eval e) = H (.eval e))
    (held : ∀ q, S.HoldsPlain w q → H' q = H q) : S.Gives p m H' w := by
  obtain ⟨⟨fits, pub⟩, rfl⟩ := h
  have ⟨view, fits'⟩ := sound.locality p m H H' fun ⟨q, r⟩ mem => by
    refine Eq.trans ?_ (sound.agrees p (m, H) _ mem)
    by_cases plain : q.IsPlain
    · cases e : S.board.pub q with
      | none => exact held q ⟨plain, e, r, mem⟩
      | some r' => exact (published q r' plain e).trans (pub q r' plain e).symm
    · cases q <;> first | exact evals _ | simp at plain
  exact ⟨⟨fits' fits, published⟩, view⟩

/-- `φ a b H` does not depend on the entries of `H` that `b` holds. -/
def State.Ignores {β : Type} (S : State σ) (φ : View σ → View σ → Table → β) : Prop :=
  ∀ a b, DependsOn (φ a b) {q | ¬S.HoldsPlain b q}

/-- `φ`, on the event that the seed of `p` is consistent and that its view is disjoint from `b`. -/
def State.restrict (S : State σ) (p : Party) (φ : View σ → View σ → Table → ℝ) (s : σ.Seed) (b : View σ) : ℝ :=
  if S.Consistent p s ∧ Apart S.HoldsPlain (S.view p s) b then φ (S.view p s) b s.2 else 0

/-- Move the entries that the second view holds to a second table. -/
theorem State.Sound.two_tables (sound : S.Sound) {φ : View σ → View σ → Table → ℝ} (ignores : S.Ignores φ) (p : Party)
    (m m' : σ.C.Mem) (b : View σ) :
    (σ.table.ex fun H => if S.Gives p.other m' H b then S.restrict p φ (m, H) b else 0) *
        σ.table.pr S.board.pub.TrueOf =
      σ.table.ex fun H' => if S.Gives p.other m' H' b then σ.table.ex fun H => S.restrict p φ (m, H) b else 0 := by
  obtain ⟨D, mem⟩ : ∃ D : Finset Query, ∀ q, q ∈ D ↔ S.HoldsPlain b q :=
    ⟨(b.known.map Prod.fst).toFinset.filter (S.HoldsPlain b), fun q => by
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun ⟨_, _, r, h⟩ => List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩)⟩
  have evals (H H' : Table) (e) : D.piecewise H H' (.eval e) = H' (.eval e) :=
    ite_eq_right fun h => ((mem _).1 h).1 e rfl
  have published (H H' : Table) : S.board.pub.TrueOf (D.piecewise H H') ↔ S.board.pub.TrueOf H' :=
    forall₂_congr fun q r => imp_congr_right fun _ => imp_congr_right fun h => by
      rw [D.piecewise_eq_of_notMem _ _ fun hq => by simp [((mem q).1 hq).2.1] at h]
  have first (H H' : Table) : S.restrict p φ (m, D.piecewise H' H) b = S.restrict p φ (m, H) b := by
    have off (q) (h : ¬S.HoldsPlain b q) : D.piecewise H' H q = H q := ite_eq_right (mt (mem q).1 h)
    by_cases h : S.Consistent p (m, H) ∧ Apart S.HoldsPlain (S.view p (m, H)) b
    · have ⟨consistent, view⟩ := sound.gives ⟨h.1, rfl⟩ ((published H' H).2 h.1.2) (evals H' H)
        fun q hq => off q (Set.disjoint_left.1 h.2 hq)
      simp only [State.restrict, view, consistent, h, ignores _ b off]
    · refine (ite_eq_right fun h' => h ?_).trans (ite_eq_right h).symm
      have ⟨consistent, view⟩ := sound.gives (H' := H) ⟨h'.1, rfl⟩ ((published H' H).1 h'.1.2)
        (fun e => (evals H' H e).symm) fun q hq => (off q (Set.disjoint_left.1 h'.2 hq)).symm
      exact ⟨consistent, view ▸ h'.2⟩
  have second (H) (hH : H ∈ σ.table.support) (H') (hH' : H' ∈ σ.table.support) (pub : S.board.pub.TrueOf H) :
      S.Gives p.other m' (D.piecewise H H') b ↔ S.Gives p.other m' H b ∧ S.board.pub.TrueOf H' := by
    have same (e) : D.piecewise H H' (.eval e) = H (.eval e) := by rw [evals, eval_eq_error hH, eval_eq_error hH']
    have kept (q) (h : S.HoldsPlain b q) : D.piecewise H H' q = H q := ite_eq_left ((mem q).2 h)
    exact ⟨fun h => ⟨sound.gives h pub (fun e => (same e).symm) fun q hq => (kept q hq).symm, (published H H').1 h.1.2⟩,
      fun h => sound.gives h.1 ((published H H').2 h.2) same kept⟩
  have swap := ex_swap_piecewise (mode := .rejecting) (s := queriesUpTo σ.L) D fun H' H =>
    if S.Gives p.other m' H' b then S.restrict p φ (m, H) b else 0
  refine Eq.trans ?_ (swap.trans (Law.ex_congr _ fun H' => by split_ifs <;> simp))
  rw [← Law.ex_mul_const]
  refine Law.ex_congr_support _ fun H hH => ?_
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun H' hH' => ?_
  rw [first]
  by_cases pub : S.board.pub.TrueOf H
  · have := second H hH H' hH' pub
    by_cases h : S.Gives p.other m' H b <;> by_cases h' : S.board.pub.TrueOf H' <;> simp [this, h, h']
  · have : S.restrict p φ (m, H) b = 0 := ite_eq_right fun h => pub h.1.2
    simp [this]

/-- The mean of `φ` on the event that independent views are disjoint, where the first view comes with its own table. -/
def State.mean (S : State σ) (p : Party) (φ : View σ → View σ → Table → ℝ) : ℝ :=
  (S.seeds p).ex fun s => (S.law p.other).ex fun b =>
    if Apart S.HoldsPlain (S.view p s) b then φ (S.view p s) b s.2 else 0

/-- **Lemma 6.2(a)**, with the denominators cleared. -/
theorem State.Sound.product (sound : S.Sound) {φ : View σ → View σ → Table → ℝ} (ignores : S.Ignores φ) (p : Party) :
    (σ.samples.ex fun ω => if S.Consistent p.other (seedOf ω p.other) then
        S.restrict p φ (seedOf ω p) (S.view p.other (seedOf ω p.other)) else 0) * σ.table.pr S.board.pub.TrueOf =
      (σ.seedLaw p.other).pr (S.Consistent p.other) * ((σ.seedLaw p).pr (S.Consistent p) * S.mean p φ) := by
  have right : (σ.seedLaw p).pr (S.Consistent p) * S.mean p φ =
      (S.seeds p.other).ex fun s' => (σ.seedLaw p).ex fun s => S.restrict p φ s (S.view p.other s') := by
    rw [State.mean, Law.ex_comm, ← Law.ex_const_mul, State.law, Law.ex_map]
    refine Law.ex_congr _ fun s' => ?_
    rw [State.seeds, Law.pr_mul_ex_cond]
    exact Law.ex_congr _ fun s => by by_cases h : S.Consistent p s <;> simp [State.restrict, h]
  have coins (m m') : (σ.table.ex fun H => if S.Consistent p.other (m', H) then
        S.restrict p φ (m, H) (S.view p.other (m', H)) else 0) * σ.table.pr S.board.pub.TrueOf =
      σ.table.ex fun H' => if S.Consistent p.other (m', H') then
        σ.table.ex fun H => S.restrict p φ (m, H) (S.view p.other (m', H')) else 0 := by
    have fibers (f : Table → View σ → ℝ) :
        (σ.table.ex fun H => if S.Consistent p.other (m', H) then f H (S.view p.other (m', H)) else 0) =
          ∑ b ∈ σ.table.support.image fun H => S.view p.other (m', H),
            σ.table.ex fun H => if S.Gives p.other m' H b then f H b else 0 :=
      (ex_eq_sum_fibers σ.table _ fun H b => if S.Consistent p.other (m', H) then f H b else 0).trans
        (Finset.sum_congr rfl fun b _ => Law.ex_congr _ fun H => by
          by_cases h : S.view p.other (m', H) = b <;> simp [State.Gives, h])
    rw [fibers fun H b => S.restrict p φ (m, H) b, fibers fun _ b => σ.table.ex fun H => S.restrict p φ (m, H) b,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => sound.two_tables ignores p m m' b
  rw [right, State.seeds, Law.pr_mul_ex_cond, Setting.samples, Law.ex_prod', Party.ex_pi p, Law.ex_comm,
    ← Law.ex_mul_const, Setting.seedLaw, Law.ex_prod]
  refine Law.ex_congr _ fun m' => ?_
  rw [← Law.ex_mul_const]
  simp only [seedOf, Party.pair_self, Party.pair_other, coins]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun H' => by split_ifs <;> simp [Setting.seedLaw, Law.ex_prod]

/-- The views are disjoint after `t` actions. -/
def DisjointAt (ω : σ.Sample) (t : ℕ) : Prop := ∀ p, Apart (state ω t).HoldsPlain (viewAt ω t p) (viewAt ω t p.other)

theorem disjointAt_iff {ω : σ.Sample} {t : ℕ} (p : Party) :
    DisjointAt ω t ↔ Apart (state ω t).HoldsPlain (viewAt ω t p) (viewAt ω t p.other) := by
  refine ⟨fun h => h p, fun h p' => ?_⟩
  rcases p.eq_or_other p' with rfl | rfl
  · exact h
  · rwa [Party.other_other, apart_comm]

/-- A function of the state, the acting party's view, the other view and the table, just before action number `t`. -/
def atTime {β : Type} (φ : State σ → View σ → View σ → Table → β) (ω : σ.Sample) (t : ℕ) : β :=
  φ (state ω t) (viewAt ω t (state ω t).actor) (viewAt ω t (state ω t).actor.other) ω.1

/-- An inequality that holds in every state for independent views holds in the process, as long as the views are
disjoint. -/
theorem transfer {φ : State σ → View σ → View σ → Table → ℝ} (ignores : ∀ S : State σ, S.Ignores (φ S))
    (h : ∀ S : State σ, S.Sound → S.mean S.actor (φ S) ≤ 0) (t : ℕ) :
    (σ.samples.ex fun ω => if DisjointAt ω t then atTime φ ω t else 0) ≤ 0 := by
  rw [ex_eq_sum_fibers σ.samples (state · t) fun ω _ => if DisjointAt ω t then atTime φ ω t else 0]
  refine Finset.sum_nonpos fun S hS => ?_
  obtain ⟨ω₀, possible, reached⟩ := Finset.mem_image.1 hS
  have sound : S.Sound := reached ▸ sound_state ω₀ t possible
  have pos : 0 < σ.table.pr S.board.pub.TrueOf :=
    Law.pr_pos_iff.2 ⟨ω₀.1, (Law.mem_support_prod.1 possible).1, reached ▸ trueOf_state ω₀ t⟩
  have nonpos := (sound.product (ignores S) S.actor).le.trans (mul_nonpos_of_nonneg_of_nonpos (Law.pr_nonneg _ _)
    (mul_nonpos_of_nonneg_of_nonpos (Law.pr_nonneg _ _) (h S sound)))
  refine le_of_mul_le_mul_right
    (le_of_eq_of_le (congrArg (· * _) (Law.ex_congr _ fun ω => ?_)) (nonpos.trans (zero_mul _).ge)) pos
  by_cases eq : state ω t = S
  · subst eq
    simp only [State.restrict, consistent_state, disjointAt_iff (state ω t).actor, true_and, ite_true]
    rfl
  · rw [ite_eq_right eq]
    split_ifs with other
    · refine (ite_eq_right fun actor => eq ((state_eq_of_fits ω₀ t fun p => ?_).trans reached)).symm
      rw [reached]
      rcases S.actor.eq_or_other p with rfl | rfl
      exacts [actor.1.1, other.1]
    · rfl

end Garbling.Rejecting
