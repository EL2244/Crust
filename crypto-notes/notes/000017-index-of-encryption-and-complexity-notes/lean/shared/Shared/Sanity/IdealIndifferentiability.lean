import Shared.Cryptography.Ideal.RandomOracle
import Shared.Sanity.IdealOracles
import Shared.Sanity.IdealQueries

/-!
# Indifferentiability

This file tests `Simulator` and `Indifferentiable`. Coins do not help the distinguisher, the simulator can toss its coins in
advance, and the bound on the simulator depends only on the queries that it receives. Domain separation passes. Plain chaining
of a compression function, a primitive that gives away the table and a primitive that inverts all fail, unless the simulator
asks very many queries. If it may read the whole ideal function, then statistical closeness suffices.
-/

noncomputable section
namespace Cryptography.Sanity.IdealIndifferentiability
open QueryAlg IdealQueries IdealOracles

variable {Q R X Y α : Type} {n q qS : ℕ} {ε : ℝ}
  {C : (Q → R) → X → Y} {primitive : Law (Q → R)} {ideal : Law (X → Y)}

/-! ## Distinguishers and simulators -/

/-- Coins do not help the distinguisher: the one simulator serves randomized distinguishers too. -/
theorem indifferentiable_randomized (h : Indifferentiable C primitive ideal q qS ε) :
    ∃ S : Simulator Q R X Y, ∀ D : Law (QueryAlg (X ⊕ Q) (Y ⊕ R) Bool), (∀ A ∈ D.support, A.AtMost q) →
      |(D.ex fun A => primitive.pr fun p => A.run (Sum.map (C p) p) = true) -
        D.ex fun A => ideal.ex fun f => S.init.pr fun s => S.run f A s = true| ≤ ε :=
  h.imp fun _ h D hD => by
    rw [← Law.ex_sub]
    exact (D.abs_ex_le _).trans (D.ex_le_const_support fun A hA => (h A (hD A hA)).2)

/-- At most `n` queries are asked as long as each answer comes from the side that was queried. -/
def AtMostTyped : QueryAlg (X ⊕ Q) (Y ⊕ R) α → ℕ → Prop
  | ret _, _ => True
  | ask _ _, 0 => False
  | ask (.inl _) k, n + 1 => ∀ y, AtMostTyped (k (.inl y)) n
  | ask (.inr _) k, n + 1 => ∀ r, AtMostTyped (k (.inr r)) n

/-- The simulator also serves distinguishers that keep to `q` queries only on answers from the side that was queried. -/
theorem indifferentiable_typed (h : Indifferentiable C primitive ideal q qS ε) :
    ∃ S : Simulator Q R X Y, ∀ D, AtMostTyped D q → S.advantage C primitive ideal D ≤ ε :=
  h.imp fun S h D hD => by
    have same (D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool) (n) (hD : AtMostTyped D n) :
        (∀ f p, (D.cutOff (fun _ => 1) true n).run (Sum.map f p) = D.run (Sum.map f p)) ∧
          ∀ f s, S.run f (D.cutOff (fun _ => 1) true n) s = S.run f D s := by
      induction D generalizing n with
      | ret a => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | ask x k ih =>
        cases n with
        | zero => cases x <;> exact hD.elim
        | succ n => cases x <;> simp [cutOff, Simulator.run, ih _ n (hD _)]
    simpa only [Simulator.advantage, (same D q hD).1, (same D q hD).2] using (h _ (atMost_cutOff true D q)).2

/-- The bound on the simulator's queries holds whenever it receives at most `q` queries, however often the distinguisher asks
the ideal function. -/
theorem queries_le_of_costsAtMost {S : Simulator Q R X Y} {f : X → Y} {s : S.State}
    (h : ∀ D : QueryAlg (X ⊕ Q) (Y ⊕ R) α, D.AtMost q → S.queries f D s ≤ qS) {D : QueryAlg (X ⊕ Q) (Y ⊕ R) α}
    (hD : D.CostsAtMost (Sum.elim (fun _ => 0) fun _ => 1) q) : S.queries f D s ≤ qS := by
  suffices ∃ D' : QueryAlg (X ⊕ Q) (Y ⊕ R) α, D'.AtMost q ∧ ∀ s, S.queries f D' s = S.queries f D s from
    this.elim fun D' hD' => hD'.2 s ▸ h D' hD'.1
  clear h
  induction D generalizing q with
  | ret a => exact ⟨ret a, atMost_ret a, fun _ => rfl⟩
  | ask x k ih =>
    cases x with
    | inl x => exact ih _ (hD.2 (.inl (f x)))
    | inr a =>
      obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_add_of_le' hD.1
      choose D' few same using fun r => ih r (hD.2 r)
      exact ⟨ask (.inr a) D', atMost_ask_succ.2 few, fun s => by simp [Simulator.queries, same]⟩

/-- A simulator that tosses fresh coins for each query. -/
structure FreshSimulator (Q R X Y : Type) : Type 1 where
  State : Type
  init : Law State
  step : State → Q → Law (QueryAlg X Y (R × State))

/-- The distinguisher's output and the number of the simulator's queries. -/
def FreshSimulator.play (S : FreshSimulator Q R X Y) (f : X → Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → S.State → Law (α × ℕ)
  | ret a, _ => .pure (a, 0)
  | ask (.inl x) k, s => S.play f (k (.inl (f x))) s
  | ask (.inr a) k, s => (S.step s a).bind fun A =>
    (S.play f (k (.inr (A.run f).1)) (A.run f).2).map fun p => (p.1, (A.asked f).length + p.2)

/-- What to do on the next `n` queries. -/
private def Plan (Q R X Y : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Q → QueryAlg X Y (R × Plan Q R X Y n)

/-- Replace the state at each leaf by an independent sample that depends on it. -/
private def decorate [Finite Y] {σ τ : Type} (g : σ → Law τ) : QueryAlg X Y (R × σ) → Law (QueryAlg X Y (R × τ))
  | ret p => (g p.2).map fun t => ret (p.1, t)
  | ask x k => (Law.pi fun y => decorate g (k y)).map (ask x)

/-- A run sees only the sample at its own leaf. -/
private theorem decorate_map [Finite Y] {σ τ : Type} (g : σ → Law τ) (f : X → Y) (A : QueryAlg X Y (R × σ)) :
    ((decorate g A).map fun B => (B.asked f, B.run f)) = (g (A.run f).2).map fun t => (A.asked f, (A.run f).1, t) := by
  induction A with
  | ret p => rfl
  | ask x k ih =>
    exact (congrArg (·.map fun B => (x :: B.asked f, B.run f)) (Law.pi_map_apply (fun y => decorate g (k y)) (f x))).trans
      (congrArg (·.map fun p => (x :: p.1, p.2)) (ih (f x)))

/-- All the coins for `n` queries, tossed in advance. -/
private def FreshSimulator.plan [Finite Q] [Finite Y] (S : FreshSimulator Q R X Y) : (n : ℕ) → S.State → Law (Plan Q R X Y n)
  | 0, _ => .pure ()
  | n + 1, s => Law.pi fun a => (S.step s a).bind (decorate (S.plan n))

/-- A simulator that tosses fresh coins is matched exactly, for `q` queries, by one that has all its coins from the start. -/
theorem FreshSimulator.exists_simulator [Finite Q] [Finite Y] [Nonempty R] (S : FreshSimulator Q R X Y) (q : ℕ) :
    ∃ T : Simulator Q R X Y, ∀ f (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α), D.AtMost q →
      (T.init.map fun s => (T.run f D s, T.queries f D s)) = S.init.bind (S.play f D) := by
  let T : Simulator Q R X Y :=
    { State := Σ n, Plan Q R X Y n
      init := (S.init.bind (S.plan q)).map (⟨q, ·⟩)
      step
        | ⟨0, _⟩, _ => ret (Classical.arbitrary R, ⟨0, ()⟩)
        | ⟨n + 1, t⟩, a => (t a).map fun p => (p.1, ⟨n, p.2⟩) }
  have follows (f) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) (n s) (hD : D.AtMost n) :
      ((S.plan n s).map fun t => (T.run f D ⟨n, t⟩, T.queries f D ⟨n, t⟩)) = S.play f D s := by
    induction D generalizing n s with
    | ret a => exact Law.map_const _ (a, 0)
    | ask x k ih =>
      obtain _ | n := n
      · simp at hD
      have rest := atMost_ask_succ.1 hD
      cases x with
      | inl x => exact ih _ _ _ ((rest _).mono n.le_succ)
      | inr a =>
        let F (u : List X × R × Plan Q R X Y n) : α × ℕ :=
          (T.run f (k (.inr u.2.1)) ⟨n, u.2.2⟩, u.1.length + T.queries f (k (.inr u.2.1)) ⟨n, u.2.2⟩)
        refine (Law.map_congr _ (g := fun t => F ((t a).asked f, (t a).run f)) fun t => ?_).trans ?_
        · simp [Simulator.run, Simulator.queries, T, F]
        refine (congrArg (·.map fun B => F (B.asked f, B.run f))
          (Law.pi_map_apply (fun a => (S.step s a).bind (decorate (S.plan n))) a)).trans ?_
        rw [Law.bind_map]
        refine (S.step s a).bind_congr fun A => ?_
        exact (congrArg (·.map F) (decorate_map (S.plan n) f A)).trans
          (congrArg (·.map fun p => (p.1, (A.asked f).length + p.2)) (ih (.inr (A.run f).1) n (A.run f).2 (rest _)))
  exact ⟨T, fun f D hD => Law.bind_congr _ fun s => follows f D q s hD⟩

/-! ## Constructions that pass -/

/-- Domain separation: a random oracle on part of its inputs is indifferentiable from a random oracle. -/
theorem restriction_indifferentiable {Z : Type} [Finite X] [Finite Z] [Finite Y] [Nonempty Y] (q : ℕ) :
    Indifferentiable (fun p x => p (.inl x)) (randomOracle (X ⊕ Z) Y) (randomOracle X Y) q q 0 := by
  let S : Simulator (X ⊕ Z) Y X Y := ⟨Z → Y, unif _, fun g a => (a.elim query fun z => ret (g z)).map (·, g)⟩
  have run (f g) (D : QueryAlg (X ⊕ X ⊕ Z) (Y ⊕ Y) Bool) : S.run f D g = D.run (Sum.map f (Sum.elim f g)) := by
    induction D with
    | ret a => rfl
    | ask a k ih => rcases a with _ | _ | _ <;> exact ih _
  refine ⟨S, fun D hD => ⟨fun f _ g _ => ?_, ?_⟩⟩
  · simpa using S.queries_le (c := 1) (f := f) (fun g a => by cases a <;> simp [S, QueryAlg.map, query]) hD g
  · simp only [Simulator.advantage, run]
    exact (abs_eq_zero.2 (sub_eq_zero.2 ((pr_unif_equiv (Equiv.sumArrowEquivProdArrow X Z Y).symm _).symm.trans
      (pr_unif_prod _)))).le

/-- A simulator that may read the whole ideal function succeeds whenever the construction has nearly the right law. So the
notion says more than that only when `qS` is less than the number of inputs. -/
theorem indifferentiable_of_close [Fintype X] [Finite Y] (h : Close ε (primitive.map C) ideal) (q : ℕ) :
    Indifferentiable C primitive ideal q (Fintype.card X) ε := by
  obtain ⟨A, hA, reads⟩ := hasQueries_card (Q := X) (R := Y) id
  let S : Simulator Q R X Y :=
    { State := ((X → Y) → Q → R) × Option (X → Y)
      init := (Law.pi fun f => primitive.cond (C · = f)).map (·, none)
      step s a := (s.2.elim A ret).map fun f => (s.1 f a, s.1, some f) }
  have later (f t) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool) :
      S.run f D (t, some f) = D.run (Sum.map f (t f)) ∧ S.queries f D (t, some f) = 0 := by
    induction D with
    | ret a => exact ⟨rfl, rfl⟩
    | ask x k ih => cases x <;> exact ⟨(ih _).1, by simpa [Simulator.queries, S] using (ih _).2⟩
  have first (f t) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool) :
      S.run f D (t, none) = D.run (Sum.map f (t f)) ∧ S.queries f D (t, none) ≤ Fintype.card X := by
    induction D with
    | ret a => exact ⟨rfl, Nat.zero_le _⟩
    | ask x k ih =>
      cases x with
      | inl x => exact ih _
      | inr a =>
        have step : (S.step (t, none) a).run f = (t f a, t, some f) := by simp [S, reads]
        rw [Simulator.run, Simulator.queries, step, (later f t _).1, (later f t _).2]
        exact ⟨rfl, by simpa [S] using hA.length_le f⟩
  refine ⟨S, fun D _ => ⟨fun f _ s hs => ?_, ?_⟩⟩
  · obtain ⟨t, -, rfl⟩ := Law.mem_support_map.1 hs
    exact (first f t D).2
  have inner (f) : (S.init.pr fun s => S.run f D s = true) =
      (primitive.cond (C · = f)).pr fun p => D.run (Sum.map f p) = true :=
    ((Law.pi fun f => primitive.cond (C · = f)).pr_congr fun t => by rw [← (first f t D).1]).trans
      (Law.pr_pi_apply (fun f => primitive.cond (C · = f)) f fun p => D.run (Sum.map f p) = true)
  simp only [Simulator.advantage, inner]
  have real : (primitive.pr fun p => D.run (Sum.map (C p) p) = true) =
      (primitive.map C).ex fun f => (primitive.cond (C · = f)).pr fun p => D.run (Sum.map f p) = true :=
    (primitive.ex_ex_cond C fun f p => @ite _ (D.run (Sum.map f p) = true) (Classical.dec _) 1 0).symm
  exact real ▸ h.abs_ex_sub_le (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _

/-- If both parties may read everything, then indifferentiability is closeness in statistical distance. -/
theorem indifferentiable_iff_statDist_le [Fintype X] [Finite Y] [Nonempty Y]
    (hq : Fintype.card X ≤ q) (hS : Fintype.card X ≤ qS) :
    Indifferentiable C primitive ideal q qS ε ↔ statDist (primitive.map C) ideal ≤ ε :=
  ⟨fun h => (queryIndist_iff_statDist_le hq).1 h.queryIndist,
    fun h => (indifferentiable_of_close (statDist_le_iff.1 h) q).mono le_rfl hS le_rfl⟩

/-! ## Constructions that fail -/

/-- A simulator that asks nothing cannot pass a random function off as itself. With `q` queries it can (`Indifferentiable.refl`). -/
theorem simulator_must_query [Finite X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Indifferentiable id (randomOracle X Y) (randomOracle X Y) 2 0 ε) : 1 - 1 / Fintype.card Y ≤ ε := by
  classical
  obtain ⟨S, h⟩ := h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f₀⟩ : Nonempty (X → Y) := inferInstance
  obtain ⟨few, close⟩ := h (.ask (.inl x) fun y => .ask (.inr x) fun z => .ret (y.elim id id = z.elim id id)) (by simp)
  have blind f s (hs : s ∈ S.init.support) : (S.step s x).run f = (S.step s x).run f₀ := by
    have none : (S.step s x).asked f₀ = [] := by simpa [Simulator.queries] using few f₀ (mem_support_unif _) s hs
    exact run_congr (by simp [none])
  have ideal : ((randomOracle X Y).ex fun f => S.init.pr fun s => f x = ((S.step s x).run f).1) = 1 / Fintype.card Y := by
    refine (Law.ex_comm _ S.init _).trans ((Law.ex_congr_support _ fun s hs => ?_).trans (Law.ex_const _ _))
    refine (Law.pr_congr _ (F := fun f => f x = ((S.step s x).run f₀).1) fun f => by simp only [blind f s hs]).trans ?_
    rw [randomOracle, unif_fun]
    exact (Law.pr_pi_apply _ x (· = _)).trans (pr_unif_eq _)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans close)
  exact congrArg₂ (· - ·) (Law.pr_eq_one _ fun p => decide_eq_true rfl).symm
    ((Law.ex_congr _ fun f => S.init.pr_congr fun s => decide_eq_true_iff).trans ideal).symm

section
variable {M σ : Type} [Fintype M] [Nonempty M] [Finite X] [Fintype Y] [Nonempty Y]

/-- A value of a random function that was not asked for can only be guessed. -/
private theorem ex_pr_predict_le (coins : Law σ) (B : σ → QueryAlg X Y Y) (x : X) :
    ((randomOracle X Y).ex fun f => coins.pr fun s => (B s).run f = f x) ≤
      (coins.ex fun s => (randomOracle X Y).pr fun f => x ∈ (B s).asked f) + 1 / Fintype.card Y := by
  classical
  rw [← coins.ex_const (1 / Fintype.card Y), ← Law.ex_add]
  refine (Law.ex_comm _ _ _).trans_le (coins.ex_mono fun s => ?_)
  refine (Law.pr_le_add _ (G := fun f => x ∉ (B s).asked f ∧ (B s).run f = f x) fun _ _ => by tauto).trans
    (add_le_add le_rfl ((pr_update x _).trans_le (Law.ex_le_const _ fun f => ?_)))
  refine (Law.pr_mono _ fun c hc => ?_).trans_eq (pr_unif_eq ((B s).run f))
  rw [run_congr fun y hy => (Function.update_of_ne (ne_of_mem_of_not_mem hy hc.1) c f).symm, hc.2,
    Function.update_self]

omit [Finite X] in
/-- A short list of queries rarely names a uniform secret. -/
private theorem pr_named_le (name : X → M) {l : List X} (short : l.length ≤ n) :
    ((unif M).pr fun m => ∃ x ∈ l, name x = m) ≤ n / Fintype.card M := by
  classical
  refine (Law.pr_congr _ fun m => by simp [eq_comm]).trans_le (((unif M).pr_exists_mem_le_card_mul l.toFinset
    (E := fun x m => m = name x) fun x _ => (pr_unif_eq _).le).trans ?_)
  · rw [mul_one_div]
    gcongr
    exact l.toFinset_card_le.trans short

/-- Let the primitive give away the whole table of the function. Against two queries, a simulator has to read nearly all
of the ideal function. In particular it does not see which input the distinguisher has just asked about. -/
theorem table_needs_queries
    (h : Indifferentiable (fun p => p ()) (randomOracle Unit (M → Y)) (randomOracle M Y) 2 qS ε) :
    1 - qS / Fintype.card M - 1 / Fintype.card Y ≤ ε := by
  classical
  obtain ⟨S, h⟩ := h
  let D (m : M) : QueryAlg (M ⊕ Unit) (Y ⊕ (M → Y)) Bool :=
    ask (.inl m) fun a => ask (.inr ()) fun b => ret (decide (b.elim .inl (fun T => .inl (T m)) = a))
  have few (f s) (hs : s ∈ S.init.support) : ((S.step s ()).asked f).length ≤ qS :=
    (h (ask (.inr ()) fun _ => ret true) (by simp)).1 f (mem_support_unif f) s hs
  have each (m) : 1 - 1 / Fintype.card Y - ε ≤
      S.init.ex fun s => (randomOracle M Y).pr fun f => ∃ x ∈ (S.step s ()).asked f, x = m := by
    have adv := (le_abs_self _).trans (h (D m) (by simp [D])).2
    have guess := ex_pr_predict_le S.init (fun s => (S.step s ()).map fun p => p.1 m) m
    simp only [D, run_ask, run_ret, Simulator.run, Sum.map_inl, Sum.map_inr, Sum.elim_inr, decide_true, Law.pr_true,
      decide_eq_true_eq, Sum.inl.injEq] at adv
    simp only [run_map, asked_map] at guess
    simp only [exists_eq_right]
    linarith
  have := ((unif M).const_le_ex each).trans ((Law.ex_comm _ _ _).trans_le (S.init.ex_le_const_support fun s hs =>
    (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun f => pr_named_le (fun x => x) (few f s hs))))
  linarith

/-- A simulator that reads the whole table is perfect. -/
theorem table_indifferentiable (q : ℕ) :
    Indifferentiable (fun p => p ()) (randomOracle Unit (M → Y)) (randomOracle M Y) q (Fintype.card M) 0 :=
  indifferentiable_of_close (.of_eq (law_apply (K := fun _ : Unit => M → Y) ()) le_rfl) q

/-- Merkle–Damgård chaining of the compression function `p`, for messages of one or two blocks. -/
def chain (iv : Y) (p : Y × M → Y) : M ⊕ M × M → Y
  | .inl m => p (iv, m)
  | .inr m => p (p (iv, m.1), m.2)

/-- Plain chaining is not indifferentiable from a random function (Coron, Dodis, Malinaud and Puniya), unless the simulator
asks about as many queries as there are possible block values. -/
theorem chain_fails (iv : Y)
    (h : Indifferentiable (chain iv) (randomOracle (Y × M) Y) (randomOracle (M ⊕ M × M) Y) 3 qS ε) :
    1 - qS / Fintype.card M - 1 / Fintype.card Y ≤ ε := by
  classical
  obtain ⟨S, h⟩ := h
  obtain ⟨m'⟩ := ‹Nonempty M›
  let D (m : M) : QueryAlg ((M ⊕ M × M) ⊕ Y × M) (Y ⊕ Y) Bool :=
    ask (.inl (.inl m)) fun a => ask (.inr (a.elim id id, m')) fun b => ask (.inl (.inr (m, m'))) fun c =>
      ret (decide (b.elim id id = c.elim id id))
  have few (c f s) (hs : s ∈ S.init.support) : ((S.step s (c, m')).asked f).length ≤ qS :=
    (h (ask (.inr (c, m')) fun _ => ret true) (by simp)).1 f (mem_support_unif f) s hs
  have each (m) : 1 - 1 / Fintype.card Y - ε ≤ S.init.ex fun s => (randomOracle (M ⊕ M × M) Y).ex fun f =>
      (unif Y).pr fun c => ∃ x ∈ (S.step s (c, m')).asked f, x.elim id Prod.fst = m := by
    have adv := (le_abs_self _).trans (h (D m) (by simp [D])).2
    have guess := ex_pr_predict_le S.init
      (fun s => ask (.inl m) fun c => (S.step s (c, m')).map Prod.fst) (.inr (m, m'))
    simp only [D, run_ask, run_ret, Simulator.run, decide_eq_true_eq] at adv
    simp only [chain, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id, Law.pr_true] at adv
    simp only [run_ask, asked_ask, run_map, asked_map, List.mem_cons, reduceCtorEq, false_or] at guess
    refine le_trans (by linarith) (S.init.ex_mono (φ := fun s => (randomOracle (M ⊕ M × M) Y).pr fun f =>
      .inr (m, m') ∈ (S.step s (f (.inl m), m')).asked f) fun s => ?_)
    refine (pr_update (.inl m) _).trans_le (Law.ex_mono _ fun f => Law.pr_mono _ fun c hc => ?_)
    rw [Function.update_self] at hc
    exact (exists_asked_congr fun x hx => Function.update_of_ne (fun e => hx (by rw [e]; rfl)) c f).1 ⟨_, hc, rfl⟩
  have := ((unif M).const_le_ex each).trans ((Law.ex_comm _ _ _).trans_le (S.init.ex_le_const_support fun s hs =>
    (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun f => (Law.ex_comm _ _ _).trans_le
      (Law.ex_le_const _ fun c => pr_named_le (Sum.elim id Prod.fst) (few c f s hs)))))
  linarith

end

/-- A random function together with an oracle that inverts it. -/
def withInverter (X : Type) [Finite X] [Nonempty X] : Law (Bool × X → X) :=
  law fun (f : X → X) z => if z.1 then f z.2 else Function.invFun f z.2

/-- The forward direction alone is exactly a random oracle. -/
theorem withInverter_forward [Finite X] [Nonempty X] : ((withInverter X).map fun p x => p (true, x)) = randomOracle X X := rfl

/-- The forward direction is not indifferentiable from a random oracle unless the simulator asks about a constant
fraction of the domain. It does not see which point the distinguisher has evaluated, and it has to serve all points. -/
theorem withInverter_not_indifferentiable [Fintype X] [Nonempty X]
    (h : Indifferentiable (fun p x => p (true, x)) (withInverter X) (randomOracle X X) 3 qS ε) :
    1 - 2 * ((qS + 1) / Fintype.card X) ≤ ε := by
  classical
  obtain ⟨S, h⟩ := h
  let D (x : X) : QueryAlg (X ⊕ Bool × X) (X ⊕ X) Bool :=
    .ask (.inl x) fun y => .ask (.inr (false, y.elim id id)) fun z => .ask (.inl (z.elim id id)) fun w =>
      .ret (w.elim id id = y.elim id id)
  have h x := h (D x) (by simp [D])
  let accept x := (randomOracle X X).ex fun f => S.init.pr fun s => f ((S.step s (false, f x)).run f).1 = f x
  have mean : (unif X).ex accept ≤ 2 * ((qS + 1) / Fintype.card X) := by
    have swap : (unif X).ex accept = S.init.ex fun s => (unif X).ex fun x =>
        (randomOracle X X).pr fun f => f ((S.step s (false, f x)).run f).1 = f x :=
      (Law.ex_congr _ fun x => Law.ex_comm _ S.init _).trans (Law.ex_comm _ S.init _)
    refine swap.trans_le (Law.ex_le_const_support _ fun s hs => ?_)
    let A y := ((S.step s (false, y)).map Prod.fst).cutOff (fun _ => 1) y qS
    have same x f : (A (f x)).run f = ((S.step s (false, f x)).run f).1 := by
      have few := (h x).1 f (mem_support_unif _) s hs
      rw [(cutOff_of_le _ (by simpa [D, Simulator.queries] using few)).1, run_map]
    have := randomOracle_oneWay (A := A) fun y => atMost_cutOff ..
    simp only [same, Nat.card_eq_fintype_card] at this
    linarith
  obtain ⟨x, hx⟩ := (unif X).exists_le_ex accept
  have close := (h x).2
  have real : ((withInverter X).pr fun p => (D x).run (Sum.map (fun x => p (true, x)) p) = true) = 1 :=
    (unif (X → X)).pr_eq_one fun f => decide_eq_true (Function.invFun_eq (f := f) ⟨x, rfl⟩)
  have ideal : ((randomOracle X X).ex fun f => S.init.pr fun s => S.run f (D x) s = true) = accept x :=
    Law.ex_congr _ fun f => S.init.pr_congr fun s => decide_eq_true_iff
  rw [Simulator.advantage, real, ideal] at close
  linarith [(le_abs_self _).trans close]

/-- With a query for every point, the simulator inverts as well. -/
theorem withInverter_indifferentiable_by_reading_all [Fintype X] [Nonempty X] (q : ℕ) :
    Indifferentiable (fun p x => p (true, x)) (withInverter X) (randomOracle X X) q (Fintype.card X) 0 :=
  indifferentiable_of_close (.of_eq withInverter_forward le_rfl) q

end Cryptography.Sanity.IdealIndifferentiability
