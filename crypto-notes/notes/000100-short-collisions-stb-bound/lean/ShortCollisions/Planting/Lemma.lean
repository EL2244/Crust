import ShortCollisions.Planting.Selector
import ShortCollisions.Planting.Critical
import ShortCollisions.Runs.Subsets

/-!
# From a collision finder to a selector

Each time gets a target with probability `1 / (4 B)`. If the run reaches a critical vertex, then with probability `1 / (8 B)` that
vertex is the only target in its output (`pr_planted_ge`), and then the selector points to it (`pr_planted_le`). The selection lemma
says how rarely that can happen.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype Planting

variable {Ω Q R V I Item : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
  {M : Model Ω Q R V} {S T B : ℕ} {L : ℝ}

namespace Guide
variable {E : Exploration M I} (guide : Guide E Item) (finder : Finder Q R V T B) (critical : Ω → V → List R → V → Prop)

/-- The hint: the notes on the salt and on the answers that are not targets. -/
def hint (a : V) (u : Fin T → R) (F : Ω) (x : V × Item) : Prop := (x.1 = a ∨ ∃ t, x.1 = M.vertex (u t)) ∧ guide.notes F x.1 x.2

/-- The queries that a hint shows to be safe. -/
def read (τ : V × Item → Prop) (v : V) : Q → Prop := guide.Safe v fun i => τ (v, i)

/-- The output reaches a critical vertex at time `t`. -/
def Hits (F : Ω) (a : V) (t : ℕ) : Prop := guide.Follows finder F a t ∧
  critical F a ((finder.run a).view (M.answer F) t) (M.vertex (M.answer F ((finder.run a).query (M.answer F) t)))

/-- It does so at a time in `J`, and no other time in `J` is in the output. -/
def Planted (a : V) (J : Finset (Fin T)) (F : Ω) : Prop := ∃ t ∈ J, guide.Hits finder critical F a t ∧
  ∀ s ∈ J, InOutput M (finder.run a) ((finder.run a).view (M.answer F) T) s → s = t

/-- The selector points to a target that is critical for the simulated view. -/
def Selects (a : V) (J : Finset (Fin T)) (u : Fin T → R) (F : Ω) (y : J → R) : Prop :=
  ∃ i : J, (selector M (finder.run a) a J (guide.read (guide.hint a u F)) u y).result (M.answer F) T = some i ∧
    critical F a ((finder.run a).simulate (script M (finder.run a) a J (guide.read (guide.hint a u F)) u y) (M.answer F) i)
      (M.vertex (y i))

variable {guide finder critical} {F : Ω} {a : V} {t : ℕ}

theorem Follows.inOutput (h : guide.Follows finder F a t) :
    ∃ lt : t < T, InOutput M (finder.run a) ((finder.run a).view (M.answer F) T) ⟨t, lt⟩ := by
  cases h with
  | salt lt new mem => exact ⟨lt, inOutput_view.2 ⟨new, mem⟩⟩
  | step _ _ lt new mem => exact ⟨lt, inOutput_view.2 ⟨new, mem⟩⟩

/-- The simulation follows a walk up to its first target. -/
theorem Follows.programmed (h : guide.Follows finder F a t) {J : Finset (Fin T)}
    (first : ∀ s ∈ J, guide.Follows finder F a s → t ≤ s) :
    Programmed M (finder.run a) a J (fun v => guide.Safe v (guide.notes F v)) ((finder.run a).view (M.answer F) t) := by
  induction h with
  | salt _ _ _ safe => exact ⟨a, Active.later (s := 0) rfl (Nat.zero_le _), safe⟩
  | step earlier lt _ _ _ vertex safe ih =>
    refine ⟨_, Active.later (active_succ.2 (.inr ⟨vertex, fun j hj e => ?_, (inOutput_view.1 earlier.inOutput.2).1,
      ih fun j hj h => lt.le.trans (first j hj h)⟩)) lt, safe⟩
    have := first j hj (e ▸ earlier)
    omega

/-- **The walks are short**, so a random `J` often meets them only at the critical time. -/
theorem pr_planted_ge (hB : 1 ≤ B) (h : guide.Hits finder critical F a t) :
    1 / (4 * B) / 2 ≤ (randomSubset (Fin T) (1 / (4 * B))).pr (guide.Planted finder critical a · F) := by
  classical
  have hB' : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hB
  have few : count (InOutput M (finder.run a) ((finder.run a).view (M.answer F) T) (T := T)) ≤ 2 * B := by
    -- The times in the output ask distinct queries.
    rw [count_eq_card]
    norm_cast
    refine (Finset.card_le_card_of_injOn (fun s : Fin T => (finder.run a).query (M.answer F) s) ?_ ?_).trans
      ((List.toFinset_card_le _).trans (finder.short a (M.answer F)))
    · exact fun s hs => List.mem_toFinset.2 (inOutput_view.1 (Finset.mem_filter.1 hs).2).2
    · intro s hs s' hs' same
      have new := (inOutput_view.1 (Finset.mem_filter.1 hs).2).1
      have new' := (inOutput_view.1 (Finset.mem_filter.1 hs').2).1
      exact le_antisymm (not_lt.1 fun lt => new s' lt (.inl same)) (not_lt.1 fun lt => new' s lt (.inl same.symm))
  refine (pr_isolates (by positivity) ((div_le_one (by positivity)).2 (by linarith)) ⟨t, h.1.inOutput.1⟩
    ((mul_le_mul_of_nonneg_left few (by positivity)).trans (le_of_eq (by field_simp; norm_num)))).trans
    (Law.pr_mono _ fun J hJ => ⟨_, hJ.1, h, hJ.2⟩)

/-- **The selector wins whenever the simulated run does.** -/
theorem pr_planted_le [Fintype I] (hT : 1 ≤ T) (room : 2 * (T * (M.excluded * (card I + T))) ≤ card R)
    (known : E.Determines critical) (a : V) (J : Finset (Fin T)) (F₀ : Ω) :
    (E.given F₀).pr (guide.Planted finder critical a J) ≤
      2 * (E.given F₀).ex fun F => (unif (Fin T → R)).ex fun u => (unif (J → R)).pr (guide.Selects finder critical a J u F) := by
  classical
  -- Compare the real run with the simulated one, view by view.
  let A := finder.run a
  refine (pr_le_of_fibres (ν := (E.given F₀).prod (unif ((Fin T → R) × (J → R)))) (fun F => A.view (M.answer F) T)
    (fun p => A.simulate (script M A a J (guide.read (guide.hint a p.2.1 p.1)) p.2.1 p.2.2) (M.answer p.1) T)
    (G := fun p => guide.Selects finder critical a J p.2.1 p.1 p.2.2) zero_le_two ?_).trans
    (by simp only [Law.pr_prod, pr_unif_prod]; exact le_rfl)
  rintro F hF ⟨t, ht, hit, only⟩
  rw [← E.determines_given F₀ F (E.mem_support_given.1 hF)]
  -- In this view the queries at the times `P` are programmed. They are safe, so none of them asks for an offline edge.
  let safe (v : V) := guide.Safe v (guide.notes F v)
  obtain ⟨P, mem⟩ : ∃ P : Finset (Fin T), ∀ s, s ∈ P ↔ M.NewAt A F s ∧ Programmed M A a J safe (A.view (M.answer F) s) :=
    ⟨Finset.univ.filter fun s : Fin T => M.NewAt A F s ∧ Programmed M A a J safe (A.view (M.answer F) s), by simp⟩
  refine (pr_view_le E A hT room F P fun s hs => ?_).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · obtain ⟨new, v, -, h⟩ := (mem s).1 hs
    exact ⟨guide.sound F v _ h, new⟩
  rw [← pr_agree_function (fun s : Fin T => M.answer F (A.query (M.answer F) s)) P, ← pr_unif_comp (law_updateFinset J), ← Law.pr_prod_and]
  refine Law.pr_mono_support _ ?_
  -- If the drawn answers and the oracle agree with the view, the simulation reproduces it, and its one target is selected.
  rintro ⟨F', u, y⟩ support ⟨passed, drawn⟩
  have same : E.Same F F' := E.mem_support_given.1 (Law.mem_support_prod.1 support).1
  have noted {v : V} (h : v = a ∨ ∃ s, v = M.vertex (u s)) : guide.read (guide.hint a u F') v = safe v := by
    simp only [read, hint, h, true_and, guide.determined F F' same, safe]
  have view {s : ℕ} (le : s ≤ T) : A.simulate (script M A a J (guide.read (guide.hint a u F')) u y) (M.answer F') s = _ :=
    simulate_script (F := F) (noted (.inl rfl)) (fun s => noted (.inr ⟨s, rfl⟩)) (fun s new h => drawn s ((mem s).2 ⟨new, h⟩))
      (fun s new h => passed s new fun hs => h ((mem s).1 hs).2) le
  have target : y ⟨t, ht⟩ = M.answer F (A.query (M.answer F) t) :=
    (dite_eq_left ht).symm.trans (drawn t ((mem t).2 ⟨(inOutput_view.1 hit.1.inOutput.2).1,
      hit.1.programmed fun s hs h => by rw [only s hs h.inOutput.2]⟩))
  refine ⟨view le_rfl, ⟨t, ht⟩, result_selector fun j => ?_, ?_⟩
  · rw [view le_rfl]
    exact ⟨fun h => Subtype.ext (only j j.2 h), fun e => e ▸ hit.1.inOutput.2⟩
  · dsimp only
    rw [view t.2.le, target, known F F' same]
    exact hit.2

/-- The hint has the notes on `T + 1` uniform vertices. -/
theorem ex_count_hint_le [Fintype Item] (guide : Guide E Item) (F : Ω) :
    ((unif V).ex fun a => (unif (Fin T → R)).ex fun u => count (guide.hint a u F)) ≤
      (T + 1) * (unif V).ex fun v => count (guide.notes F v) := by
  have one (v : V) : (count fun x : V × Item => x.1 = v ∧ guide.notes F x.1 x.2) ≤ count (guide.notes F v) :=
    count_le_of_surj (v, ·) fun x h => ⟨x.2, h.1 ▸ h.2, Prod.ext h.1 rfl⟩
  calc _ ≤ (unif V).ex fun a => (unif (Fin T → R)).ex fun u =>
          count (guide.notes F a) + ∑ t, count (guide.notes F (M.vertex (u t))) :=
        Law.ex_mono _ fun a => Law.ex_mono _ fun u =>
          (count_le_add (r := fun x => ∃ t, x.1 = M.vertex (u t) ∧ guide.notes F x.1 x.2)
            fun x h => h.1.imp (⟨·, h.2⟩) fun ⟨t, e⟩ => ⟨t, e, h.2⟩).trans
          (add_le_add (one a) ((count_le_sum fun _ h => h).trans (Finset.sum_le_sum fun t _ => one _)))
    _ = _ := by
        have each (t : Fin T) : ((unif (Fin T → R)).ex fun u => count (guide.notes F (M.vertex (u t)))) =
            (unif V).ex fun v => count (guide.notes F v) := by
          rw [unif_fun, ← M.ex_vertex]
          exact Law.ex_pi_apply (fun _ => unif R) t fun r => count (guide.notes F (M.vertex r))
        simp only [Law.ex_add, Law.ex_const, Law.ex_sum, each, Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul]
        ring

end Guide

variable [Fintype Item]

/-- **`B` tries at `S T` values.** Suppose that the notes on `T` random vertices have `n` items, and that all but `k` critical vertices
are answers. Then the output reaches a critical vertex with probability at most about `((S + n) T B + T² + T k) / N`. -/
theorem planting (hard : M.HardToSelect S T L) (hL : 1 ≤ L) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (room : 2 * (T * (M.excluded * (S * T + T))) ≤ card R) (small : card V * card Item ≤ exp L)
    (off : Offline M S T L) (finder : Finder Q R V T B) (guide : Guide off.runs Item)
    {n k : ℝ} (short : T * (off.law.ex fun F => (unif V).ex fun v => count (guide.notes F v)) ≤ n)
    {critical : Ω → V → List R → V → Prop} (known : off.runs.Determines critical) (roots : off.FewCriticalRoots critical k) :
    (off.law.ex fun F => (unif V).pr fun a => ∃ t, guide.Follows finder F a t ∧
        critical F a ((finder.run a).view (M.answer F) t) (M.vertex (M.answer F ((finder.run a).query (M.answer F) t)))) ≤
      2 ^ 70 * L ^ 5 * (((S + n) * T * B + T ^ 2) / card V) + 4 * (T * k / card V) := by
  have hB' : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hB
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  let times := randomSubset (Fin T) (1 / (4 * B))
  let size (a : V) (u : Fin T → R) : ℝ := off.law.ex fun F => count (guide.hint a u F)
  have notes_nonneg : 0 ≤ off.law.ex fun F => (unif V).ex fun v => count (guide.notes F v) :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => count_nonneg _
  have hint_short : ((unif V).ex fun a => (unif (Fin T → R)).ex (size a)) ≤ 2 * n := by
    simp only [size, Law.ex_comm _ off.law]
    refine (Law.ex_mono _ guide.ex_count_hint_le).trans ?_
    rw [Law.ex_const_mul]
    nlinarith [(Nat.one_le_cast.2 hT : (1 : ℝ) ≤ T)]
  -- With probability `1 / (8 B)`, the critical vertex is the only target in the output.
  calc _ ≤ off.law.ex fun F => (unif V).ex fun a => 8 * B * times.pr (guide.Planted finder critical a · F) :=
        Law.ex_mono _ fun F => Law.pr_le_ex _ (fun _ => mul_nonneg (by positivity) (Law.pr_nonneg _ _)) fun a ⟨t, hit⟩ =>
          le_trans (le_of_eq (by field_simp; norm_num)) (mul_le_mul_of_nonneg_left (Guide.pr_planted_ge hB hit) (by positivity))
    _ = 8 * B * (unif V).ex fun a => times.ex fun J => off.law.pr (guide.Planted finder critical a J) := by
        simp only [Law.ex_const_mul, ← ex_ind, Law.ex_comm off.law]
    -- The run cannot notice the simulation, so the selector points to a critical vertex half as often.
    _ ≤ 8 * B * (unif V).ex fun a => times.ex fun J => 2 * (unif (Fin T → R)).ex fun u =>
          off.law.ex fun F => (unif (J → R)).pr (guide.Selects finder critical a J u F) := by
        refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => Law.ex_mono _ fun J => ?_) (by positivity)
        rw [Law.ex_comm, ← off.ex_given, ← Law.ex_const_mul, ← ex_ind, ← off.ex_given]
        exact Law.ex_mono _ (Guide.pr_planted_le hT (by simpa using room) known a J)
    -- The selection lemma.
    _ ≤ 8 * B * (unif V).ex fun a => times.ex fun J => 2 * (unif (Fin T → R)).ex fun u =>
          (2 ^ 61 * L ^ 5 * T * (S + size a u + card J) + card J * k) / card V := by
        refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => Law.ex_mono _ fun J =>
          mul_le_mul_of_nonneg_left (Law.ex_mono _ fun u => ?_) zero_le_two) (by positivity)
        exact pr_selects_critical_le hard hL (by simpa using J.card_le_univ) (by simpa using small) off roots
          (fun τ => selector M (finder.run a) a J (guide.read τ) u) (guide.hint a u) a
          (fun F y i => (finder.run a).simulate (script M (finder.run a) a J (guide.read (guide.hint a u F)) u y) (M.answer F) i)
          (fun _ _ i => by simp) fun _ _ i r => simulate_update _ i r
    -- There are `T / (4 B)` targets on average. They give the birthday term.
    _ = (2 ^ 65 * L ^ 5 * T * B * (S + (unif V).ex fun a => (unif (Fin T → R)).ex (size a)) + 2 ^ 63 * L ^ 5 * T ^ 2) / card V +
          4 * (T * k / card V) := by
        have targets : (times.ex fun J => J.card) = 1 / (4 * B) * card (Fin T) :=
          ex_card (by positivity) ((div_le_one (by positivity)).2 (by linarith))
        simp only [card_coe, Law.ex_div_const, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const, targets, card_fin]
        field_simp
        ring
    _ ≤ _ := by
        have L0 : 0 ≤ L := by linarith
        have n0 : 0 ≤ n := (mul_nonneg (Nat.cast_nonneg T) notes_nonneg).trans short
        rw [← mul_div_assoc (2 ^ 70 * L ^ 5)]
        refine add_le_add (div_le_div_of_nonneg_right ?_ pos.le) le_rfl
        have e₁ := mul_le_mul_of_nonneg_left hint_short (by positivity : 0 ≤ L ^ 5 * T * B)
        have e₂ : 0 ≤ L ^ 5 * T * B * n := by positivity
        have e₃ : 0 ≤ L ^ 5 * T * B * S := by positivity
        have e₄ : 0 ≤ L ^ 5 * T ^ 2 := by positivity
        linarith

end ShortCollisions
