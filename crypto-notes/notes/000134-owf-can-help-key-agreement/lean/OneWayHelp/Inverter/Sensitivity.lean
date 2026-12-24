import OneWayHelp.Inverter.Value

/-!
# One action hardly changes the hat

The two claims of Section 4.3 of the paper, for any rules: *the hat keeps its size*, and *the new tickets are almost
never drawn*. Both come from the optimality of the value alone, so they hold whatever the query is.
-/

noncomputable section
namespace OneWayHelp

variable {ι T Ω : Type} {R A O : ι → Type} [Fintype T]

/-- If each ticket is lost with probability at most `β`, then a concave function of the total weight loses at most a
fraction `β` on average. -/
theorem Tickets.thinning (Q : Tickets R T) (μ : Law Ω) (P : T → Prop) {lost : Ω → T → Prop} {β : ℝ}
    (rare : ∀ t, (μ.pr fun ω => lost ω t) ≤ β) {φ : ℝ → ℝ} (zero : φ 0 = 0) (nonneg : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (concave : ConcaveOn ℝ (Set.Ici 0) φ) :
    (1 - β) * φ (Q.total P) ≤ μ.ex fun ω => φ (Q.total fun t => P t ∧ ¬lost ω t) := by
  have chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : φ y * x ≤ φ x * y := by
    rcases hx.eq_or_lt with rfl | hx
    · simp [zero]
    have hy := hx.trans_le hxy
    simpa only [slope_def_field, zero, sub_zero, div_le_div_iff₀ hy hx] using
      concave.antitoneOn_slope_gt Set.self_mem_Ici ⟨hx.le, hx⟩ ⟨hy.le, hy⟩ hxy
  rcases (Q.total_nonneg P).eq_or_lt with h | pos
  · rw [← h, zero, mul_zero]
    exact μ.ex_nonneg _ fun _ => nonneg _ (Q.total_nonneg _)
  have mean : (1 - β) * Q.total P ≤ μ.ex fun ω => Q.total fun t => P t ∧ ¬lost ω t := by
    rw [Q.ex_total μ fun ω t => P t ∧ ¬lost ω t, Tickets.total, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h : P t
    · simp only [h, true_and, ite_true, Law.pr_not]
      exact mul_le_mul_of_nonneg_right (by linarith [rare t]) (Q.weight_nonneg t)
    · simp [h]
  refine le_of_mul_le_mul_right ?_ pos
  calc (1 - β) * φ (Q.total P) * Q.total P = φ (Q.total P) * ((1 - β) * Q.total P) := by ring
    _ ≤ φ (Q.total P) * μ.ex fun ω => Q.total fun t => P t ∧ ¬lost ω t :=
      mul_le_mul_of_nonneg_left mean (nonneg _ pos.le)
    _ ≤ _ := by
      rw [← μ.ex_const_mul, ← μ.ex_mul_const]
      exact μ.ex_mono fun ω => chord (Q.total_nonneg _) (Q.total_mono fun _ h => h.1)

variable [DecidableEq ι]

/-- The state in which only the records `V` of the session `σ` are available. -/
def State.only (σ : ι) (V : Set (R σ)) : State R := Function.update (fun _ => ∅) σ V

theorem State.add_apply (s : State R) (σ : ι) (V : Set (R σ)) (τ : ι) :
    State.add s σ V τ = s τ ∪ State.only σ V τ := by
  by_cases h : τ = σ
  · subst h; simp [State.add, State.only]
  · simp [State.add, State.only, h]

theorem State.subset_add (s : State R) (σ : ι) (V : Set (R σ)) (τ : ι) : s τ ⊆ State.add s σ V τ := by
  rw [State.add_apply]; exact Set.subset_union_left

theorem State.add_add (s : State R) (σ : ι) (U V : Set (R σ)) :
    State.add (State.add s σ U) σ V = State.add s σ (U ∪ V) := by
  simp [State.add, Set.union_assoc]

theorem State.mem_of_mem_only {σ τ : ι} {V : Set (R σ)} {c : ∀ τ, R τ} (h : c τ ∈ State.only σ V τ) : c σ ∈ V := by
  by_cases e : τ = σ
  · subst e; simpa [State.only] using h
  · simp [State.only, e] at h

theorem Tickets.Valid.of_add {T : Type} {Q : Tickets R T} {s : State R} {σ : ι} {V : Set (R σ)} {t : T}
    (h : Q.Valid (State.add s σ V) t) (old : Q.record t σ ∉ V) : Q.Valid s t := fun τ =>
  Or.resolve_right (State.add_apply s σ V τ ▸ h τ : Q.record t τ ∈ s τ ∪ State.only σ V τ)
    fun h => old (State.mem_of_mem_only h)

namespace Rules

/-- Whatever is available in `s`, or can be added under the rules `G`, is available in `s'` or can be added in the same
way under `G'`, except possibly for the records `V` of the session `σ`. -/
structure Within (G : Rules R A O) (s : State R) (G' : Rules R A O) (s' : State R) (σ : ι) (V : Set (R σ)) : Prop where
  price : G.price = G'.price
  state : ∀ τ, s τ ⊆ s' τ ∪ State.only σ V τ
  new : ∀ τ a o, G.new τ a o ⊆ G'.new τ a o ∪ State.only σ V τ

variable [∀ σ, Finite (O σ)] [∀ σ, Nonempty (O σ)] {G : Rules R A O} (Q : Tickets R T) {s : State R} {σ : ι} {β : ℝ}

/-! ## The hat keeps its size -/

/-- A strategy that is handed the exceptional records at the start can imitate any strategy for `G`. -/
theorem Within.value_le {G' : Rules R A O} {s' : State R} {V : Set (R σ)} (h : G.Within s G' s' σ V) :
    G.value Q s ≤ G'.value Q (State.add s' σ V) := by
  have bound : G.IsBound Q fun x => G'.value Q (State.add x σ V) := by
    refine ⟨fun x => (Real.sqrt_le_sqrt (Q.count_mono (State.subset_add x σ V))).trans ((G'.value_isBound Q).stop _),
      fun x τ a => le_trans ?_ ((G'.value_isBound Q).act _ τ a)⟩
    rw [h.price]
    refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun o => G'.value_mono Q fun ρ c hc => ?_)
      (G'.one_sub_price_pos τ).le
    simp only [State.add_apply, Set.mem_union] at hc ⊢
    by_cases e : ρ = τ
    · subst e
      have := @h.new ρ a o c
      simp only [State.only, Function.update_self, Set.mem_union] at hc this ⊢
      tauto
    · simpa [State.only, e] using hc
  refine (bound.value_le s).trans (G'.value_mono Q fun τ => ?_)
  simp only [State.add_apply]
  exact Set.union_subset (h.state τ) Set.subset_union_right

/-- Losing each record of a session with probability at most `β` costs at most a fraction `β` of the value. This is
Step 1 in the proof of Lemma 10.2. -/
theorem le_ex_value (μ : Law Ω) {G' : Ω → Rules R A O} {s' : Ω → State R} {V : Ω → Set (R σ)}
    (h : ∀ ω, G.Within s (G' ω) (s' ω) σ (V ω)) (rare : ∀ c, (μ.pr fun ω => c ∈ V ω) ≤ β) (hβ : β < 1) :
    (1 - β) * G.value Q s ≤ μ.ex fun ω => (G' ω).value Q (s' ω) := by
  have pos : 0 < 1 - β := by linarith
  let rest (x : State R) (ω : Ω) : State R := fun τ => x τ \ State.only σ (V ω) τ
  have bound : G.IsBound Q fun x => (μ.ex fun ω => (G' ω).value Q (rest x ω)) / (1 - β) := by
    constructor
    · intro x
      rw [le_div_iff₀' pos]
      refine (Q.thinning μ (Q.Valid x) (fun t => rare (Q.record t σ)) Real.sqrt_zero (fun x _ => Real.sqrt_nonneg x)
        Real.strictConcaveOn_sqrt.concaveOn).trans (μ.ex_mono fun ω => le_trans ?_ (((G' ω).value_isBound Q).stop _))
      exact Real.sqrt_le_sqrt (Q.total_mono fun t ht τ => ⟨ht.1 τ, fun h => ht.2 (State.mem_of_mem_only h)⟩)
    · intro x τ a
      rw [Law.ex_div_const, ← mul_div_assoc, Law.ex_comm, ← μ.ex_const_mul]
      refine div_le_div_of_nonneg_right (μ.ex_mono fun ω => le_trans ?_ (((G' ω).value_isBound Q).act _ τ a)) pos.le
      rw [(h ω).price]
      refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun o => (G' ω).value_mono Q fun ρ c hc => ?_)
        ((G' ω).one_sub_price_pos τ).le
      by_cases e : ρ = τ
      · subst e
        have := @(h ω).new ρ a o c
        simp only [rest, State.add, Function.update_self, Set.mem_union, Set.mem_sdiff] at hc this ⊢
        tauto
      · simpa [rest, State.add, e] using hc
  refine ((le_div_iff₀' pos).1 (bound.value_le s)).trans (μ.ex_mono fun ω => (G' ω).value_mono Q fun τ c hc => ?_)
  exact Or.resolve_right ((h ω).state τ hc.1) hc.2

/-! ## The new tickets are almost never drawn -/

variable (G) (s) (a : A σ)

/-- The records that are added by taking the action `a` `r` times. -/
def repeated : ℕ → Law (Set (R σ))
  | 0 => .pure ∅
  | r + 1 => (repeated r).bind fun U => law fun o => U ∪ G.new σ a o

theorem pr_mem_repeated (rare : ∀ c, ((unif (O σ)).pr fun o => c ∈ G.new σ a o) ≤ β) (c : R σ) (r : ℕ) :
    ((G.repeated a r).pr fun U => c ∈ U) ≤ r * β := by
  classical
  induction r with
  | zero => simp [repeated, Law.pr_pure]
  | succ r ih =>
    have step (U : Set (R σ)) : ((law fun o => U ∪ G.new σ a o).pr fun U => c ∈ U) ≤ (if c ∈ U then 1 else 0) + β := by
      have := (Law.pr_nonneg _ _).trans (rare c)
      by_cases h : c ∈ U <;> simp [pr_law, h, rare c, this]
    rw [repeated, Law.pr_bind]
    refine (Law.ex_mono _ step).trans ?_
    rw [Law.ex_add, ← Law.pr_eq, Law.ex_const]
    push_cast
    linarith

/-- Repeating the action is a strategy, so it earns no more than the value. -/
theorem ex_value_repeated {r : ℕ} (cheap : r * G.price σ ≤ 1 / 2) :
    ((G.repeated a r).ex fun U => G.value Q (State.add s σ U)) ≤ 2 * G.value Q s := by
  have earns (r : ℕ) : (1 - G.price σ) ^ r * ((G.repeated a r).ex fun U => G.value Q (State.add s σ U)) ≤
      G.value Q s := by
    induction r with
    | zero => simp [repeated, State.add]
    | succ r ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc, repeated, Law.ex_bind, ← Law.ex_const_mul]
      refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun U => ?_) (pow_nonneg (G.one_sub_price_pos σ).le _)
      simpa only [ex_law, State.add_add] using (G.value_isBound Q).act (State.add s σ U) σ a
  have half : 1 / 2 ≤ (1 - G.price σ) ^ r := by
    linarith [one_add_mul_sub_le_pow (a := 1 - G.price σ) (by linarith [G.price_le σ]) r]
  linarith [earns r, mul_le_mul_of_nonneg_right half
    ((G.repeated a r).ex_nonneg _ fun U => G.value_nonneg Q (State.add s σ U))]

/-- The weight of the tickets that the action adds, capped at the size of the hat. -/
def added (o : O σ) : ℝ :=
  min (G.value Q s ^ 2) (Q.total fun t => Q.Valid (State.add s σ (G.new σ a o)) t ∧ ¬Q.Valid s t)

theorem added_nonneg (o : O σ) : 0 ≤ G.added Q s a o := le_min (sq_nonneg _) (Q.total_nonneg _)

/-- The count, capped at 65 hats. -/
def capped (U : Set (R σ)) : ℝ := min (65 * G.value Q s ^ 2) (Q.count (State.add s σ U))

/-- Each repetition adds at least half as many tickets as the first: few of its tickets have been added before, and the
cap has rarely been reached. -/
theorem capped_step (rare : ∀ c, ((unif (O σ)).pr fun o => c ∈ G.new σ a o) ≤ β) (pos : 0 < G.value Q s) {r : ℕ}
    (cheap : r * G.price σ ≤ 1 / 2) (few : r * β ≤ 1 / 4) :
    (G.repeated a r).ex (G.capped Q s) + (unif (O σ)).ex (G.added Q s a) / 2 ≤
      (G.repeated a (r + 1)).ex (G.capped Q s) := by
  set g := G.value Q s with hg
  let fresh (U : Set (R σ)) (o : O σ) : ℝ :=
    Q.total fun t => (Q.Valid (State.add s σ (G.new σ a o)) t ∧ ¬Q.Valid s t) ∧ ¬Q.record t σ ∈ U
  have grows (U : Set (R σ)) (o : O σ) :
      Q.count (State.add s σ U) + fresh U o ≤ Q.count (State.add s σ (U ∪ G.new σ a o)) := by
    have mono {V W : Set (R σ)} {t : T} (h : Q.Valid (State.add s σ V) t) : Q.Valid (State.add s σ (V ∪ W)) t :=
      fun τ => State.add_add s σ V W ▸ State.subset_add _ σ W τ (h τ)
    refine le_trans ?_ (Q.total_split _ (Q.Valid (State.add s σ U))).ge
    exact add_le_add (Q.total_mono fun t h => ⟨mono h, h⟩)
      (Q.total_mono fun t h => ⟨Set.union_comm _ U ▸ mono h.1.1, fun h' => h.1.2 (h'.of_add h.2)⟩)
  have pointwise (U : Set (R σ)) (o : O σ) : G.capped Q s U + (min (g ^ 2) (fresh U o) -
      G.added Q s a o * (G.value Q (State.add s σ U) / (8 * g))) ≤ G.capped Q s (U ∪ G.new σ a o) := by
    have h1 := grows U o
    have h2 : 0 ≤ fresh U o := Q.total_nonneg _
    have h3 : min (g ^ 2) (fresh U o) ≤ G.added Q s a o := min_le_min le_rfl (Q.total_mono fun _ h => h.1)
    have h4 : G.capped Q s U ≤ 65 * g ^ 2 := min_le_left ..
    have h5 : G.capped Q s U ≤ Q.count (State.add s σ U) := min_le_right ..
    have v0 := G.value_nonneg Q (State.add s σ U)
    have h6 := mul_nonneg (G.added_nonneg Q s a o) (div_nonneg v0 (by positivity : 0 ≤ 8 * g))
    refine le_min ?_ (by linarith [min_le_right (g ^ 2) (fresh U o)])
    rcases le_total (G.value Q (State.add s σ U)) (8 * g) with h | h
    · have := (G.count_le_value_sq Q _).trans (pow_le_pow_left₀ v0 h 2)
      nlinarith [min_le_left (g ^ 2) (fresh U o)]
    · have := le_mul_of_one_le_right (G.added_nonneg Q s a o) ((one_le_div (by positivity)).2 h)
      linarith
  simp only [repeated, Law.ex_bind, ex_law]
  refine le_trans ?_ (Law.ex_mono _ fun U => Law.ex_mono _ (pointwise U))
  rw [Law.ex_comm, ← Law.ex_div_const, ← (unif (O σ)).ex_const ((G.repeated a r).ex (G.capped Q s)), ← Law.ex_add]
  refine Law.ex_mono _ fun o => ?_
  rw [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_div_const]
  have thin : (1 - 1 / 4) * G.added Q s a o ≤ (G.repeated a r).ex fun U => min (g ^ 2) (fresh U o) :=
    Q.thinning (G.repeated a r) _ (fun t => (G.pr_mem_repeated a rare (Q.record t σ) r).trans few)
      (φ := min (g ^ 2)) (min_eq_right (sq_nonneg g)) (fun x hx => le_min (sq_nonneg g) hx)
      ((concaveOn_const (g ^ 2) (convex_Ici 0)).inf (concaveOn_id (convex_Ici 0)))
  have cap : ((G.repeated a r).ex fun U => G.value Q (State.add s σ U)) / (8 * g) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [G.ex_value_repeated Q s a cheap]
  linarith [mul_le_mul_of_nonneg_left cap (G.added_nonneg Q s a o)]

/-- If the action added a fraction of the hat much larger than its price, then repeating it would earn more than the
value. This is Step 2 in the proof of Lemma 10.2. -/
theorem ex_added_le (rare : ∀ c, ((unif (O σ)).pr fun o => c ∈ G.new σ a o) ≤ β) (hβ : 0 ≤ β) (pos : 0 < G.value Q s)
    {r : ℕ} (cheap : r * G.price σ ≤ 1 / 2) (few : r * β ≤ 1 / 4) :
    r * (unif (O σ)).ex (G.added Q s a) ≤ 36 * G.value Q s ^ 2 := by
  have lower : r * (unif (O σ)).ex (G.added Q s a) / 2 ≤ (G.repeated a r).ex (G.capped Q s) := by
    induction r with
    | zero => simpa using Law.ex_nonneg _ (G.capped Q s) fun _ => le_min (by positivity) (Q.count_nonneg _)
    | succ r ih =>
      push_cast at cheap few ⊢
      have cheap' : r * G.price σ ≤ 1 / 2 := by linarith [G.price_pos σ]
      have few' : r * β ≤ 1 / 4 := by linarith
      linarith [ih cheap' few', G.capped_step Q s a rare pos cheap' few']
  have upper : (G.repeated a r).ex (G.capped Q s) ≤
      9 * G.value Q s * (G.repeated a r).ex fun U => G.value Q (State.add s σ U) := by
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun U => ?_
    rcases le_total (G.value Q (State.add s σ U)) (9 * G.value Q s) with h | h
    · exact (min_le_right ..).trans
        ((G.count_le_value_sq Q _).trans (by nlinarith [G.value_nonneg Q (State.add s σ U)]))
    · exact (min_le_left ..).trans (by nlinarith)
  nlinarith [G.ex_value_repeated Q s a cheap]

end Rules
end OneWayHelp
