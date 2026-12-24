import EkexMemory.Dialogue.Play

/-!
# What a strategy achieves

Three inductions over the tree. If the dialogues show only their endings, then a run on which the parties agree hides their bit.
The probability of each verdict is a sum over the leaves. And whatever Alice decodes, a recursion from the leaves bounds the
probability that Bob keeps the wrong bit.
-/

namespace EkexMemory.Strategy
variable {D : Type} {q : ℚ} {n : ℕ} {w : Odds}

/-- The probability that Bob keeps the run with the bit `x`, if Alice has the bit `a` and decodes correctly. -/
def keeps (q : ℚ) (a x : Bool) : {n : ℕ} → Strategy n → Odds → ℚ
  | _, .discard, _ => 0
  | _, .leaf r, w => w a (.once x) * w.keep r (.once x) + w a (.often x) * w.keep r (.often x)
  | _, .node Q ask c o₁ o₀, w =>
    c.keeps q a x (w.afterClosed q Q ask) + o₁.keeps q a x (w.afterOpen q Q ask true) + o₀.keeps q a x (w.afterOpen q Q ask false)

theorem sum_play_leaf (h : w.Nonneg) (r) (talk : Fin 0 → Talk D) (a x : Bool) (ψ : Dialogues 0 D → ℝ) :
    ∑ e, w a e * ((leaf r).play q talk w e).ex (fun out => if out.2 = some x then ψ out.1 else 0) =
      (leaf r).keeps q a x w * ψ fun _ => none := by
  simp only [ex_play_leaf, ex_coin_rat (h.keep_mem r _).1 (h.keep_mem r _).2, Evidence.sum_eq, keeps]
  cases x <;> simp [Evidence.guess] <;> ring

/-- A dialogue whose other messages depend only on its topic and its ending. -/
noncomputable def showingOnlyEnding (q : ℚ) (a : Bool) (messages : Topic → Ending → Law D) : Talk D := fun Q asks =>
  (Q.endings q a asks).bind fun d => (messages Q d).map (·, d)

/-- **Agreeing runs look the same for both bits.** -/
theorem hides (hq : 0 ≤ q ∧ q ≤ 1) (S : Strategy n) (messages : Fin n → Topic → Ending → Law D) (h : w.Nonneg)
    (ψ : Dialogues n D → ℝ) : ∃ mean : ℝ, ∀ a,
      ∑ e, w a e * (S.play q (fun i => showingOnlyEnding q a (messages i)) w e).ex
        (fun out => if out.2 = some a then ψ out.1 else 0) = mean := by
  induction n generalizing w with
  | zero =>
    cases S with
    | discard => exact ⟨0, by simp⟩
    | leaf r => exact ⟨w.target r * ψ fun _ => none, fun a => by rw [sum_play_leaf h, keeps, h.balanced]⟩
  | succ n ih =>
    cases S with
    | discard => exact ⟨0, by simp⟩
    | node Q ask c o₁ o₀ =>
      choose mean same using fun d m =>
        ih (child c o₁ o₀ d) (fun i => messages i.succ) (h.after hq Q ask d) fun l => ψ (Fin.cons (some (m, d)) l)
      refine ⟨([.closed, .opened true, .opened false].map fun d => (messages 0 Q d).ex (mean d)).sum, fun a => ?_⟩
      simp only [ex_play_node]
      refine (w.sum_step hq Q ask a fun d e => (messages 0 Q d).ex fun m =>
        ((child c o₁ o₀ d).play q (fun i => showingOnlyEnding q a (messages i.succ)) (w.after q Q ask d) e).ex fun out =>
          if out.2 = some a then ψ (Fin.cons (some (m, d)) out.1) else 0).trans ?_
      refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
      simp only [← Law.ex_const_mul (messages 0 Q d), ← Law.ex_sum, same]

/-- The probability of each verdict, if the dialogues end as they do when Alice decodes correctly. -/
theorem sum_pr_verdict (hq : 0 ≤ q ∧ q ≤ 1) (S : Strategy n) {a : Bool} (talk : Fin n → Talk D)
    (ends : ∀ i Q asks, (talk i Q asks).map Prod.snd = Q.endings q a asks) (h : w.Nonneg) (x : Bool) :
    ∑ e, w a e * (S.play q talk w e).pr (·.2 = some x) = S.keeps q a x w := by
  simp only [Law.pr_eq]
  induction n generalizing w with
  | zero =>
    cases S with
    | discard => simp [keeps]
    | leaf r => exact (sum_play_leaf h r talk a x fun _ => 1).trans (mul_one _)
  | succ n ih =>
    cases S with
    | discard => simp [keeps]
    | node Q ask c o₁ o₀ =>
      have step := w.sum_step hq Q ask a fun d e =>
        ((child c o₁ o₀ d).play q (fun i => talk i.succ) (w.after q Q ask d) e).ex fun out => if out.2 = some x then 1 else 0
      have next (d) := ih (child c o₁ o₀ d) (fun i => talk i.succ) (fun i => ends i.succ) (h.after hq Q ask d)
      simp only [← ends 0, next] at step
      simp only [ex_play_node]
      exact step.trans (by simp [keeps, child, Odds.after, add_assoc])

/-! ## If Alice decodes wrongly -/

/-- What remains true of the ending whatever Alice has decoded. A forced dialogue is open. If both parties copy, the last number
is zero with probability `q`. -/
def Robust (q : ℚ) (a : Bool) (talk : Talk D) : Prop := ∀ (Q : Topic) (asks : Bool),
  ∃ zero : Law Bool, (a = Q.v → asks → zero = coin q) ∧ ∀ φ : Ending → ℝ, (talk Q asks).ex (φ ·.2) =
    Q.force a * φ (.opened asks) + (1 - Q.force a) * zero.ex fun z => φ (Dialogue.ending false asks z)

/-- One step of the recursion, from the values after a closed dialogue in which Bob did not ask or asked, and after an open one
in which he asked or did not. -/
def riskStep (q : ℚ) (a : Bool) (Q : Topic) (ask quiet learned o₁ o₀ : ℚ) : ℚ :=
  ask * (Q.force a * o₁ + (1 - Q.force a) * if a = Q.v then q * learned + (1 - q) * o₁ else max learned o₁) +
    (1 - ask) * (Q.force a * o₀ + (1 - Q.force a) * quiet)

/-- A bound on the probability that Bob keeps the run with the wrong bit, whatever Alice decodes. -/
def risk (q : ℚ) (a : Bool) : {n : ℕ} → Strategy n → Odds → Evidence → ℚ
  | _, .discard, _, _ => 0
  | _, .leaf r, w, e => if e.guess = some (!a) then w.keep r e else 0
  | _, .node Q ask c o₁ o₀, w, e =>
    riskStep q a Q (ask e).value (c.risk q a (w.afterClosed q Q ask) e) (c.risk q a (w.afterClosed q Q ask) (e.add (!Q.v)))
      (o₁.risk q a (w.afterOpen q Q ask true) e) (o₀.risk q a (w.afterOpen q Q ask false) e)

theorem Robust.ex_le {a : Bool} {talk : Talk D} (robust : Robust q a talk) (hq : 0 ≤ q ∧ q ≤ 1) (Q : Topic) (ask : Chance)
    (f : Bool → Ending → ℝ) {quiet learned o₁ o₀ : ℚ} (h₁ : f false .closed ≤ quiet) (h₂ : f false .discard ≤ quiet)
    (h₃ : f true .closed ≤ learned) (h₄ : f true (.opened true) ≤ o₁) (h₅ : f false (.opened false) ≤ o₀) :
    (coin ask.value).ex (fun asks => (talk Q asks).ex (f asks ·.2)) ≤ riskStep q a Q ask.value quiet learned o₁ o₀ := by
  have mix {p : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) {x y : ℝ} {x' y' : ℚ} (hx : x ≤ x') (hy : y ≤ y') :
      p * x + (1 - p) * y ≤ (p * x' + (1 - p) * y' : ℚ) := by
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left hx (by exact_mod_cast hp.1))
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 (by exact_mod_cast hp.2)))
  obtain ⟨z₁, accident, asked⟩ := robust Q true
  obtain ⟨z₀, -, unasked⟩ := robust Q false
  have force := And.intro (Q.force_nonneg a) (Q.force_le_one a)
  rw [ex_coin_rat ask.nonneg ask.le_one, asked, unasked]
  refine mix ⟨ask.nonneg, ask.le_one⟩ (mix force h₄ ?_) (mix force h₅ (Law.ex_le_const _ (Bool.forall_bool.2 ⟨h₂, h₁⟩)))
  split
  · rw [accident ‹_› rfl, ex_coin_rat hq.1 hq.2]
    exact mix hq h₃ h₄
  · exact Law.ex_le_const _ (Bool.forall_bool.2
      ⟨h₄.trans (Rat.cast_le.2 (le_max_right _ _)), h₃.trans (Rat.cast_le.2 (le_max_left _ _))⟩)

theorem pr_wrong_le_risk (hq : 0 ≤ q ∧ q ≤ 1) (S : Strategy n) {a : Bool} (talk : Fin n → Talk D)
    (robust : ∀ i, Robust q a (talk i)) (h : w.Nonneg) (e : Evidence) :
    (S.play q talk w e).pr (·.2 = some (!a)) ≤ S.risk q a w e := by
  induction n generalizing w e with
  | zero =>
    rw [Law.pr_eq]
    cases S with
    | discard => simp [risk]
    | leaf r =>
      rw [ex_play_leaf, ex_coin_rat (h.keep_mem r e).1 (h.keep_mem r e).2, risk]
      by_cases wrong : e.guess = some (!a) <;> simp [wrong]
  | succ n ih =>
    rw [Law.pr_eq]
    cases S with
    | discard => simp [risk]
    | node Q ask c o₁ o₀ =>
      have next (d) := ih (child c o₁ o₀ d) _ (fun i => robust i.succ) (h.after hq Q ask d)
      simp only [ex_play_node, ← Law.pr_eq]
      refine (robust 0).ex_le hq Q (ask e) (fun asks d => ((child c o₁ o₀ d).play q (fun i => talk i.succ) (w.after q Q ask d)
        (e.after Q.v asks d)).pr (·.2 = some (!a))) (next .closed _) ?_ (next .closed _) (next (.opened true) _) (next (.opened false) _)
      exact le_trans (by simp [child, Law.pr_eq]) ((Law.pr_nonneg _ _).trans (next .closed e))

end EkexMemory.Strategy
