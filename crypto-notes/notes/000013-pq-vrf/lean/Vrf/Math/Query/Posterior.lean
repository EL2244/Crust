import Vrf.Math.Query.Basic
import Common.Tools.Product
/-! # The world given a view

A program's log has a chance that depends on the world only through whether the world gives the logged answers. So,
given the log, the world has the distribution `posterior`, whatever the program. The same holds for a world that keeps
a state between calls. -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal
variable {Ω β γ : Type} {μ : PMF Ω} {E F : Ω → Prop}

/-! ## Conditioning -/
theorem possible_iff : mean μ (fun ω => ind (E ω)) ≠ 0 ↔ ∃ ω ∈ μ.support, E ω := by
  rw [ne_eq, mean_ind_eq_zero]; push Not; rfl
theorem event_ne_zero {ω : Ω} (s : ω ∈ μ.support) (e : E ω) : μ.toOuterMeasure {x | E x} ≠ 0 :=
  event_ne_zero_iff.2 ⟨ω, e, s⟩
/-- The mean given an event, scaled back by the event's chance. -/
theorem mul_mean_given' (μ : PMF Ω) (E : Ω → Prop) (φ : Ω → ℝ≥0∞) :
    mean μ (fun ω => ind (E ω)) * mean (given μ E) φ = mean μ fun ω => ind (E ω) * φ ω := by
  rw [mean_ind, mul_mean_given]; congr 1; funext ω; unfold ind; split <;> simp
theorem mem_given {ω₀ ω : Ω} (s : ω₀ ∈ μ.support) (e : E ω₀) : ω ∈ (given μ E).support ↔ ω ∈ μ.support ∧ E ω := by
  refine ⟨fun h => ⟨support_given_subset h, given_passes (event_ne_zero s e) h⟩, fun h => ?_⟩
  rw [PMF.mem_support_iff, given_apply (event_ne_zero s e), if_pos h.2]
  exact mul_ne_zero h.1 (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
/-- Two means given a possible event are equal once they are equal when scaled back. -/
theorem cancel_given {ω₀ : Ω} (s : ω₀ ∈ μ.support) (e : E ω₀) {a b : ℝ≥0∞}
    (h : mean μ (fun ω => ind (E ω)) * a = mean μ (fun ω => ind (E ω)) * b) : a = b :=
  (ENNReal.mul_right_inj (possible_iff.2 ⟨ω₀, s, e⟩) (mean_ind_ne_top _ _)).1 h
theorem cancel_given_le {ω₀ : Ω} (s : ω₀ ∈ μ.support) (e : E ω₀) {a b : ℝ≥0∞}
    (h : mean μ (fun ω => ind (E ω)) * a ≤ mean μ (fun ω => ind (E ω)) * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (possible_iff.2 ⟨ω₀, s, e⟩) (mean_ind_ne_top _ _)).1 h
theorem given_congr (h : ∀ ω ∈ μ.support, E ω ↔ F ω) : given μ E = given μ F := by
  by_cases c : ∃ ω ∈ μ.support, E ω
  · obtain ⟨ω₀, s, e⟩ := c
    refine ext_mean fun φ => cancel_given s e ?_
    rw [mul_mean_given', mean_congr μ fun ω s => by rw [propext (h ω s)], ← mul_mean_given' μ F,
      mean_congr μ (g := fun ω => ind (E ω)) fun ω s => by rw [propext (h ω s)]]
  · rw [given, given, dif_neg fun ⟨ω, e, s⟩ => c ⟨ω, s, e⟩, dif_neg fun ⟨ω, e, s⟩ => c ⟨ω, s, (h ω s).2 e⟩]
theorem given_true (h : ∀ ω ∈ μ.support, E ω) : given μ E = μ := by
  obtain ⟨ω₀, s⟩ := μ.support_nonempty
  refine ext_mean fun φ => cancel_given s (h _ s) ?_
  rw [mul_mean_given', mean_congr μ (g := fun ω => ind (E ω)) (g' := fun _ => 1) fun ω s => by simp [ind, h ω s],
    mean_const, one_mul]
  exact mean_congr μ fun ω s => by simp [ind, h ω s]
/-- Conditioning twice. -/
theorem given_given {ω₀ : Ω} (s : ω₀ ∈ μ.support) (e : E ω₀) (f : F ω₀) :
    given (given μ E) F = given μ fun ω => E ω ∧ F ω := by
  refine ext_mean fun φ => cancel_given ((mem_given s e).2 ⟨s, e⟩) f (cancel_given s e ?_)
  have i (ω) : ind (E ω) * ind (F ω) = ind (E ω ∧ F ω) := by by_cases E ω <;> by_cases F ω <;> simp [ind, *]
  rw [mul_mean_given', mul_mean_given', ← mul_assoc, mul_mean_given']
  simp only [← mul_assoc, i, mul_mean_given']
theorem given_map (μ : PMF Ω) (f : Ω → β) (E : β → Prop) : given (μ.map f) E = (given μ fun ω => E (f ω)).map f := by
  by_cases c : ∃ ω ∈ μ.support, E (f ω)
  · obtain ⟨ω₀, s, e⟩ := c
    refine ext_mean fun φ => cancel_given (E := fun ω => E (f ω)) s e ?_
    rw [mean_map, mul_mean_given', ← mean_map μ f fun b => ind (E b), mul_mean_given', mean_map]
  · have n : given μ (fun ω => E (f ω)) = μ := dif_neg fun ⟨ω, e, s⟩ => c ⟨ω, s, e⟩
    rw [n, given, dif_neg]
    rintro ⟨b, e, s⟩
    obtain ⟨ω, s', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 s
    exact c ⟨ω, s', e⟩
/-- A move that keeps `μ` and keeps the truth of `E` also keeps `μ` given `E`. -/
theorem given_bind_eq (κ : Ω → PMF Ω) (hκ : μ.bind κ = μ) (hE : ∀ ω ∈ μ.support, ∀ ω' ∈ (κ ω).support, E ω' ↔ E ω) :
    (given μ E).bind κ = given μ E := by
  by_cases c : ∃ ω ∈ μ.support, E ω
  · obtain ⟨ω₀, s, e⟩ := c
    refine ext_mean fun φ => cancel_given s e ?_
    rw [mean_bind, mul_mean_given', mul_mean_given']
    conv_rhs => rw [← hκ, mean_bind]
    refine mean_congr μ fun ω s => ?_
    rw [← mean_mul]; exact mean_congr _ fun ω' s' => by rw [propext (hE ω s ω' s')]
  · rw [given, dif_neg fun ⟨ω, e, s⟩ => c ⟨ω, s, e⟩, hκ]

/-! ## Bayes' rule -/
/-- The chance that `K ω` gives `b` depends on `ω` only through the truth of `C b ω`. -/
def Factors (μ : PMF Ω) (K : Ω → PMF β) (C : β → Ω → Prop) : Prop :=
  ∀ b, ∃ w, ∀ ω ∈ μ.support, K ω b = w * ind (C b ω)
theorem Factors.holds {K : Ω → PMF β} {C : β → Ω → Prop} (h : Factors μ K C) {ω : Ω} (s : ω ∈ μ.support) {b : β}
    (hb : b ∈ (K ω).support) : C b ω := by
  obtain ⟨w, e⟩ := h b
  by_contra c; exact hb (by simp [e ω s, ind, c])
/-- **Bayes' rule.** After the world and then `b` are drawn, the world may be drawn again given `C b`. -/
theorem Factors.again {K : Ω → PMF β} {C : β → Ω → Prop} (h : Factors μ K C) (φ : Ω → β → ℝ≥0∞) :
    mean μ (fun ω => mean (K ω) (φ ω)) = mean μ fun ω => mean (K ω) fun b => mean (given μ (C b)) fun ω' => φ ω' b := by
  refine Subgaussian.mean_again μ K (fun b => given μ (C b)) (fun b => ?_) φ
  obtain ⟨w, e⟩ := h b
  by_cases z : μ.toOuterMeasure {ω | C b ω} = 0
  · refine ⟨0, fun ω => ?_⟩
    by_cases s : ω ∈ μ.support
    · have : ¬ C b ω := fun c => event_ne_zero s c z
      simp [e ω s, ind, this]
    · simp [show μ ω = 0 by simpa using s]
  · refine ⟨w * μ.toOuterMeasure {ω | C b ω}, fun ω => ?_⟩
    rw [given_apply z, mul_assoc, mul_left_comm (μ.toOuterMeasure _), ENNReal.mul_inv_cancel z (event_ne_top _ _)]
    by_cases s : ω ∈ μ.support
    · rw [e ω s]; unfold ind; split <;> simp [mul_comm]
    · simp [show μ ω = 0 by simpa using s]
/-- The same rule as an equation between joint distributions. -/
theorem Factors.law {K : Ω → PMF β} {C : β → Ω → Prop} (h : Factors μ K C) :
    (μ.bind fun ω => (K ω).map (ω, ·)) = (μ.bind K).bind fun b => (given μ (C b)).map (·, b) :=
  ext_mean fun φ => by simp only [mean_bind, mean_map]; exact h.again fun ω b => φ (ω, b)
/-- The real world and a world drawn given `C b` may change places. -/
theorem Factors.exchange {K : Ω → PMF β} {C : β → Ω → Prop} (h : Factors μ K C) (φ : Ω → Ω → β → ℝ≥0∞) :
    mean μ (fun ω => mean (K ω) fun b => mean (given μ (C b)) fun ω' => φ ω ω' b) =
      mean μ fun ω => mean (K ω) fun b => mean (given μ (C b)) fun ω' => φ ω' ω b := by
  rw [h.again fun ω b => mean (given μ (C b)) fun ω' => φ ω ω' b,
    h.again fun ω b => mean (given μ (C b)) fun ω' => φ ω' ω b]
  congr 1; funext ω; congr 1; funext b; exact mean_comm _ _ _
theorem factors_pure (μ : PMF Ω) (X : Ω → β) : Factors μ (fun ω => .pure (X ω)) fun b ω => X ω = b := fun b =>
  ⟨1, fun ω _ => by simp [PMF.pure_apply, ind, eq_comm]⟩
/-- A further draw that reads only `b` tells nothing more. -/
theorem Factors.extend {K : Ω → PMF β} {C : β → Ω → Prop} (h : Factors μ K C) (k : β → PMF γ) :
    Factors μ (fun ω => (K ω).bind fun b => (k b).map (b, ·)) fun r => C r.1 := fun r => by
  obtain ⟨w, e⟩ := h r.1
  refine ⟨w * k r.1 r.2, fun ω s => ?_⟩
  rw [PMF.bind_apply, tsum_eq_single r.1, e ω s, PMF.map_apply, tsum_eq_single r.2]
  · simp [mul_right_comm]
  · intro c hc; rw [if_neg fun e => hc (congrArg Prod.snd e).symm]
  · intro b hb; rw [PMF.map_apply]; simp [Prod.ext_iff, Ne.symm hb]
/-- **The tower rule.** The world may be drawn again given the value of `X`. -/
theorem mean_again (μ : PMF Ω) (X : Ω → β) (φ : Ω → β → ℝ≥0∞) :
    mean μ (fun ω => φ ω (X ω)) = mean μ fun ω => mean (given μ fun ω' => X ω' = X ω) fun ω' => φ ω' (X ω) := by
  simpa using (factors_pure μ X).again φ
theorem mean_tower (μ : PMF Ω) (X : Ω → β) (φ : Ω → ℝ≥0∞) :
    mean μ φ = mean μ fun ω => mean (given μ fun ω' => X ω' = X ω) φ := mean_again μ X fun ω _ => φ ω
/-- The tower rule inside a possible event. -/
theorem mean_given_tower {ω₀ : Ω} (s : ω₀ ∈ μ.support) (e : E ω₀) (X : Ω → β) (φ : Ω → β → ℝ≥0∞) :
    mean (given μ E) (fun ω => φ ω (X ω)) =
      mean (given μ E) fun ω => mean (given μ fun ω' => E ω' ∧ X ω' = X ω) fun ω' => φ ω' (X ω) := by
  rw [mean_again]
  refine mean_congr _ fun ω m => ?_
  rw [given_given (F := fun ω' => X ω' = X ω) ((mem_given s e).1 m).1 ((mem_given s e).1 m).2 rfl]
theorem mean_exchange (μ : PMF Ω) (X : Ω → β) (φ : Ω → Ω → ℝ≥0∞) :
    mean μ (fun ω => mean (given μ fun ω' => X ω' = X ω) fun ω' => φ ω ω') =
      mean μ fun ω => mean (given μ fun ω' => X ω' = X ω) fun ω' => φ ω' ω := by
  simpa using (factors_pure μ X).exchange fun ω ω' _ => φ ω ω'

/-! ## Logs -/
variable {Q α σ : Type} {R : Q → Type}
/-- The calls of a program, with their answers, when a host answers that keeps a state and draws nothing. -/
def loggedS (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → PMF (α × List (Σ x, R x))
  | .ret a, _ => .pure (a, [])
  | .draw p k, s => p.bind fun b => loggedS h (k b) s
  | .ask x k, s => (loggedS h (k (h x s).1) (h x s).2).map fun r => (r.1, ⟨x, (h x s).1⟩ :: r.2)
/-- From the state `s` the host gives the answers of the log. -/
def Replays (h : (x : Q) → σ → R x × σ) : σ → List (Σ x, R x) → Prop
  | _, [] => True
  | s, e :: V => (h e.1 s).1 = e.2 ∧ Replays h (h e.1 s).2 V
/-- The host's state after the calls of the log. -/
def after (h : (x : Q) → σ → R x × σ) : σ → List (Σ x, R x) → σ
  | s, [] => s
  | s, e :: V => after h (h e.1 s).2 V
theorem lawWith_eq_loggedS (h : (x : Q) → σ → R x × σ) (p : Prog Q R α) (s : σ) :
    lawWith (fun x s => .pure (h x s)) p s = (loggedS h p s).map fun r => (r.1, after h s r.2) := by
  induction p generalizing s with
  | ret a => simp [lawWith, loggedS, PMF.pure_map, after]
  | draw q k ih => simp only [lawWith, loggedS, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, loggedS, PMF.pure_bind, ih, PMF.map_comp]; rfl
theorem replays_append {h : (x : Q) → σ → R x × σ} {s : σ} {V V' : List (Σ x, R x)} :
    Replays h s (V ++ V') ↔ Replays h s V ∧ Replays h (after h s V) V' := by
  induction V generalizing s with
  | nil => simp [Replays, after]
  | cons e V ih => simp [Replays, after, ih, and_assoc]
theorem after_append (h : (x : Q) → σ → R x × σ) (s : σ) (V V' : List (Σ x, R x)) :
    after h s (V ++ V') = after h (after h s V) V' := by
  induction V generalizing s with
  | nil => rfl
  | cons e V ih => exact ih _
theorem loggedS_bind (h : (x : Q) → σ → R x × σ) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    loggedS h (p.bind f) s =
      (loggedS h p s).bind fun r => (loggedS h (f r.1) (after h s r.2)).map fun r' => (r'.1, r.2 ++ r'.2) := by
  induction p generalizing s with
  | ret a => simp only [Prog.bind, loggedS, PMF.pure_bind, after, List.nil_append]; exact (PMF.map_id _).symm
  | draw q k ih => simp only [Prog.bind, loggedS, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, loggedS, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
/-- The chance of a log is a weight of the program alone, if the host gives the logged answers. -/
theorem loggedS_factor (p : Prog Q R α) (r : α × List (Σ x, R x)) :
    ∃ w, ∀ (σ : Type) (h : (x : Q) → σ → R x × σ) (s : σ), loggedS h p s r = w * ind (Replays h s r.2) := by
  induction p generalizing r with
  | ret a =>
    refine ⟨ind (r = (a, [])), fun σ h s => ?_⟩
    by_cases e : r = (a, []) <;> simp [loggedS, PMF.pure_apply, ind, e, Replays]
  | draw q k ih =>
    choose w hw using fun b => ih b r
    exact ⟨∑' b, q b * w b, fun σ h s => by
      simp only [loggedS, PMF.bind_apply, hw, ← mul_assoc, ENNReal.tsum_mul_right]⟩
  | ask x k ih =>
    obtain ⟨a, _ | ⟨⟨x', y⟩, V⟩⟩ := r
    · exact ⟨0, fun σ h s => by simp [loggedS, PMF.map_apply]⟩
    · by_cases e : x' = x
      · subst e
        obtain ⟨w, hw⟩ := ih y (a, V)
        refine ⟨w, fun σ h s => ?_⟩
        by_cases c : (h x' s).1 = y
        · rw [loggedS, PMF.map_apply, tsum_eq_single (a, V), c, if_pos rfl, hw]
          · simp [Replays, c]
          · rintro ⟨a', V'⟩ n; rw [if_neg]; intro e; simp only [Prod.mk.injEq, List.cons.injEq] at e
            exact n (Prod.ext e.1.symm e.2.2.symm)
        · simp [loggedS, PMF.map_apply, Replays, c, ind, Ne.symm c]
      · exact ⟨0, fun σ h s => by simp [loggedS, PMF.map_apply, e]⟩
theorem factors_loggedS (μ : PMF Ω) (h : Ω → (x : Q) → σ → R x × σ) (s : Ω → σ) (p : Prog Q R α) :
    Factors μ (fun ω => loggedS (h ω) p (s ω)) fun r ω => Replays (h ω) (s ω) r.2 := fun r =>
  (loggedS_factor p r).imp fun _ e ω _ => e σ (h ω) (s ω)
theorem replays_of_mem {h : (x : Q) → σ → R x × σ} {p : Prog Q R α} {s : σ} {r} (m : r ∈ (loggedS h p s).support) :
    Replays h s r.2 := by
  obtain ⟨w, e⟩ := loggedS_factor p r
  by_contra c; exact m (by simp [e, ind, c])
theorem loggedS_count {h : (x : Q) → σ → R x × σ} {o : Q → Bool} {p : Prog Q R α} {s : σ} {n : ℕ} (hp : p.Calls o n) {r}
    (m : r ∈ (loggedS h p s).support) : r.2.countP (fun e => o e.1) ≤ n := by
  induction p generalizing n s r with
  | ret a => simp [loggedS] at m; simp [m]
  | draw q k ih => obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih b (hp b) m
  | ask x k ih =>
    obtain ⟨r', m', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    have := ih _ (hp.2 _) m'; have := hp.1
    rw [List.countP_cons]; cases e : o x <;> simp [e] at * <;> omega

theorem logged_eq (g : (x : Q) → R x) (p : Prog Q R α) : logged g p = loggedS (fun x (_ : Unit) => (g x, ())) p () := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [logged, loggedS, ih]
  | ask x k ih => simp only [logged, loggedS, ih]
theorem replays_unit (g : (x : Q) → R x) (V : List (Σ x, R x)) :
    Replays (fun x (_ : Unit) => (g x, ())) () V ↔ ∀ e ∈ V, g e.1 = e.2 := by
  induction V with
  | nil => simp [Replays]
  | cons e V ih => simp [Replays, ih]
theorem logged_factor (p : Prog Q R α) (r : α × List (Σ x, R x)) :
    ∃ w, ∀ g : (x : Q) → R x, logged g p r = w * ind (∀ e ∈ r.2, g e.1 = e.2) :=
  (loggedS_factor p r).imp fun _ e g => by rw [logged_eq, e, replays_unit]
theorem factors_logged (μ : PMF Ω) (ans : Ω → (x : Q) → R x) (p : Prog Q R α) :
    Factors μ (fun ω => logged (ans ω) p) fun r ω => ∀ e ∈ r.2, ans ω e.1 = e.2 := fun r =>
  (logged_factor p r).imp fun _ e ω _ => e (ans ω)
theorem agrees_of_mem {g : (x : Q) → R x} {p : Prog Q R α} {r} (m : r ∈ (logged g p).support) :
    ∀ e ∈ r.2, g e.1 = e.2 := (replays_unit g _).1 (replays_of_mem (logged_eq g p ▸ m))
theorem logged_count {g : (x : Q) → R x} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) {r}
    (m : r ∈ (logged g p).support) : r.2.countP (fun e => o e.1) ≤ n := loggedS_count hp (logged_eq g p ▸ m)
theorem logged_length {g : (x : Q) → R x} {p : Prog Q R α} {n : ℕ} (hp : p.Calls (fun _ => true) n) {r}
    (m : r ∈ (logged g p).support) : r.2.length ≤ n := by simpa using logged_count hp m
theorem logged_fst (g : (x : Q) → R x) (p : Prog Q R α) : (logged g p).map Prod.fst = fixed g p := by
  induction p with
  | ret a => simp [logged, fixed, PMF.pure_map]
  | draw q k ih => simp only [logged, fixed, PMF.map_bind, ih]
  | ask z k ih => rw [logged, fixed, PMF.map_comp]; exact ih _
theorem mean_fixed (g : (x : Q) → R x) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    mean (fixed g p) φ = mean (logged g p) fun r => φ r.1 := by rw [← logged_fst, mean_map]
theorem logged_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    logged g (p.bind f) = (logged g p).bind fun r => (logged g (f r.1)).map fun r' => (r'.1, r.2 ++ r'.2) := by
  simp only [logged_eq, loggedS_bind]
theorem fixed_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw q k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask x k ih => exact ih _

/-- **The posterior is right for every program.** Given the program's result and log, the world has the distribution
`posterior μ ans` of the log. -/
theorem posterior_again (μ : PMF Ω) (ans : Ω → (x : Q) → R x) (p : Prog Q R α) (φ : Ω → α × List (Σ x, R x) → ℝ≥0∞) :
    mean μ (fun ω => mean (logged (ans ω) p) (φ ω)) =
      mean μ fun ω => mean (logged (ans ω) p) fun r => mean (posterior μ ans r.2) fun ω' => φ ω' r :=
  (factors_logged μ ans p).again φ
theorem posterior_exchange (μ : PMF Ω) (ans : Ω → (x : Q) → R x) (p : Prog Q R α)
    (φ : Ω → Ω → α × List (Σ x, R x) → ℝ≥0∞) :
    mean μ (fun ω => mean (logged (ans ω) p) fun r => mean (posterior μ ans r.2) fun ω' => φ ω ω' r) =
      mean μ fun ω => mean (logged (ans ω) p) fun r => mean (posterior μ ans r.2) fun ω' => φ ω' ω r :=
  (factors_logged μ ans p).exchange φ
theorem posterior_nil (μ : PMF Ω) (ans : Ω → (x : Q) → R x) : posterior μ ans [] = μ := given_true (by simp)
theorem posterior_append {ans : Ω → (x : Q) → R x} {V V' : List (Σ x, R x)} {ω₀ : Ω} (s : ω₀ ∈ μ.support)
    (e : ∀ e ∈ V ++ V', ans ω₀ e.1 = e.2) : posterior μ ans (V ++ V') = posterior (posterior μ ans V) ans V' := by
  rw [posterior, posterior, posterior, given_given s (fun x m => e x (by simp [m])) fun x m => e x (by simp [m])]
  congr 1; funext ω; simp [or_imp, forall_and]
theorem mem_posterior {ans : Ω → (x : Q) → R x} {V : List (Σ x, R x)} {ω₀ ω : Ω} (s : ω₀ ∈ μ.support)
    (e : ∀ e ∈ V, ans ω₀ e.1 = e.2) : ω ∈ (posterior μ ans V).support ↔ ω ∈ μ.support ∧ ∀ e ∈ V, ans ω e.1 = e.2 :=
  mem_given (E := fun ω => ∀ e ∈ V, ans ω e.1 = e.2) s e

/-! ## Until a call tells two worlds apart -/
theorem logged_apply_congr {g g' : (x : Q) → R x} (p : Prog Q R α) {r : α × List (Σ x, R x)}
    (h : ∀ e ∈ r.2, g e.1 = g' e.1) : logged g p r = logged g' p r := by
  obtain ⟨w, e⟩ := logged_factor p r
  rw [e, e]; congr 2; exact propext (forall₂_congr fun e m => by rw [h e m])
/-- Runs that avoid the set `S` are as likely under two oracles that agree off `S`. -/
theorem mean_logged_avoid {g g' : (x : Q) → R x} {S : Q → Prop} (h : ∀ x, ¬ S x → g x = g' x) (p : Prog Q R α)
    (φ : α × List (Σ x, R x) → ℝ≥0∞) :
    mean (logged g p) (fun r => ind (¬ ∃ e ∈ r.2, S e.1) * φ r) =
      mean (logged g' p) fun r => ind (¬ ∃ e ∈ r.2, S e.1) * φ r := by
  refine tsum_congr fun r => ?_
  by_cases c : ∃ e ∈ r.2, S e.1
  · simp only [ind, c, not_true, if_false, zero_mul, mul_zero]
  · rw [logged_apply_congr p fun e m => h _ fun s => c ⟨e, m, s⟩]
/-- A hit of `S` is as likely under two oracles that agree off `S`. -/
theorem mean_logged_hit {g g' : (x : Q) → R x} {S : Q → Prop} (h : ∀ x, ¬ S x → g x = g' x) (p : Prog Q R α) :
    mean (logged g p) (fun r => ind (∃ e ∈ r.2, S e.1)) = mean (logged g' p) fun r => ind (∃ e ∈ r.2, S e.1) := by
  have a := mean_ind_add_not (logged g p) fun r => ∃ e ∈ r.2, S e.1
  have b := mean_ind_add_not (logged g' p) fun r => ∃ e ∈ r.2, S e.1
  have c := mean_logged_avoid h p fun _ => 1
  simp only [mul_one] at c
  rw [c, ← b] at a
  exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
/-- **Identical until a hit.** -/
theorem mean_logged_le_add_hit {g g' : (x : Q) → R x} {S : Q → Prop} (h : ∀ x, ¬ S x → g x = g' x) (p : Prog Q R α)
    {φ : α × List (Σ x, R x) → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1) :
    mean (logged g p) φ ≤ mean (logged g' p) φ + mean (logged g' p) fun r => ind (∃ e ∈ r.2, S e.1) := by
  rw [← mean_logged_hit h]
  refine (mean_le_add_bad _ (g' := fun r => ind (¬ ∃ e ∈ r.2, S e.1) * φ r) (B := fun r => ∃ e ∈ r.2, S e.1) h1
    fun r _ c => by simp only [ind, c, not_false_iff, if_true, one_mul, le_refl]).trans ?_
  rw [mean_logged_avoid h]
  exact add_le_add_left (mean_mono _ fun r _ => mul_le_of_le_one_left' (ind_le_one _)) _
/-- **Hidden points, by the mean number of calls.** The world `ω` hides the points `X ω`, each with chance at most
`ε`. Off them the answers are `g₀ ξ`, where `ξ` and the program do not depend on `ω`. -/
theorem hit_le_mean {Ξ : Type} (μ : PMF Ω) (ν : PMF Ξ) (X : Ω → Q → Prop) {ε : ℝ≥0∞}
    (hX : ∀ x, mean μ (fun ω => ind (X ω x)) ≤ ε) (g : Ω → Ξ → (x : Q) → R x) (g₀ : Ξ → (x : Q) → R x)
    (hg : ∀ ω ∈ μ.support, ∀ ξ x, ¬ X ω x → g ω ξ x = g₀ ξ x) (p : Ξ → Prog Q R α) :
    mean μ (fun ω => mean ν fun ξ => mean (logged (g ω ξ) (p ξ)) fun r => ind (∃ e ∈ r.2, X ω e.1)) ≤
      mean ν (fun ξ => mean (logged (g₀ ξ) (p ξ)) fun r => r.2.length) * ε := by
  rw [mean_congr μ fun ω s => mean_congr ν fun ξ _ => mean_logged_hit (hg ω s ξ) (p ξ), mean_comm, ← mean_mul_const]
  refine mean_mono _ fun ξ _ => ?_
  rw [mean_comm, ← mean_mul_const]
  refine mean_mono _ fun r _ => ?_
  induction r.2 with
  | nil => simp [ind]
  | cons e V ih =>
    simp only [List.exists_mem_cons_iff, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact (mean_ind_or_le _ _ _).trans (add_le_add (hX _) ih)
/-- **Hidden points.** A program with `q` calls hits a hidden point with chance at most `q ε`. -/
theorem hit_le {Ξ : Type} (μ : PMF Ω) (ν : PMF Ξ) (X : Ω → Q → Prop) {ε : ℝ≥0∞}
    (hX : ∀ x, mean μ (fun ω => ind (X ω x)) ≤ ε) (g : Ω → Ξ → (x : Q) → R x) (g₀ : Ξ → (x : Q) → R x)
    (hg : ∀ ω ∈ μ.support, ∀ ξ x, ¬ X ω x → g ω ξ x = g₀ ξ x) (p : Ξ → Prog Q R α) {q : ℕ}
    (hp : ∀ ξ, (p ξ).Calls (fun _ => true) q) :
    mean μ (fun ω => mean ν fun ξ => mean (logged (g ω ξ) (p ξ)) fun r => ind (∃ e ∈ r.2, X ω e.1)) ≤ q * ε :=
  (hit_le_mean μ ν X hX g g₀ hg p).trans <| mul_le_mul_left
    (mean_le _ fun ξ _ => mean_le _ fun r m => by exact_mod_cast logged_length (hp ξ) m) _
end Vrf.Bounds
