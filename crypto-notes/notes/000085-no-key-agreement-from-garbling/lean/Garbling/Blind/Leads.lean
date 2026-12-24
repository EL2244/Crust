import Garbling.Blind.Tracking

/-!
# Building the attack from steps

These are the rules for `Yields`, `Wins` and `Leads`. The one with content is `Step.leads`, which does the work of the
paper's hybrid execution and of Corollary A.9 for a single step. It rests on one observation: if the entries that a step
has drawn are drawn again, then the table is fresh once more, and independent of the new state and views. So Eve faces
the same game as before, from the new state.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {α β ι : Type}

/-! ## The penalty -/

namespace Setting
variable {H : Table} {K : Finset Query} {ψ : α → ℝ}

theorem regret_le_one (le : ∀ a, ψ a ≤ 1) (A : RandAlg Request Answer α) (b : ℕ) : σ.regret H K ψ A b ≤ 1 := by
  induction A generalizing b with
  | ret a => exact le a
  | ask r k ih => rw [regret]; split_ifs; exacts [ih _ _, le_rfl]
  | sample μ k ih => exact μ.ex_le_const fun i => ih i b

/-- A larger budget does no harm. -/
theorem regret_anti (le : ∀ a, ψ a ≤ 1) (A : RandAlg Request Answer α) {b b' : ℕ} (more : b ≤ b') :
    σ.regret H K ψ A b' ≤ σ.regret H K ψ A b := by
  induction A generalizing b b' with
  | ret a => exact le_rfl
  | ask r k ih =>
    by_cases h : r.Harmless σ.n H K ∧ r.price σ.Λ ≤ b
    · rw [regret, regret, ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans more⟩]; exact ih _ (by omega)
    · exact (regret_le_one le _ _).trans (by rw [regret, ite_eq_right h])
  | sample μ k ih => exact μ.ex_mono fun i => ih i more

end Setting

/-! ## Harmless requests -/

section Yields
variable {ω : Reality σ} {A : QueryAlg Request Answer α} {c c' : ℕ} {a : α}

theorem yields_ret (a : α) : Yields (.ret a) ω c a := ⟨rfl, by simp, by simp⟩

theorem yields_query {r : Request} (h : r.Harmless σ.n ω.H ω.K) :
    Yields (.query r) ω (r.price σ.Λ) (r.answer σ.F ω.H) := ⟨rfl, by simpa, by simp⟩

theorem Yields.mono (h : Yields A ω c a) (le : c ≤ c') : Yields A ω c' a := ⟨h.run, h.harmless, h.price.trans le⟩

theorem Yields.bind {f : α → QueryAlg Request Answer β} {b : β} (h : Yields A ω c a) (h' : Yields (f a) ω c' b) :
    Yields (A.bind f) ω (c + c') b := by
  obtain rfl := h.run
  refine ⟨by simpa using h'.run, fun r mem => ?_, by simpa using Nat.add_le_add h.price h'.price⟩
  rw [QueryAlg.asked_bind, List.mem_append] at mem
  exact mem.elim (h.harmless r) (h'.harmless r)

theorem Yields.map {f : α → β} {b : β} (h : Yields A ω c a) (eq : f a = b) : Yields (A.map f) ω c b :=
  ⟨by simp [h.run, eq], by simpa using h.harmless, by simpa using h.price⟩

/-- A batch of requests, one for each element of `s`. -/
def requestAll (s : Finset ι) (r : ι → Request) : QueryAlg Request Answer (ι → Answer) :=
  (askAll (fun _ => .error) (s.toList.map r)).map fun f i => if i ∈ s then f (r i) else .error

theorem yields_requestAll {s : Finset ι} {r : ι → Request} (harmless : ∀ i ∈ s, (r i).Harmless σ.n ω.H ω.K)
    (price : ∀ i, (r i).price σ.Λ = c) :
    Yields (requestAll s r) ω (s.card * c) fun i => if i ∈ s then (r i).answer σ.F ω.H else .error := by
  refine Yields.map ⟨rfl, by simpa using harmless, by simp [Function.comp_def, price]⟩ (funext fun i => ?_)
  split_ifs with mem
  · rw [run_askAll, ite_eq_left (List.mem_map_of_mem (Finset.mem_toList.2 mem))]
  · rfl

/-- Harmless requests affect the penalty only through their result and their price. -/
theorem Yields.regret_after {ψ : β → ℝ} (h : Yields A ω c a) (le : ∀ b, ψ b ≤ 1)
    (f : α → RandAlg Request Answer β) (b : ℕ) :
    σ.regret ω.H ω.K ψ (.after A f) (c + b) ≤ σ.regret ω.H ω.K ψ (f a) b := by
  induction A generalizing c with
  | ret a' => obtain rfl : a' = a := h.run; exact Setting.regret_anti le _ (Nat.le_add_left _ _)
  | ask r k ih =>
    have price := h.price
    simp only [QueryAlg.asked_ask, List.map_cons, List.sum_cons] at price
    rw [RandAlg.after, Setting.regret, ite_eq_left ⟨h.harmless r (by simp), by omega⟩, Nat.sub_add_comm (by omega)]
    exact ih _ ⟨h.run, fun r' mem => h.harmless r' (by simp [mem]), by omega⟩

end Yields

/-! ## Winning and leading -/

variable {S : State σ} {μ : Law (State σ)} {b b' c c' : ℕ} {ε ε' δ δ' : ℝ}

theorem Wins.mono (h : Wins S b ε) (more : b ≤ b') (le : ε ≤ ε') : Wins S b' ε' := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, fun T => ?_⟩
  obtain ⟨φ, range, mean, bound⟩ := h T
  exact ⟨φ, range, by linarith, fun v H ω t => (Setting.regret_anti (σ.gap_le_one _ _) _ more).trans (bound v H ω t)⟩

/-- In `Wins`, the bound need not be cut off at 1, and matters only for views and tables that can occur. -/
theorem wins_of_bound (A : Plan σ (RandAlg Request Answer σ.C.Key))
    (h : ∀ T, ∃ φ : (Party → View σ) → Table → ℝ, (∀ v H, -1 ≤ φ v H) ∧ (S.views.ex fun v => σ.table.ex (φ v)) ≤ 2 * ε ∧
      ∀ v ∈ S.views.support, ∀ H ∈ σ.table.support, ∀ ω, Tracks S.board v H ω →
        σ.regret ω.H ω.K (σ.gap T ω.outcome) (A ω.outcome.1 ω.stored) b ≤ φ v H) : Wins S b ε := by
  refine ⟨A, fun T => ?_⟩
  obtain ⟨φ, lower, mean, bound⟩ := h T
  refine ⟨fun v H => if v ∈ S.views.support ∧ H ∈ σ.table.support then min 1 (φ v H) else 1, fun v H => ?_,
    le_trans ?_ mean, fun v H ω tracks => ?_⟩
  · beta_reduce
    split_ifs
    exacts [⟨le_min (by norm_num) (lower v H), min_le_left _ _⟩, by norm_num]
  · exact Law.ex_mono_support _ fun v hv => Law.ex_mono_support _ fun H hH =>
      (ite_eq_left ⟨hv, hH⟩).trans_le (min_le_right _ _)
  · have one := @Setting.regret_le_one σ _ ω.H ω.K _ (σ.gap_le_one T ω.outcome) (A ω.outcome.1 ω.stored) b
    beta_reduce
    split_ifs with mem
    exacts [le_min one (bound v mem.1 H mem.2 ω tracks), one]

/-- Giving up loses at most everything. -/
theorem wins_half (S : State σ) (b : ℕ) : Wins S b (1 / 2) :=
  ⟨fun _ _ => .ret default, fun _ => ⟨fun _ _ => 1, by norm_num, by simp, fun _ _ _ _ => σ.gap_le_one _ _ _⟩⟩

theorem Leads.mono (h : Leads S μ c δ) (more : c ≤ c') (le : δ ≤ δ') : Leads S μ c' δ' :=
  fun b ε wins => (h b ε wins).mono (by omega) (by linarith)

theorem Leads.refl (S : State σ) : Leads S (.pure S) 0 0 := fun b ε wins => by simpa using wins S (by simp)

/-- The prices and the errors of successive steps add up. -/
theorem Leads.bind {ν : State σ → Law (State σ)} {δ' : State σ → ℝ} (h : Leads S μ c δ)
    (h' : ∀ S' ∈ μ.support, Leads S' (ν S') c' (δ' S')) : Leads S (μ.bind ν) (c + c') (δ + μ.ex δ') := fun b ε wins =>
  (h _ _ fun S' mem => h' S' mem b ε fun S'' mem' => wins S'' (Law.mem_support_bind.2 ⟨S', mem, mem'⟩)).mono (by omega)
    (by simp [Law.ex_add, add_assoc])

/-- The error may be given for each outcome of a public coin, even if several outcomes lead to the same state. -/
theorem Leads.wins_map {ρ : Law ι} {f : ι → State σ} {ε : ι → ℝ} (h : Leads S (ρ.map f) c δ)
    (wins : ∀ i ∈ ρ.support, Wins (f i) b (ε i)) : Wins S (c + b) (δ + ρ.ex ε) := by
  refine (h b (fun S' => (ρ.cond (f · = S')).ex ε) fun S' mem => ?_).mono le_rfl
    (by rw [ρ.ex_ex_cond f fun _ => ε])
  obtain ⟨i, hi, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨j, hj, le⟩ := (ρ.cond (f · = f i)).exists_mem_le_ex ε
  obtain ⟨hj, same⟩ := (Law.mem_support_cond (Law.pr_fiber_pos f hi)).1 hj
  exact (same ▸ wins j hj : Wins (f i) b (ε j)).mono le_rfl le

theorem Leads.wins {S' : State σ} (h : Leads S (.pure S') c δ) (wins : Wins S' b ε) : Wins S (c + b) (δ + ε) :=
  h b (fun _ => ε) (by simpa using wins)

/-! ## Steps -/

/-- **One step.** Eve loses track only through the two bad events, and through the distance of the new views from
independent ones. The last is the cost of the paper's resampling (D5). -/
theorem Step.leads (s : Step S ι c) {δ₁ δ₂ δ₃ : ℝ}
    (close : Close δ₁ (s.coins.bind fun i => S.views.bind fun v => σ.table.map (s.next i v))
      (μ.bind fun S' => S'.views.map fun v => (S', v)))
    (bad : (s.coins.ex fun i => S.views.ex fun v => σ.table.pr (s.bad i v)) ≤ δ₂)
    (nonneg : 0 ≤ δ₃) (unlucky : ∀ v ∈ S.views.support, ∀ ω, (s.coins.pr fun i => s.unlucky i v ω) ≤ δ₃) :
    Leads S μ c (δ₁ + δ₂ + δ₃) := by
  intro b ε wins
  -- Eve takes the step, and goes on with her plan for the state that she reaches.
  have all (S' : State σ) : Wins S' b (if S' ∈ μ.support then ε S' else 1 / 2) := by
    split_ifs with mem; exacts [wins S' mem, wins_half S' b]
  choose A φ range mean bound using all
  refine wins_of_bound
    (fun tr stored => .sample s.coins fun i => .after (s.eve i tr stored) fun out => A out.1 tr out.2) fun T => ?_
  -- Her penalty is at most that after the step, with the drawn entries drawn again, plus 2 for each bad event.
  let later i v H := σ.table.ex fun H' => φ (s.next i v H).1 T (s.next i v H).2 ((s.drawn i v H).piecewise H' H)
  have later_ge i v H : -1 ≤ later i v H := Law.const_le_ex _ fun _ => (range ..).1
  let total v H := (s.coins.ex fun i => later i v H + 2 * if s.bad i v H then 1 else 0) + 2 * δ₃
  refine ⟨total, fun v H => ?_, ?_, fun v hv H hH ω tracks => ?_⟩
  · refine le_add_of_le_of_nonneg (Law.const_le_ex _ fun i => ?_) (by linarith)
    have := later_ge i v H
    split_ifs <;> linarith
  · -- This bound is small on average, since the table is fresh again and the new views are nearly independent.
    let value (out : State σ × (Party → View σ)) := σ.table.ex (φ out.1 T out.2)
    have refresh i v : σ.table.ex (later i v) = σ.table.ex fun H => value (s.next i v H) :=
      (s.reads i v).ex_refresh fun out => φ out.1 T out.2
    have near := (abs_le.1 (close.abs_ex_sub_le_mul (φ := value) (l := -1) (u := 1)
      (fun _ => Law.const_le_ex _ fun _ => (range ..).1) fun _ => Law.ex_le_const _ fun _ => (range ..).2)).2
    have ideal : (μ.ex fun S' => S'.views.ex fun v => value (S', v)) ≤ μ.ex fun S' => 2 * ε S' :=
      μ.ex_mono_support fun S' mem => by simpa only [ite_eq_left mem] using mean S' T
    have eq : (S.views.ex fun v => σ.table.ex (total v)) =
        (s.coins.ex fun i => S.views.ex fun v => σ.table.ex fun H => value (s.next i v H)) +
          2 * (s.coins.ex fun i => S.views.ex fun v => σ.table.pr (s.bad i v)) + 2 * δ₃ := by
      simp only [total, Law.ex_add, Law.ex_const, Law.ex_const_mul, σ.table.ex_comm s.coins, S.views.ex_comm s.coins,
        ← refresh, Law.pr_eq]
    simp only [Law.ex_bind, Law.ex_map] at near
    rw [Law.ex_const_mul] at ideal
    linarith
  · -- It holds because, outside the bad events, the new configuration tracks the same real execution.
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (unlucky v hv ω) zero_le_two))
    rw [Setting.regret, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono_support _ fun i hi => ?_
    by_cases fine : ¬s.bad i v H ∧ ¬s.unlucky i v ω
    · obtain ⟨stored, yields, tracks'⟩ := s.sound i hi v hv H hH ω tracks fine.1 fine.2
      simp only [ite_eq_right fine.1, ite_eq_right fine.2, mul_zero, add_zero]
      exact (yields.regret_after (σ.gap_le_one _ _) _ b).trans
        (Law.const_le_ex _ fun H' => bound _ T _ _ _ (tracks' _ fun q out => ite_eq_right out))
    · refine (Setting.regret_le_one (σ.gap_le_one T ω.outcome) _ _).trans ?_
      have := later_ge i v H
      split_ifs <;> first | linarith | tauto

/-- A step that changes each view by a fixed rule, and needs no requests. -/
theorem leads_map {B : Board σ} {f : Party → View σ → View σ} (bad : (Party → View σ) → Table → Prop)
    (sound : ∀ v ∈ S.views.support, ∀ H ω, Tracks S.board v H ω → ¬bad v H → Tracks B (fun p => f p (v p)) H ω)
    (rare : (S.views.ex fun v => σ.table.pr (bad v)) ≤ δ) :
    Leads S (.pure ⟨B, fun p => (S.law p).map (f p)⟩) 0 δ := by
  let S' : State σ := ⟨B, fun p => (S.law p).map (f p)⟩
  let s : Step S Unit 0 :=
    { coins := .pure ()
      next := fun _ v _ => (S', fun p => f p (v p))
      drawn := fun _ _ _ => ∅
      reads := fun _ _ _ _ _ => ⟨rfl, rfl⟩
      eve := fun _ _ stored => .ret (S', stored)
      bad := fun _ => bad
      unlucky := fun _ _ _ => False
      sound := fun _ _ v hv H _ ω tracks good _ => ⟨ω.stored, yields_ret _, fun H' same => by
        obtain rfl : H' = H := funext fun q => same q (by simp)
        exact sound v hv H' ω tracks good⟩ }
  refine (s.leads (μ := .pure S') (δ₁ := 0) (δ₃ := 0) (.of_eq ?_ le_rfl) rare le_rfl (by simp [s])).mono le_rfl
    (by simp)
  simp [s, S', State.views, Law.pi_map, Law.bind_pure_comp]

/-- Aborting views costs the probability that one is aborted. -/
theorem leads_abortIf (S : State σ) (bad : Party → View σ → Prop) :
    Leads S (.pure (S.abortIf bad)) 0 (∑ p, (S.law p).pr (bad p)) := by
  refine leads_map (fun v _ => ∃ p, bad p (v p)) (fun v _ H ω tracks good => ?_) ?_
  · simpa only [View.abortIf, ite_eq_right (not_exists.1 good _)] using tracks
  · refine le_trans ?_ ((S.views.pr_exists_le fun p v => bad p (v p)).trans
      (by simp only [State.views, Law.pr_pi_apply, le_rfl]))
    simp [Law.pr_eq]

end Garbling.Blind
