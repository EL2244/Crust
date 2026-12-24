import Vrf.Math.Rounds.Proof.Basic
import Vrf.Nizk.Proof.Counts
/-! # From a game on tables to bounds for proof systems -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
open scoped ENNReal
variable {G Z D α : Type} {RG : G → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {Γ : Game V D} {E : Env G RG}
namespace Sys

theorem mem_read (l : List Z) : ∀ T : Table V, ∀ r ∈ (lawWith (ro ν) (read l) T).support,
    Grows T r.2 ∧ (∀ x ∈ l, r.2 x ≠ none) ∧ ∀ x ∉ l, r.2 x = T x := by
  induction l with
  | nil => intro T r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨.refl _, by simp, fun _ _ => rfl⟩
  | cons z l ih =>
    intro T r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨g, i, o⟩ := ih _ r hr
    refine ⟨(grows_ro ha).1.trans g, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [g.ne_none (by simp [(grows_ro ha).2]), i x hx]
    · rw [List.mem_cons, not_or] at hx
      rw [o x hx.2, (mem_ro ν ha).1, update_of_ne hx.1]
/-- The table is ready, and it is neither won nor has a clash unless the mark is set. -/
def Good (Γ : Game V D) (u : Table V × Prop) : Prop := Γ.Ready u.1 ∧ (¬ u.2 → ¬ Γ.Won u.1 ∧ ¬ Γ.Clash u.1)
/-- The answers of the environment, and those to calls of the system's oracles. -/
def ans (Γ : Game V D) (ν : (z : Z) → PMF (V z)) (E : Env G RG) (c : G ⊕ Z) (u : E.σ × Table V × Prop) :
    PMF (Two RG V c × E.σ × Table V × Prop) := (Γ.env ν E).answer c u
def host (Γ : Game V D) (ν : (z : Z) → PMF (V z)) (E : Env G RG) (z : Z) (u : E.σ × Table V × Prop) :
    PMF (V z × E.σ × Table V × Prop) := ans Γ ν E (.inr z) u
theorem lawWith_own (p : Prog Z V α) (u : E.σ × Table V × Prop) :
    lawWith (ans Γ ν E) (own p : World RG V α) u = lawWith (host Γ ν E) p u := by
  rw [own, lawWith_via]; congr 1; funext z u; exact lawWith_call (ans Γ ν E) (.inr z) u
/-- What a run keeps. -/
structure On (Γ : Game V D) (u u' : Table V × Prop) : Prop where
  (grows : Grows u.1 u'.1) (good : Good Γ u → Good Γ u') (mark : u.2 → u'.2)
theorem On.refl (u : Table V × Prop) : On Γ u u := ⟨.refl _, id, id⟩
theorem On.trans {u u' u'' : Table V × Prop} (a : On Γ u u') (b : On Γ u' u'') : On Γ u u'' :=
  ⟨a.grows.trans b.grows, b.good ∘ a.good, b.mark ∘ a.mark⟩
variable (self : ∀ z, z ∈ Γ.cell z) (closed : ∀ z, ∀ x ∈ Γ.cell z, Γ.cell x ⊆ Γ.cell z)
include self closed
theorem mem_host {z : Z} {u : E.σ × Table V × Prop} {r} (hr : r ∈ (host Γ ν E z u).support) :
    On Γ u.2 r.2.2 ∧ r.2.2.1 z = some r.1 ∧ ∀ x ∉ Γ.cell z, r.2.2.1 x = u.2.1 x := by
  obtain ⟨T, hT, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hT
  obtain ⟨g, i, o⟩ := mem_read _ _ b hb
  have out : ∀ x ∉ Γ.cell z, a.2 x = u.2.1 x := fun x hx => by
    rw [(mem_ro ν ha).1, update_of_ne (fun e : x = z => hx (e ▸ self z)), o x hx]
  have g' := g.trans (grows_ro ha).1
  refine ⟨⟨g', fun k => ⟨fun x hx y hy => ?_, fun m => ⟨fun w => m (.inr (.inl w)), fun w => m (.inr (.inr w))⟩⟩, .inl⟩,
    (grows_ro ha).2, out⟩
  by_cases c : x ∈ Γ.cell z
  · exact (grows_ro ha).1.ne_none (i y (closed z x c hy))
  · exact g'.ne_none (k.1 x (out x c ▸ hx) y hy)
theorem on_run (p : Prog Z V α) (u : E.σ × Table V × Prop) : ∀ r ∈ (lawWith (host Γ ν E) p u).support, On Γ u.2 r.2.2 :=
  lawWith_inv (h := host Γ ν E) (Inv := fun u' : E.σ × Table V × Prop => On Γ u.2 u'.2)
    (fun _ _ h _ hr => On.trans h (mem_host self closed hr).1) p (On.refl _)
theorem logs_step {z : Z} {u : E.σ × Table V × Prop} {r} (hr : r ∈ (host Γ ν E z u).support) {L : Log V}
    (h : Γ.Logs L u.2.1) : Γ.Logs (⟨z, r.1⟩ :: L) r.2.2.1 := by
  obtain ⟨a, b, c⟩ := mem_host self closed hr
  refine ⟨fun x v hx => ?_, fun x hx => ?_⟩ <;> by_cases e : x = z
  · subst e; simp only [table_cons, update_self] at hx; exact hx ▸ b
  · rw [table_cons, update_of_ne e] at hx; exact a.grows x v (h.1 x v hx)
  · subst e; simp only [table_cons, update_self, b]
  · rw [table_cons, update_of_ne e, h.2 x hx, c x fun m => e (hx z m).symm]
theorem logs_record (p : Prog Z V α) (L : Log V) (u : E.σ × Table V × Prop) (h : Γ.Logs L u.2.1) :
    ∀ r ∈ (lawWith (host Γ ν E) (record p L) u).support, Γ.Logs r.1.2 r.2.2.1 :=
  lawWith_serve_inv (Inv := fun L (u : E.σ × Table V × Prop) => Γ.Logs L u.2.1) (fun z L u h r hr => by
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hx; exact logs_step self closed hx h) p h

variable {S W P K : Type} {rel : S → W → Prop} {N : System rel V P K} {watch : Bool}
omit self closed in
theorem mem_query {z : Z} {t : N.State} {u : E.σ × Table V × Prop} {r} (hr : r ∈ (lawWith (host Γ ν E) (N.query watch z t) u).support) :
    (N.set t.sim z ≠ none ∧ r.2 = u ∧ r.1.2.log = t.log) ∨ N.set t.sim z = none ∧ (r.1.1, r.2) ∈ (host Γ ν E z u).support ∧
      (watch = true → r.1.2.log = ⟨z, r.1.1⟩ :: t.log) := by
  unfold System.query at hr
  rcases h : N.set t.sim z with _ | v <;> rw [h] at hr
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hx; exact .inr ⟨rfl, hx, by rintro rfl; rfl⟩
  · rw [mem_lawWith_pure.1 hr]; exact .inl ⟨by simp, rfl, by cases watch <;> rfl⟩
theorem logs_queries (w : watch = true) (p : Prog Z V α) (t : N.State) (u : E.σ × Table V × Prop) (h : Γ.Logs t.log u.2.1) :
    ∀ r ∈ (lawWith (host Γ ν E) (p.serve (N.query watch) t) u).support, Γ.Logs r.1.2.log r.2.2.1 :=
  lawWith_serve_inv (Inv := fun (t : N.State) (u : E.σ × Table V × Prop) => Γ.Logs t.log u.2.1) (fun z t u h r hr => by
    rcases mem_query hr with ⟨-, a, b⟩ | ⟨-, a, b⟩
    · rw [a, b]; exact h
    · rw [b w]; exact logs_step self closed a h) p h
/-- A log that lies in the table keeps its entries. -/
theorem log_grows (w : watch = true) (p : Prog Z V α) (t : N.State) (u : E.σ × Table V × Prop) (h : Γ.Logs t.log u.2.1) :
    ∀ r ∈ (lawWith (host Γ ν E) (p.serve (N.query watch) t) u).support, Grows (table t.log) (table r.1.2.log) := fun r hr =>
  (lawWith_serve_inv (Inv := fun (t' : N.State) (u : E.σ × Table V × Prop) =>
    Γ.Logs t'.log u.2.1 ∧ Grows (table t.log) (table t'.log)) (fun z t' u h r hr => by
    rcases mem_query hr with ⟨-, a, b⟩ | ⟨-, a, b⟩
    · rw [a, b]; exact h
    · rw [b w]
      refine ⟨logs_step self closed a h.1, h.2.trans fun x v hx => ?_⟩
      obtain ⟨c, d, -⟩ := mem_host self closed a
      by_cases e : x = z
      · subst e; rw [table_cons, update_self, ← d]; exact c.grows x v (h.1.1 x v hx)
      · rwa [table_cons, update_of_ne e]) p ⟨h, .refl _⟩ r hr).2
/-- A program that draws nothing and meets no programmed point can be read from the table, and from the log. -/
theorem look_queries {own : S → Z → Bool} {p : Prog Z V α} (hp : NoDraw p) : ∀ (t : N.State) (u : E.σ × Table V × Prop),
    (∀ z, N.set t.sim z ≠ none → ∃ s ∈ t.simulated, own s z = true) → (∀ s ∈ t.simulated, Law.Calls (own s) p 0) →
    ∀ r ∈ (lawWith (host Γ ν E) (p.serve (N.query watch) t) u).support, look r.2.2.1 p = some r.1.1 ∧
      (watch = true → Γ.Logs t.log u.2.1 → look (table r.1.2.log) p = some r.1.1) := by
  induction p with
  | ret a => intro t u _ _ r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    intro t u hs hc r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    have kept := lawWith_leaves (N.query_kept watch z t) u x hx
    rcases mem_query hx with ⟨a, -⟩ | ⟨-, a, b⟩
    · obtain ⟨s, m, o⟩ := hs z a
      have := (hc s m).1; simp [o] at this
    obtain ⟨i, j⟩ := ih x.1.1 (hp _) x.1.2 x.2 (by rw [kept.1, kept.2.1]; exact hs)
      (fun s m => by simpa using (hc s (kept.2.1 ▸ m)).2 x.1.1) r hr
    refine ⟨Option.bind_eq_some_iff.2 ⟨_, (on_run self closed _ _ r hr).grows z _ (mem_host self closed a).2.1, i⟩, fun w l => ?_⟩
    have l' : Γ.Logs x.1.2.log x.2.2.1 := by rw [b w]; exact logs_step self closed a l
    exact Option.bind_eq_some_iff.2 ⟨_, log_grows self closed w _ _ _ l' r hr z _ (by simp [b w]), j w l'⟩

/-- The invariant of the simulated world. -/
structure Holds (Γ : Game V D) (N : System rel V P K) (watch : Bool) (own : S → Z → Bool) (t : N.State) (u : Table V × Prop) : Prop where
  good : Good Γ u
  logs : watch = true → Γ.Logs t.log u.1
  set : ∀ z, N.set t.sim z ≠ none → ∃ s ∈ t.simulated, own s z = true
  lied : Γ.Ends N → t.lied → u.2
  failed : watch = true → Γ.Yields N → t.failed → u.2
variable {own : S → Z → Bool} (plain : ∀ s π, NoDraw (N.verify s π))
  (hv : ∀ s s' π, ¬ N.same s s' → Law.Calls (own s) (N.verify s' π) 0)
include plain hv
theorem step (c : Try G Z S P) (hs : (∃ s, c = .simulate s) →
      ∀ s u, Leaves (fun r => ∀ z, N.set r.2 z = N.set u z ∨ own s z) (N.simulate s u))
    {t : N.State} {u : E.σ × Table V × Prop} (h : Holds Γ N watch own t u.2) :
    ∀ r ∈ (lawWith (ans Γ ν E) (N.idealHost watch c t) u).support, Holds Γ N watch own r.1.2 r.2.2 := by
  intro r hr
  cases c with
  | other g =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    erw [lawWith_call] at hx
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact h
  | guesses => rw [mem_lawWith_pure.1 hr]; exact h
  | hash z =>
    erw [lawWith_own] at hr
    have kept := lawWith_leaves (N.query_kept watch z t) u r hr
    have ru := on_run self closed _ _ r hr
    refine ⟨ru.good h.good, fun w => ?_, by rw [kept.1, kept.2.1]; exact h.set, fun e l => ru.mark (h.lied e (kept.2.2.1 ▸ l)),
      fun w e l => ru.mark (h.failed w e (kept.2.2.2.1 ▸ l))⟩
    exact logs_queries self closed w (call z) t u (h.logs w) r (by rwa [serve_call])
  | simulate s =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    erw [lawWith_own] at hx
    have ru := on_run self closed _ _ x hx
    refine ⟨ru.good h.good, fun w => logs_record self closed _ _ u (h.logs w) x hx, fun z hz => ?_,
      fun e l => ru.mark (h.lied e l), fun w e l => ru.mark (h.failed w e l)⟩
    rcases lawWith_leaves (leaves_served (hs ⟨s, rfl⟩ s t.sim) _ _) u x hx z with e | e
    · obtain ⟨s', m, o⟩ := h.set z (e ▸ hz); exact ⟨s', .tail _ m, o⟩
    · exact ⟨s, .head _, e⟩
  | check s π =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    erw [lawWith_own] at hx
    have kept := lawWith_leaves (N.queries_kept watch (N.verify s π) t) u x hx
    have ru := on_run self closed _ _ x hx
    have g := ru.good h.good
    have lk := fun new : ∀ s' ∈ t.simulated, ¬ N.same s' s =>
      look_queries self closed (plain s π) t u h.set (fun s' m => hv s' s π (new s' m)) x hx
    have lg := fun w => logs_queries self closed w _ t u (h.logs w) x hx
    refine ⟨g, lg, by show ∀ z, N.set x.1.2.sim z ≠ none → ∃ s ∈ x.1.2.simulated, _; rw [kept.1, kept.2.1]; exact h.set,
      fun e l => ?_, fun w e l => ?_⟩
    · rcases l with l | ⟨⟨a, new⟩, no⟩
      · exact ru.mark (h.lied e l)
      · by_contra m; exact no (e s π _ g.1 (g.2 m).2 (g.2 m).1 (a ▸ (lk new).1))
    · rcases l with l | ⟨⟨a, new⟩, no⟩
      · exact ru.mark (h.failed w e l)
      · by_contra m
        rw [if_pos w] at no
        exact no (e s π _ _ g.1 (g.2 m).2 (g.2 m).1 (lg w) (a ▸ (lk new).2 w (h.logs w)))
theorem steps {o : Try G Z S P → Bool} (ho : ∀ s, o (.simulate s) = true) {X : Trier RG V S W P K α} : ∀ {n : ℕ}, Law.Calls o X n →
    (n = 0 ∨ ∀ s u, Leaves (fun r => ∀ z, N.set r.2 z = N.set u z ∨ own s z) (N.simulate s u)) →
    ∀ (t : N.State) (u : E.σ × Table V × Prop), Holds Γ N watch own t u.2 →
    ∀ r ∈ (lawWith (ans Γ ν E) (X.serve (N.idealHost watch) t) u).support, Holds Γ N watch own r.1.2 r.2.2 := by
  induction X with
  | ret a => intro _ _ _ t u h r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    intro n hn hs t u h r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hn b hb) hs t u h r hr
  | ask c k ih =>
    intro n hn hs t u h r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    refine ih x.1.1 (hn.2 _) (hs.imp_left fun e => by simp [e]) _ _ (step self closed plain hv c (fun m => ?_) h x hx) r hr
    refine hs.resolve_left fun e => ?_
    obtain ⟨s, rfl⟩ := m
    have := hn.1; simp [ho, e] at this
end Sys

/-- An event that sets the mark is rare. -/
theorem pr_le_mark (h : Lucky) {ε γ : ℝ} {k c q : ℕ} (ok : Γ.Ok ν ε γ k c) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) {p : World RG V α}
    (hp : Law.Calls Sum.isRight p q) {A : α → Prop}
    (hA : ∀ e, ∀ r ∈ (lawWith (Sys.ans Γ ν E) p (e, fun _ => none, False)).support, A r.1 → r.2.2.2) :
    (rom E ν).Pr (A <$> p) ≤ bound ε γ k c q := by
  obtain ⟨a, b⟩ := h _ _ _ _ _ _ Γ ν E p
  refine le_trans ?_ (b ε γ k c q ok hε hγ hp)
  rw [Env.Pr, Env.law_map, ← a, ← mean_ind_true, mean_map, mean_map, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun r hr => ?_)
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact hA e x hx
theorem Sys.good_start {ε γ : ℝ} {k c : ℕ} (ok : Γ.Ok ν ε γ k c) : Sys.Good Γ (fun _ => none, False) :=
  ⟨fun _ h => (h rfl).elim, fun _ => ⟨ok.start, fun ⟨_, _, _, _, a, _⟩ => a.ne_none rfl⟩⟩

theorem systems (h : Lucky) : Systems := by
  intro S W Z P K D V rel N Γ ν ε γ k c t np nv ns ok hε hγ l e
  have key : ∀ (watch : Bool) (A : N.State → Prop), (∀ own t u, Sys.Holds Γ N watch own t u → A t → u.2) →
      ∀ (G α : Type) (RG : G → Type) (E : Env G RG) (X : Trier RG V S W P K α) q n m, X.Fits q n m →
      (rom E ν).Pr ((fun r => A r.2) <$> N.ideal watch X) ≤ e q n m := by
    intro watch A hA G α RG E X q n m f
    simp only [e]
    split_ifs with c
    swap
    · exact Env.pr_le_one _ _
    obtain ⟨own, hv, hs⟩ : ∃ own : S → Z → Bool, (∀ s s' π, ¬ N.same s s' → Law.Calls (own s) (N.verify s' π) 0) ∧
        (n = 0 ∨ ∀ s u, Leaves (fun r => ∀ z, N.set r.2 z = N.set u z ∨ own s z) (N.simulate s u)) := by
      rcases c with c | ⟨own, a, b⟩
      exacts [⟨fun _ _ => false, fun _ _ _ _ => (Prog.Calls.none _ 0).law, .inl c⟩, ⟨own, b, .inr a⟩]
    refine pr_le_mark h ok hε hγ (by rw [mul_comm n, mul_comm m]; exact l.ideal_calls watch f) fun s r hr a => hA own _ _ ?_ a
    exact Sys.steps ok.self ok.closed l.plain hv (fun _ => rfl) f.2.1 hs _ _ ⟨Sys.good_start ok, fun _ => ⟨.refl _, fun _ _ => rfl⟩,
      fun z n => (n (l.start z)).elim, fun _ => False.elim, fun _ _ => False.elim⟩ r hr
  refine ⟨fun en => ?_, fun y => key true (·.failed) fun _ _ _ H => H.failed rfl y⟩
  have ss : N.SimSound ν e := key false (·.lied) fun _ _ _ H => H.lied en
  exact ⟨by simpa [e] using ss.sound l.start, ss⟩
end Vrf.Rounds
