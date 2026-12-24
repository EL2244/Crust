import Common.Hops.Main
import Common.Tools.OracleTable
/-! # A verdict that forces a collision or a rare value among the judge's own calls

An adversary calls random oracles, and a judge then calls them too. If at each table a true verdict shows two calls of the judge
with equal marks, or a call whose value is rare, then the chance is bounded by the adversary's gains, classical or quantum. -/
noncomputable section
namespace Vrf.Forced
open Classical Common Common.Hop
variable {Z α D : Type} {V : Z → Type}

/-- The game that passes the adversary's calls on and ends with the judge. -/
def game (ν : (z : Z) → PMF (V z)) (judge : α → Prog Z V Prop) : Game Unit V α :=
  .on ν (pure ((), ())) (fun x s => (·, s) <$> call x) fun a _ => (decide ·) <$> judge a
/-- The judge's verdict with the log of its watched calls. -/
def logged (watch : Z → Bool) (p : Prog Z V α) : Prog Z V (α × Seen V) := p.serve (logger watch) []

theorem serve_pass {σ : Type} (p : Prog Z V α) (h : (x : Z) → σ → Prog Z V (V x × σ)) (s : σ)
    (e : ∀ x, h x s = .ask x fun r => .ret (r, s)) : p.serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => rw [Prog.serve, e]; exact congrArg _ (funext ih)
theorem fst_logged (watch : Z → Bool) (p : Prog Z V α) (l : Seen V) : Prod.fst <$> p.serve (logger watch) l = p := by
  induction p generalizing l with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b l)
  | ask x k ih => exact congrArg _ (funext fun b => ih b _)
theorem serve_map {β σ : Type} (f : α → β) (p : Prog Z V α) (h : (x : Z) → σ → Prog Z V (V x × σ)) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  rw [Prog.map_eq, Prog.serve_bind]; rfl
theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) {β : Type} (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw d k ih => simp [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask x k ih => exact ih _
theorem fixed_map (g : (z : Z) → V z) (p : Prog Z V α) {β : Type} (f : α → β) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind g p fun a => .ret (f a)
theorem calls_lower (watch : Z → Bool) (p : Prog Z V α) (n : ℕ) (h : Law.Calls watch p n) :
    Law.Calls (onSide (Q' := Empty) watch) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b _ (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem calls_map (o : Z → Bool) (p : Prog Z V α) {β : Type} (f : α → β) (n : ℕ) (h : Law.Calls o p n) :
    Law.Calls o (f <$> p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b _ (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
variable (ν : (z : Z) → PMF (V z)) (judge : α → Prog Z V Prop) (watch : Z → Bool) (A : Unit → Prog Z V α)
theorem profile : (game ν judge).Profile (fun _ => true) (fun _ => false) fun _ => 1 := fun x _ _ =>
  ⟨call (R := Two Nothing V) (.inr x), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem own {n : ℕ} (h : ∀ a, Law.Calls watch (judge a) n) : (game ν judge).Own (fun _ => true) (onSide watch) A n := by
  intro _
  show Layer.Mine (game ν judge) _ _ (A ()) () n
  induction A () with
  | ret a => exact calls_lower watch _ _ (calls_map _ _ _ _ (h a))
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih => exact fun r => ih r
theorem pr_eq (p : Prog Z V Prop) : (Env.random ν).Pr p = (lazy ν ((decide ·) <$> p) (fun _ => none) true).toReal := by
  rw [Env.Pr, ← Env.law_random, Env.law_map, ← mean_ind_eq, ← mean_ind_eq, mean_map]
  congr 2; funext a; exact ind_congr (by simp)
theorem logged_eq (E : Seen V → Prop) : ((game ν judge).logged (fun _ => true) watch fun _ _ l => E l).chance A =
    (lazy ν (A () >>= fun a => (fun r => decide (E r.2)) <$> logged watch (judge a)) (fun _ => none) true).toReal := by
  refine ((Hop.fixes _ _ _ _ _ _ _ _ _ _ _ A).2.1).trans ?_
  congr 3
  refine (congrArg (· >>= _) (serve_pass (σ := Unit × Seen V) (A ()) _ ((), []) fun _ => rfl)).trans ?_
  refine (bind_map_left ..).trans ?_
  congr 1; funext a
  refine (congrArg (fun p : Prog Z V Bool => (fun r => decide (E r.2)) <$> p.serve (logger watch) [])
    ((Hop.plays.1 Z Bool V).1 ((decide ·) <$> judge a))).trans ?_
  rw [serve_map, Functor.map_map]; rfl
/-- A true verdict that forces one of two events on the log is no more likely than these. -/
theorem le_logged [∀ z, Countable (V z)] (E E' : Seen V → Prop)
    (h : ∀ g a, ∀ r ∈ (fixed g (logged watch (judge a))).support, r.1 → E r.2 ∨ E' r.2) :
    (Env.random ν).Pr (A () >>= judge) ≤ ((game ν judge).logged (fun _ => true) watch fun _ _ l => E l).chance A +
      ((game ν judge).logged (fun _ => true) watch fun _ _ l => E' l).chance A := by
  rw [logged_eq, logged_eq, pr_eq]
  have := (Hop.fixes Unit Z α Z Unit V V ν (pure ((), ())) (fun x s => (·, s) <$> call x) (fun _ _ => pure true) A).2.2
    ((decide ·) <$> (A () >>= judge)) (A () >>= fun a => (fun r => decide (E r.2)) <$> logged watch (judge a))
    (A () >>= fun a => (fun r => decide (E' r.2)) <$> logged watch (judge a)) 1 0
    ENNReal.one_ne_top ENNReal.zero_ne_top fun g => ?_
  · simpa using this
  · rw [one_mul, add_zero, _root_.map_bind, fixed_bind, fixed_bind, fixed_bind, ← mean_ind_eq, ← mean_ind_eq, ← mean_ind_eq,
      mean_bind, mean_bind, mean_bind, ← mean_add]
    refine mean_mono _ fun a _ => ?_
    conv_lhs => rw [← fst_logged watch (judge a) [], Functor.map_map]
    rw [fixed_map, fixed_map, fixed_map, mean_map, mean_map, mean_map, ← mean_add]
    refine mean_mono _ fun r hr => le_trans (ind_mono fun t => ?_) (ind_or_le _ _)
    simpa using h g a r hr (by simpa using t)
theorem logged_false : ((game ν judge).logged (fun _ => true) watch fun _ _ _ => False).chance A = 0 := by
  rw [logged_eq ν judge watch A fun _ => False, ← Env.law_random, ← mean_ind_eq, ENNReal.toReal_eq_zero_iff]
  refine Or.inl ((mean_ind_eq_zero _ _).2 fun b hb => ?_)
  rw [← _root_.map_bind, Env.law_map] at hb
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  simp
variable {ν judge watch A} [∀ z, Countable (V z)] {v : Gains} {n : ℕ} (hv : v.Bounds (fun _ => true) A)
  (hn : ∀ a, Law.Calls watch (judge a) n)
include hv hn
/-- **Collisions.** -/
theorem collide (mark : (z : Z) → V z → D) {γ : ℝ} (h0 : 0 ≤ γ)
    (spread : ∀ z z' y', watch z → watch z' → z ≠ z' → (ν z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal γ)
    (h : ∀ g a, ∀ r ∈ (fixed g (logged watch (judge a))).support, r.1 → ¬ Apart mark r.2) :
    (Env.random ν).Pr (A () >>= judge) ≤ v.collide 1 n γ := by
  have := le_logged ν judge watch A (¬ Apart mark ·) (fun _ => False) fun g a r hr t => .inl (h g a r hr t)
  rw [logged_false, add_zero] at this
  exact this.trans ((((Hop.collides _ _ _ _ (game ν judge) _ watch A).2 v 1 n (profile ν judge) hv).1
    D mark γ h0 spread).1 (own ν judge watch A hn))
/-- **Collisions or rare values.** -/
theorem collide_or_search (mark : (z : Z) → V z → D) (rare : (z : Z) → Set (V z)) {γ ε : ℝ} (h0 : 0 ≤ γ) (h1 : 0 ≤ ε)
    (spread : ∀ z z' y', watch z → watch z' → z ≠ z' → (ν z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal γ)
    (small : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal ε)
    (h : ∀ g a, ∀ r ∈ (fixed g (logged watch (judge a))).support, r.1 → ¬ Apart mark r.2 ∨ ∃ u ∈ r.2, u.2 ∈ rare u.1) :
    (Env.random ν).Pr (A () >>= judge) ≤ v.collide 1 n γ + max 0 (v.search 1 n ε) :=
  have k := (Hop.collides _ _ _ _ (game ν judge) _ watch A).2 v 1 n (profile ν judge) hv
  (le_logged ν judge watch A (¬ Apart mark ·) (fun l => ∃ u ∈ l, u.2 ∈ rare u.1) h).trans (add_le_add ((k.1 D mark γ h0 spread).1 (own ν judge watch A hn))
    (k.2 rare ε h1 small (own ν judge watch A hn)))
omit hv hn [∀ z, Countable (V z)] in
/-- At a fixed table the log holds the table's values. -/
theorem logged_values (g : (z : Z) → V z) (p : Prog Z V α) (l : Seen V) (hl : ∀ u ∈ l, u.2 = g u.1) :
    ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, ∀ u ∈ r.2, u.2 = g u.1 := by
  induction p generalizing l with
  | ret a => intro r hr; obtain rfl : r = (a, l) := by simpa [Prog.serve, fixed] using hr
             exact hl
  | draw d k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b l hl r hr
  | ask x k ih =>
    refine ih (g x) (if watch x then ⟨x, g x⟩ :: l else l) fun u hu => ?_
    split at hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · rfl
      · exact hl u hu
    · exact hl u hu
omit hv hn [∀ z, Countable (V z)] in
/-- A run on random oracles is a run at each table that extends the last one, which holds all logged calls. -/
theorem ro_logged (p : Prog Z V α) (G : Tab V) (l : Seen V) (hl : ∀ u ∈ l, G u.1 = some u.2) :
    ∀ r ∈ (lawWith (ro ν) p G).support, (∀ z y, G z = some y → r.2 z = some y) ∧ ∀ g : (z : Z) → V z,
      (∀ z y, r.2 z = some y → g z = y) →
      ∃ l', (r.1, l') ∈ (fixed g (p.serve (logger watch) l)).support ∧ ∀ u ∈ l', r.2 u.1 = some u.2 := by
  induction p generalizing G l with
  | ret a =>
    intro r hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨fun _ _ h => h, fun g _ => ⟨l, by simp [Prog.serve, fixed], hl⟩⟩
  | draw d k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ⟨(ih b G l hl r hr).1, fun g hg => ?_⟩
    obtain ⟨l', a, c⟩ := (ih b G l hl r hr).2 g hg
    exact ⟨l', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a⟩, c⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, old⟩ := mem_ro ν hy
    have keep (z w) (h : G z = some w) : y.2 z = some w := by
      rw [e]
      by_cases a : z = x
      · subst a; rw [Function.update_self, old w h]
      · rwa [Function.update_of_ne a]
    have now : y.2 x = some y.1 := by rw [e, Function.update_self]
    obtain ⟨a, c⟩ := ih y.1 y.2 (if watch x then ⟨x, y.1⟩ :: l else l) (fun u hu => by
      split at hu
      · exact (List.mem_cons.1 hu).elim (fun h => h ▸ now) fun h => keep _ _ (hl u h)
      · exact keep _ _ (hl u hu)) r hr
    refine ⟨fun z w h => a z w (keep z w h), fun g hg => ?_⟩
    have := c g hg
    rwa [← hg x y.1 (a _ _ now)] at this
omit hv hn [∀ z, Countable (V z)] in
/-- What a true verdict forces on the log at each table, it forces on the last table of a run. -/
theorem ro_forced {E : Tab V → Prop} (p : Prog Z V Prop)
    (h : ∀ g, ∀ r ∈ (fixed g (logged watch p)).support, r.1 → ∀ G : Tab V, (∀ u ∈ r.2, G u.1 = some u.2) → E G) (G : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p G).support, r.1 → E r.2 := fun r hr t => by
  obtain ⟨l, a, c⟩ := (ro_logged (watch := watch) p G [] (by simp) r hr).2
    (fun z => (r.2 z).getD (ν z).support_nonempty.some) fun z y e => by rw [e]; rfl
  exact h _ _ a t _ c
/-- Two watched points of the table have equal marks. -/
def Clashes (watch : Z → Bool) (mark : (z : Z) → V z → D) (T : Tab V) : Prop :=
  ∃ z z' y y', watch z ∧ watch z' ∧ z ≠ z' ∧ T z = some y ∧ T z' = some y' ∧ mark z y = mark z' y'
omit hv hn [∀ z, Countable (V z)] in
/-- The birthday bound on the watched points alone. -/
theorem ro_clash (mark : (z : Z) → V z → D) {γ : ENNReal}
    (spread : ∀ z z' y', watch z → watch z' → z ≠ z' → mean (ν z) (fun y => ind (mark z y = mark z' y')) ≤ γ)
    (p : Prog Z V α) (hp : Law.Calls watch p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind (Clashes watch mark r.2)) ≤ n * (n * γ) := by
  refine (mean_lawWith_le_calls (h := ro ν) (δ := n * γ) (Ψ := fun T => ind (Clashes watch mark T))
    (Inv := fun m (T : Tab V) => ∃ s : Finset Z, s.card + m ≤ n ∧ ∀ z, watch z → T z ≠ none → z ∈ s)
    (c := watch) (fun x T m l ⟨s, a, b⟩ r hr => ?_) (fun x T m l ⟨s, a, b⟩ => ?_) hp hp ⟨∅, by simp, by simp⟩).trans (by simp [ind, Clashes])
  · rw [(mem_ro ν hr).1]
    cases w : watch x
    · exact ⟨s, by simpa using a, fun z hz => by rw [Function.update_of_ne fun e => by simp [e, w] at hz]; exact b z hz⟩
    · refine ⟨insert x s, by have := Finset.card_insert_le x s; simp [w] at l ⊢; omega, fun z hz h => ?_⟩
      by_cases e : z = x
      · simp [e]
      · rw [Function.update_of_ne e] at h; exact Finset.mem_insert_of_mem (b z hz h)
  rcases h : T x with _ | w
  · rw [ro_none ν h, mean_map]
    refine (mean_mono (g' := fun v => ind (Clashes watch mark T) + ind (∃ z ∈ s, watch x ∧ watch z ∧ ∃ u, T z = some u ∧ mark x v = mark z u)) _
      fun v _ => (ind_mono fun ⟨z, z', u, u', w, w', ne, e1, e2, e3⟩ => ?_).trans (ind_or_le _ _)).trans ?_
    rotate_left
    · dsimp only at e1 e2
      by_cases hz : z = x
      · subst hz
        rw [Function.update_of_ne ne.symm] at e2; rw [Function.update_self] at e1; cases e1
        exact .inr ⟨z', b z' w' (by simp [e2]), w, w', u', e2, e3⟩
      · rw [Function.update_of_ne hz] at e1
        by_cases hz' : z' = x
        · subst hz'; rw [Function.update_self] at e2; cases e2
          exact .inr ⟨z, b z w (by simp [e1]), w', w, u, e1, e3.symm⟩
        · rw [Function.update_of_ne hz'] at e2
          exact .inl ⟨z, z', u, u', w, w', ne, e1, e2, e3⟩
    · rw [mean_add, mean_const]
      refine add_le_add_right ((mean_ind_exists_le ..).trans ?_) _
      cases w : watch x
      · simp [ind]
      · refine (Finset.sum_le_card_nsmul _ _ γ fun z _ => ?_).trans ?_
        · by_cases wz : watch z
          · rcases e : T z with _ | u
            · simp [ind]
            · exact (mean_mono _ fun v _ => ind_mono fun ⟨_, _, u', e1, e2⟩ => by cases e1; exact e2).trans
                (spread x z u w wz fun k => by subst k; rw [h] at e; cases e)
          · simp [ind, wz]
        · simp only [nsmul_eq_mul, Bool.toNat_true, Nat.cast_one, one_mul]
          exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
  · rw [ro_some ν h, mean_pure]; exact le_self_add
omit hv hn [∀ z, Countable (V z)]
/-- The program can end with the result a when it reads the table G alone. -/
def Runs (G : Tab V) : Prog Z V α → α → Prop
  | .ret b, a => a = b
  | .draw _ k, a => ∃ b, Runs G (k b) a
  | .ask x k, a => ∃ y, G x = some y ∧ Runs G (k y) a
theorem runs_bind {β : Type} {G : Tab V} {p : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    Runs G (p >>= f) b ↔ ∃ a, Runs G p a ∧ Runs G (f a) b := by
  show Runs G (p.bind f) b ↔ _
  induction p with
  | ret a => simp [Prog.bind, Runs]
  | draw d k ih => simp only [Prog.bind, Runs, ih]; tauto
  | ask x k ih => simp only [Prog.bind, Runs, ih]; tauto
theorem runs_map {β : Type} {G : Tab V} {p : Prog Z V α} {f : α → β} {b : β} : Runs G (f <$> p) b ↔ ∃ a, Runs G p a ∧ b = f a :=
  runs_bind
theorem runs_call {G : Tab V} {x : Z} {y : V x} : Runs G (call x) y ↔ G x = some y := by simp [call, Runs]
theorem runs_pure {G : Tab V} {a b : α} : Runs G (pure b) a ↔ a = b := Iff.rfl
theorem runs_each {G : Tab V} {m : ℕ} {f : Fin m → Prog Z V α} {v : Fin m → α} (h : Runs G (each m f) v) (i : Fin m) :
    Runs G (f i) (v i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    obtain ⟨a, ha, h⟩ := runs_bind.1 h
    obtain ⟨w, hw, rfl⟩ := runs_bind.1 h
    exact Fin.cases ha (ih hw) i
theorem ro_runs (p : Prog Z V α) (G : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p G).support, (∀ z y, G z = some y → r.2 z = some y) ∧ Runs r.2 p r.1 := by
  induction p generalizing G with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ _ h => h, rfl⟩
  | draw d k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b G r hr).1, b, (ih b G r hr).2⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, old⟩ := mem_ro ν hy
    obtain ⟨a, c⟩ := ih y.1 y.2 r hr
    refine ⟨fun z w h => a z w ?_, y.1, a _ _ (by rw [e, Function.update_self]), c⟩
    rw [e]
    by_cases b : z = x
    · subst b; rw [Function.update_self, old w h]
    · rwa [Function.update_of_ne b]
end Vrf.Forced
