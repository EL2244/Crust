import Vrf.Math.Rounds.Proof.Systems
import Vrf.Math.Rounds.Proof.Lucky
import Vrf.Nizk.Statement.Reductions
/-! # The simulated world over a game on tables, where the table tells the programmed points apart -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Nizk Function Rounds Rounds.Sys
open scoped ENNReal
variable {G Z D α β : Type} {RG : G → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {Γ : Game V D} {E : Env G RG}
  {T T' : Table V} {L L' : Log V}

/-- The program can give this result, with answers from the table. -/
def Can (T : Table V) : Prog Z V α → α → Prop
  | .ret a, b => a = b
  | .draw l k, b => ∃ x ∈ l.support, Can T (k x) b
  | .ask z k, b => ∃ v, T z = some v ∧ Can T (k v) b
@[simp] theorem can_pure {a b : α} : Can T (pure a : Prog Z V α) b ↔ a = b := Iff.rfl
@[simp] theorem can_bind {p : Prog Z V α} {f : α → Prog Z V β} {b} : Can T (p >>= f) b ↔ ∃ a, Can T p a ∧ Can T (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | draw l k ih =>
    show (∃ x ∈ l.support, Can T (k x >>= f) b) ↔ ∃ a, (∃ x ∈ l.support, Can T (k x) a) ∧ _
    simp only [ih]; tauto
  | ask z k ih =>
    show (∃ v, T z = some v ∧ Can T (k v >>= f) b) ↔ ∃ a, (∃ v, T z = some v ∧ Can T (k v) a) ∧ _
    simp only [ih]; tauto
@[simp] theorem can_map {p : Prog Z V α} {f : α → β} {b} : Can T (f <$> p) b ↔ ∃ a, Can T p a ∧ f a = b := by
  rw [map_eq_pure_bind, can_bind]; rfl
@[simp] theorem can_call {z : Z} {v} : Can T (call z : Prog Z V (V z)) v ↔ T z = some v :=
  ⟨fun ⟨_, a, b⟩ => by cases b; exact a, fun a => ⟨v, a, rfl⟩⟩
@[simp] theorem can_sample {l : PMF α} {a} : Can T (sample l : Prog Z V α) a ↔ a ∈ l.support :=
  ⟨fun ⟨_, a, b⟩ => by cases b; exact a, fun h => ⟨a, h, rfl⟩⟩
theorem Can.of_look {p : Prog Z V α} {a} (h : look T p = some a) : Can T p a := by
  induction p with
  | ret b => cases h; rfl
  | draw => cases h
  | ask z k ih => obtain ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 h; exact ⟨v, a, ih v b⟩
theorem Can.mono (g : Grows T T') {p : Prog Z V α} {a} (h : Can T p a) : Can T' p a := by
  induction p with
  | ret b => exact h
  | draw l k ih => obtain ⟨x, a, b⟩ := h; exact ⟨x, a, ih x b⟩
  | ask z k ih => obtain ⟨v, a, b⟩ := h; exact ⟨v, g _ _ a, ih v b⟩

theorem calls_less {Q α : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R α} {n} (c : Law.Calls o p n)
    (h : ∀ x, o' x = true → o x = true) : Law.Calls o' p n := by
  induction p generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    have : (o' x).toNat ≤ (o x).toNat := by cases e : o' x <;> simp [h x, e]
    exact ⟨this.trans c.1, fun r => Law.calls_mono (ih r (c.2 r)) (by omega)⟩
theorem mem_of_table {z v} (h : table L z = some v) : ⟨z, v⟩ ∈ L := by
  induction L with
  | nil => cases h
  | cons e L ih =>
    rw [table_cons] at h
    by_cases c : z = e.1
    · subst c; rw [update_self] at h; cases h; exact .head _
    · rw [update_of_ne c] at h; exact .tail _ (ih h)
theorem table_of_mem {e} (h : e ∈ L) : table L e.1 ≠ none := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    rw [table_cons]
    by_cases c : e.1 = x.1
    · obtain ⟨z, v⟩ := e; cases c; simp
    · rw [update_of_ne c]; exact ih ((List.mem_cons.1 h).resolve_left fun n => c (n ▸ rfl))
/-- The log lies in the table, and holds each entry that only its own call reveals. -/
structure Tied (Γ : Game V D) (L : Log V) (T : Table V) : Prop where
  inside : ∀ e ∈ L, T e.1 = some e.2
  own : ∀ z v, (∀ x, z ∈ Γ.cell x → x = z) → T z = some v → ⟨z, v⟩ ∈ L
theorem Tied.grows (h : Tied Γ L T) : Grows (table L) T := fun _ _ a => h.inside _ (mem_of_table a)
theorem Tied.entry (h : Tied Γ L T) {e} (m : e ∈ L) : table L e.1 = some e.2 := by
  obtain ⟨w, b⟩ := Option.ne_none_iff_exists'.1 (table_of_mem m)
  rw [b, ← h.grows _ _ b, h.inside _ m]
theorem Tied.sub (h : Tied Γ L' T) (s : L ⊆ L') : Grows (table L) (table L') := fun _ _ a => h.entry (s (mem_of_table a))

variable (self : ∀ z, z ∈ Γ.cell z) (closed : ∀ z, ∀ x ∈ Γ.cell z, Γ.cell x ⊆ Γ.cell z)
include self closed
theorem Tied.step {z : Z} {u : E.σ × Table V × Prop} {r} (hr : r ∈ (host Γ ν E z u).support) (h : Tied Γ L u.2.1) :
    Tied Γ (⟨z, r.1⟩ :: L) r.2.2.1 := by
  obtain ⟨a, b, c⟩ := mem_host self closed hr
  refine ⟨fun e m => ?_, fun x v o hx => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    exacts [b, a.grows _ _ (h.inside e m)]
  by_cases e : x = z
  · subst e; rw [b] at hx; cases hx; exact .head _
  · exact .tail _ (h.own x v o (c x (fun m => e (o z m).symm) ▸ hx))
theorem record_run (p : Prog Z V α) : ∀ (L : Log V) (u : E.σ × Table V × Prop), Tied Γ L u.2.1 →
    ∀ r ∈ (lawWith (host Γ ν E) (record p L) u).support, Tied Γ r.1.2 r.2.2.1 ∧ L ⊆ r.1.2 ∧ Can r.2.2.1 p r.1.1 := by
  induction p with
  | ret a => intro L u h r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, List.Subset.refl _, rfl⟩
  | draw l k ih =>
    intro L u h r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨i, j, k⟩ := ih b L u h r hr
    exact ⟨i, j, b, hb, k⟩
  | ask z k ih =>
    intro L u h r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    rw [lawWith_call] at hy
    obtain ⟨i, j, c⟩ := ih y.1 _ _ (h.step self closed hy) r hr
    exact ⟨i, fun _ m => j (.tail _ m), y.1, (on_run self closed _ _ r hr).grows _ _ (mem_host self closed hy).2.1, c⟩
variable {S W P K : Type} {rel : S → W → Prop} {N : System rel V P K}
theorem query_run {p : Prog Z V α} (hp : NoDraw p) : ∀ (t : N.State) (u : E.σ × Table V × Prop), Tied Γ t.log u.2.1 →
    ∀ r ∈ (lawWith (host Γ ν E) (p.serve (N.query true) t) u).support,
      Tied Γ r.1.2.log r.2.2.1 ∧ t.log ⊆ r.1.2.log ∧ look (table r.1.2.log) (p.via (N.patched t.sim)) = some r.1.1 := by
  induction p with
  | ret a => intro t u h r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, List.Subset.refl _, rfl⟩
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    intro t u h r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    have kept := lawWith_leaves (N.query_kept true z t) u x hx
    show _ ∧ _ ∧ look _ (N.patched t.sim z >>= fun v => (k v).via (N.patched t.sim)) = _
    rw [look_bind, System.patched]
    unfold System.query at hx
    rcases e : N.set t.sim z with _ | v <;> rw [e] at hx
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
      rw [lawWith_call] at hy
      obtain ⟨i, j, c⟩ := ih y.1 (hp _) _ _ (h.step self closed hy) r hr
      refine ⟨i, fun _ m => j (.tail _ m), ?_⟩
      rw [Option.elim_none, look_call, i.entry (j (.head _))]; exact c
    · cases mem_lawWith_pure.1 hx
      exact ih v (hp _) { t with asked := ⟨z, v⟩ :: t.asked } u h r hr

/-- What a check leaves: an accepted run through the programmed points, for a new statement, on a table that is not won. -/
structure Checked (Γ : Game V D) (N : System rel V P K) (I : N.σ → List S → Table V → Prop) (L : Log V) (T : Table V) (s : S) (π : P) : Prop where
  (ready : Γ.Ready T) (open' : ¬ Γ.Won T) (clear : ¬ Γ.Clash T) (tied : Tied Γ L T)
  run : ∃ u l, I u l T ∧ (∀ s' ∈ l, ¬ N.same s' s) ∧ look (table L) ((N.verify s π).via (N.patched u)) = some true
/-- I ties the simulator's state to the table. Q and Q' follow from a lie and from a failure. -/
structure Traced (Γ : Game V D) (N : System rel V P K) (I : N.σ → List S → Table V → Prop) (Q Q' : Log V → Table V → Prop) : Prop where
  plain : ∀ s π, NoDraw (N.verify s π)
  start : I N.start [] fun _ => none
  grow : ∀ u l T T', I u l T → Grows T T' → I u l T'
  sim : ∀ u l T s r, I u l T → Can T (N.simulate s u) r → I r.2 (s :: l) T
  keep : ∀ L L' T T', Grows (table L) (table L') → Grows T T' → (Q L T → Q L' T') ∧ (Q' L T → Q' L' T')
  lied : ∀ L T s π, Checked Γ N I L T s π → (¬ ∃ w, rel s w) → Q L T
  failed : ∀ L T s π, Checked Γ N I L T s π → (¬ ∃ w ∈ N.extract L s π, rel s w) → Q' L T
structure Holds (Γ : Game V D) (N : System rel V P K) (I : N.σ → List S → Table V → Prop) (Q Q' : Log V → Table V → Prop)
    (t : N.State) (u : Table V × Prop) : Prop where
  (good : Good Γ u) (tied : Tied Γ t.log u.1) (inv : I t.sim t.simulated u.1)
  (lied : t.lied → u.2 ∨ Q t.log u.1) (failed : t.failed → u.2 ∨ Q' t.log u.1)
variable {I : N.σ → List S → Table V → Prop} {Q Q' : Log V → Table V → Prop} (tr : Traced Γ N I Q Q')
include tr
theorem step (c : Try G Z S P) {t : N.State} {u : E.σ × Table V × Prop} (h : Holds Γ N I Q Q' t u.2) :
    ∀ r ∈ (lawWith (ans Γ ν E) (N.idealHost true c t) u).support, Holds Γ N I Q Q' r.1.2 r.2.2 := by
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
    have kept := lawWith_leaves (N.query_kept true z t) u r hr
    have ru := on_run self closed _ _ r hr
    obtain ⟨i, j, -⟩ := query_run self closed (p := call z) (fun _ => trivial) t u h.tied r (by rwa [serve_call])
    have k := tr.keep _ _ _ _ (i.sub j) ru.grows
    exact ⟨ru.good h.good, i, by rw [kept.1, kept.2.1]; exact tr.grow _ _ _ _ h.inv ru.grows,
      fun l => (h.lied (kept.2.2.1 ▸ l)).imp ru.mark k.1, fun l => (h.failed (kept.2.2.2.1 ▸ l)).imp ru.mark k.2⟩
  | simulate s =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    erw [lawWith_own] at hx
    have ru := on_run self closed _ _ x hx
    obtain ⟨i, j, c⟩ := record_run self closed _ _ u h.tied x hx
    have k := tr.keep _ _ _ _ (i.sub j) ru.grows
    exact ⟨ru.good h.good, i, tr.sim _ _ _ _ _ (tr.grow _ _ _ _ h.inv ru.grows) c,
      fun l => (h.lied l).imp ru.mark k.1, fun l => (h.failed l).imp ru.mark k.2⟩
  | check s π =>
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    erw [lawWith_own] at hx
    have kept := lawWith_leaves (N.queries_kept true (N.verify s π) t) u x hx
    have ru := on_run self closed _ _ x hx
    have g := ru.good h.good
    obtain ⟨i, j, c⟩ := query_run self closed (tr.plain s π) t u h.tied x hx
    have k := tr.keep _ _ _ _ (i.sub j) ru.grows
    have v := tr.grow _ _ _ _ h.inv ru.grows
    have ch := fun (a : x.1.1 = true) new (m : ¬ x.2.2.2) => (⟨g.1, (g.2 m).1, (g.2 m).2, i, _, _, v, new, a ▸ c⟩ :
      Checked Γ N I x.1.2.log x.2.2.1 s π)
    refine ⟨g, i, by show I x.1.2.sim x.1.2.simulated _; rw [kept.1, kept.2.1]; exact v, fun l => ?_, fun l => ?_⟩
    · rcases l with l | ⟨⟨a, new⟩, no⟩
      · exact (h.lied l).imp ru.mark k.1
      · exact or_iff_not_imp_left.2 fun m => tr.lied _ _ s π (ch a new m) no
    · rcases l with l | ⟨⟨a, new⟩, no⟩
      · exact (h.failed l).imp ru.mark k.2
      · exact or_iff_not_imp_left.2 fun m => tr.failed _ _ s π (ch a new m) no
theorem traced (h0 : Good Γ (fun _ => none, False)) (X : Trier RG V S W P K α) (e : E.σ) :
    ∀ r ∈ (lawWith (ans Γ ν E) (N.ideal true X) (e, fun _ => none, False)).support, Holds Γ N I Q Q' r.1.2 r.2.2 :=
  lawWith_serve_inv (Inv := fun t (u : E.σ × Table V × Prop) => Holds Γ N I Q Q' t u.2)
    (fun c _ _ h => step self closed tr c h) X ⟨h0, ⟨nofun, nofun⟩, tr.start, False.elim, False.elim⟩
omit tr in
/-- A cell holds at most one point that o marks, so that q calls bring at most q. -/
theorem count_run {o : Z → Prop} (ho : ∀ z x x', x ∈ Γ.cell z → x' ∈ Γ.cell z → o x → o x' → x = x') {p : World RG V α} {q : ℕ}
    (hp : Law.Calls Sum.isRight p q) (e : E.σ) : ∀ r ∈ (lawWith (ans Γ ν E) p (e, fun _ => none, False)).support,
      {z | o z ∧ r.2.2.1 z ≠ none}.encard ≤ q := fun r hr => by
  refine (lawWith_grows (h := ans Γ ν E) (μ := fun u => {z | o z ∧ u.2.1 z ≠ none}.encard) (k := 1) (fun c u r hr => ?_) hp _ r hr).trans (by simp)
  rcases c with g | z
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact le_self_add
  have out := (mem_host self closed hr).2.2
  refine (Set.encard_le_encard (t := {z | o z ∧ u.2.1 z ≠ none} ∪ {x | x ∈ Γ.cell z ∧ o x}) fun x hx => ?_).trans
    ((Set.encard_union_le ..).trans (add_le_add_right ?_ _))
  · by_cases m : x ∈ Γ.cell z
    exacts [.inr ⟨m, hx.1⟩, .inl ⟨hx.1, out x m ▸ hx.2⟩]
  · simpa using Set.encard_le_one_iff.2 fun a b ha hb => ho z a b ha.1 hb.1 ha.2 hb.2
omit self closed tr in
/-- A potential with two marks. -/
theorem budget₂ {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o o' : Q → Bool} {Ψ : σ → ℝ≥0∞}
    {Inv : ℕ → σ → Prop} {δ : ℕ → ℝ≥0∞} {e : ℝ≥0∞} {q : ℕ}
    (hi : ∀ x s i, Inv i s → ∀ r ∈ (h x s).support, Inv (i + (o x).toNat) r.2)
    (hh : ∀ x s i, i + (o x).toNat ≤ q → Inv i s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ i + (o' x).toNat * e)
    {p : Prog Q R α} {n n' i : ℕ} (hp : Law.Calls o p n) (hp' : Law.Calls o' p n') (hq : i + n ≤ q) {s : σ} (hs : Inv i s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + ∑ j ∈ Finset.range n, δ (i + j) + n' * e := by
  induction p generalizing s n n' i with
  | ret a => exact (mean_pure _ _).le.trans (le_self_add.trans le_self_add)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) (hp' b hb) hq hs)
  | ask x k ih =>
    have l := hp.1
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 r.1) (hp'.2 r.1) (by omega) (hi x s i hs r hr)).trans ?_)
    rw [mean_add_const, mean_add_const]
    refine (add_le_add_left (add_le_add_left (hh x s i (by omega) hs) _) _).trans (le_of_eq ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp'.1
    rw [Nat.add_sub_cancel_left, Nat.cast_add]
    cases c : o x
    · simp; ring
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [c] at l; omega⟩
      simp only [Bool.toNat_true, Nat.cast_one, one_mul, Nat.add_sub_cancel, Finset.sum_range_succ', add_zero, add_assoc, add_comm 1]
      ring
omit self closed tr in
/-- Where only the cells that o marks can bring luck, only their calls pay for it. -/
theorem lucky_marked {ε δ γ : ℝ} {k c q q' : ℕ} (ok : Γ.Ok ν (ε + δ) γ k c) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) {o : Z → Bool}
    (rare : ∀ T z, o z = false → Γ.Ready T → ¬ Γ.Clash T → ¬ Γ.Won T → T z = none → chance (reveal ν (Γ.cell z) T)
      (fun T' => Γ.Won T' ∧ ¬ Γ.Clash T' ∧ Γ.Quiet ((Γ.cell z).toFinset.biUnion Γ.names) T T') ≤ δ) {p : World RG V α}
    (hp : Law.Calls Sum.isRight p q) (hp' : Law.Calls (Sum.elim (fun _ => false) o) p q') :
    chance (Γ.run ν E p) (·.2.2) ≤ q' * ε + bound δ γ k c q := by
  have hb : 0 ≤ bound δ γ k c q := by unfold bound; positivity
  refine chance_le_of_mean (by positivity) ?_
  simp only [Game.run, mean_map, mean_bind]
  refine mean_le _ fun u hu => ?_
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  refine (budget₂ (Ψ := fun u : (Γ.env ν E).σ => ind u.2.2) (Inv := fun i u => Game.Keeps Γ c i u.2.1 u.2.2) (q := q) (e := .ofReal ε)
    (δ := fun i => .ofReal δ + c * ((k * (c * q) : ℕ) * .ofReal γ) + ∑ j ∈ Finset.range c, ((c * i + j : ℕ) : ℝ≥0∞) * .ofReal γ)
    (ok.keeps E) (fun x u i hi h => ?_) hp hp' (i := 0) (by omega) ⟨fun _ h => (h rfl).elim, ?_, by simp [Links.tied]⟩).trans ?_
  · cases m : Sum.elim (fun _ => false) o x
    · exact le_add_right (ok.step_at E x u i hi h fun z e => rare _ z (by simpa [e] using m) h.ready)
    · refine (ok.step E x u i hi h).trans (le_of_eq ?_)
      rcases x with g | z
      · cases m
      simp only [Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul, ENNReal.ofReal_add hε hδ]; ring
  · rintro (w | ⟨z, _, _, _, a, _⟩)
    · exact ok.start w
    · exact a.ne_none rfl
  rw [add_comm (q' * ε), ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact add_le_add_left (by simpa only [ind_false, zero_add] using sum_bound hδ hγ k c q) _
omit self closed tr in
theorem ideal_marked {o : Z → Bool} {ns nv q n m : ℕ} (hs : ∀ s u, Law.Calls o (N.simulate s u) ns)
    (hv : ∀ s π, Law.Calls o (N.verify s π) nv) {X : Trier RG V S W P K α} (h : X.Fits q n m) :
    Law.Calls (Sum.elim (fun _ => false) o) (N.ideal true X) (q + ns * n + nv * m) := by
  have ow : ∀ {β : Type} {p : Prog Z V β} {n}, Law.Calls o p n → Law.Calls (Sum.elim (fun _ => false) o) (own p : World RG V β) n :=
    fun h => calls_via_one (fun z => Hop.calls_call _ le_rfl) h
  have qu : ∀ z u, Law.Calls o (N.query true z u) (1 * (o z).toNat) := fun z u => by
    unfold System.query; cases N.set u.sim z
    exacts [Law.calls_map.2 (Hop.calls_call _ (by simp)), trivial]
  simpa [System.ideal, Fin.sum_univ_three] using calls_serve (Finset.univ : Finset (Fin 3))
    ![(· matches .hash _), (· matches .simulate _), (· matches .check ..)] ![1, ns, nv] (h := N.idealHost true)
    (o' := Sum.elim (fun _ => false) o) (m := ![q, n, m]) (fun c u => by
      cases c with
      | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simp))
      | hash z => exact Law.calls_mono (ow (qu z u)) (by cases o z <;> simp [Fin.sum_univ_three])
      | simulate s => exact Law.calls_map.2 (ow (by simpa [Fin.sum_univ_three] using calls_record (hs s _) _))
      | check s π => exact Law.calls_map.2 (ow (by simpa [Fin.sum_univ_three] using calls_serve_one (k := 1) qu (hv s π) u))
      | guesses => trivial) (p := X) (fun i _ => by
      fin_cases i
      exacts [calls_less h.1 (fun c => by cases c <;> exact id),
        calls_less h.2.1 (fun c => by cases c <;> exact id), calls_less h.2.2 (fun c => by cases c <;> exact id)]) _
omit self closed tr in
/-- An event sets the mark, or passes a check that finds its answers in the last table. -/
theorem pr_le_mark_add {ε γ B : ℝ} {k c : ℕ} (ok : Γ.Ok ν ε γ k c) {p : World RG V α}
    {A : α → Prop} (check : α → Prog Z V Prop) (b : chance (Γ.run ν E p) (·.2.2) ≤ B)
    (hA : ∀ e, ∀ r ∈ (lawWith (ans Γ ν E) p (e, fun _ => none, False)).support, A r.1 → r.2.2.2 ∨ look r.2.2.1 (check r.1) = some True) :
    (rom E ν).Pr (A <$> p) ≤ B + (rom E ν).Pr (p >>= fun y => own (check y)) := by
  refine le_trans ?_ (add_le_add_left b _)
  rw [Env.Pr, Env.Pr, Env.law_map, ← Game.run_fst (Γ := Γ), ← Game.run_fst (Γ := Γ), ← mean_ind_true, ← mean_ind_true,
    mean_map, mean_map, mean_map, chance_eq, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩) ?_
  simp only [Game.run, mean_bind, mean_map, ← mean_add, lawWith_seq]
  refine mean_mono _ fun u hu => mean_mono _ fun r hr => ?_
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  by_cases a : A r.1
  swap
  · simp [ind_neg a]
  rcases hA e r hr a with m | m
  · exact (ind_le_one _).trans ((ind_pos m).ge.trans le_self_add)
  refine (ind_le_one _).trans (le_add_left (le_mean _ fun x hx => (ind_pos ?_).ge))
  erw [lawWith_own] at hx
  have key : ∀ (f : Prog Z V Prop) (u : E.σ × Table V × Prop), look u.2.1 f = some True →
      ∀ x ∈ (lawWith (host Γ ν E) f u).support, x.1 := fun f => by
    induction f with
    | ret b => intro u h x hx; cases h; rw [mem_lawWith_pure.1 hx]; trivial
    | draw => intro u h; cases h
    | ask z k ih =>
      intro u h x hx
      obtain ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨o, i, -⟩ := mem_host ok.self ok.closed hy
      rw [o.grows _ _ a] at i; cases i
      exact ih _ _ (look_mono o.grows b) x hx
  exact key _ _ m x hx
end Vrf.Vole.Sound
