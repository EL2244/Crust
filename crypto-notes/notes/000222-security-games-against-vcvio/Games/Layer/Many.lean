import Games.Layer.Cost
import Games.Layer.Keyed
import Games.Layer.Rolls
/-! A PRF under many keys, each drawn when its name is first used, is as secure as under one key, up to the number of names used. -/
open Sylvanite
namespace Games
variable {Q K N D A α σ τ : Type} {R : Q → Type}

/-- Every query meets `P`. -/
def Asks (P : Q → Prop) : Comp Q R α → Prop
  | .pure _ => True
  | .query q k => P q ∧ ∀ r, Asks P (k r)
  | .sample _ k => ∀ b, Asks P (k b)

theorem asks_true (c : Comp Q R α) : Asks (fun _ => True) c := by induction c <;> simp_all [Asks]

theorem Asks.mono {P P' : Q → Prop} (h : ∀ q, P q → P' q) {c : Comp Q R α} (hc : Asks P c) : Asks P' c := by
  induction c with
  | pure => trivial
  | query q k ih => exact ⟨h q hc.1, fun r => ih r (hc.2 r)⟩
  | sample p k ih => exact fun b => ih b (hc b)

theorem Asks.bind {β} {P : Q → Prop} {c : Comp Q R α} {f : α → Comp Q R β} (hc : Asks P c) (hf : ∀ a, Asks P (f a)) : Asks P (c.bind f) := by
  induction c with
  | pure => exact hf _
  | query q k ih => exact ⟨hc.1, fun r => ih r (hc.2 r)⟩
  | sample p k ih => exact fun b => ih b (hc b)

theorem Asks.first {β} {P : Q → Prop} {c : Comp Q R (α × β)} (hc : Asks P c) : Asks P (c.bind fun o => .pure o.1) := hc.bind fun _ => trivial

theorem Asks.sim {Q'} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop} {g : ∀ q, σ → Comp Q' R' (R q × σ)} {c : Comp Q R α} (hc : Asks P c)
    (hg : ∀ q s, P q → Asks P' (g q s)) (s) : Asks P' (c.sim g s) := by
  induction c generalizing s with
  | pure => trivial
  | query q k ih => exact (hg q s hc.1).bind fun o => ih _ (hc.2 _) _
  | sample p k ih => exact fun b => ih b (hc b) s

theorem Asks.subst {Q'} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop} {g : ∀ q, Comp Q' R' (R q)} {c : Comp Q R α} (hc : Asks P c)
    (hg : ∀ q, P q → Asks P' (g q)) : Asks P' (c.subst g) := by
  induction c with
  | pure => trivial
  | query q k ih => exact (hg q hc.1).bind fun o => ih _ (hc.2 _)
  | sample p k ih => exact fun b => ih b (hc b)

/-- Two oracles that draw alike from related states, and keep them related, give one law. -/
theorem run_rel (P : Q → Prop) (r : σ → τ → Prop) {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}
    (step : ∀ q s t, P q → r s t → ∃ (β : Type) (p : PMF β) (a : β → R q) (f : β → σ) (g : β → τ),
      h q s = p.map (fun b => (a b, f b)) ∧ h' q t = p.map (fun b => (a b, g b)) ∧ ∀ b, r (f b) (g b))
    {c : Comp Q R α} (hc : Asks P c) {s t} (hr : r s t) : (c.run h s).map Prod.fst = (c.run h' t).map Prod.fst := by
  induction c generalizing s t with
  | pure a => simp [Comp.run, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hc b) hr)
  | query q k ih =>
    obtain ⟨β, p, a, f, g, e, e', hb⟩ := step q s t hc.1 hr
    simp only [Comp.run, PMF.map_bind, e, e', PMF.bind_map]
    exact congrArg _ (funext fun b => ih _ (hc.2 _) (hb b))

theorem get_head [DecidableEq Q] (L : Log Q fun _ => A) (x y : Q) (a : A) : Log.get (⟨y, a⟩ :: L) x = if x = y then some a else L.get x := by
  split
  · subst x; exact List.dlookup_cons_eq L y a
  · exact List.dlookup_cons_ne L ⟨y, a⟩ ‹_›

/-- One step of two lazy oracles whose tables agree at the points asked. -/
theorem ro_step {Q' : Type} [DecidableEq Q] [DecidableEq Q'] (p : PMF A) (L : Log Q fun _ => A) (L' : Log Q' fun _ => A) {x x'}
    (e : L.get x = L'.get x') : ∃ (o : PMF A) (new : Bool),
      ro (fun _ => p) x L = o.map (fun a => (a, if new then ⟨x, a⟩ :: L else L)) ∧
      ro (fun _ => p) x' L' = o.map (fun a => (a, if new then ⟨x', a⟩ :: L' else L')) ∧ (new = true → L.get x = none) := by
  simp only [ro, ← e]
  cases L.get x with
  | none => exact ⟨p, true, rfl, rfl, fun _ => rfl⟩
  | some a => exact ⟨PMF.pure a, false, by simp [PMF.pure_map], by simp [PMF.pure_map], nofun⟩

variable [DecidableEq N] [DecidableEq D] [Fintype A] [Nonempty A] (key : PMF K) (F : K → D → A)

/-- `B` asks `F` under many keys by name; a key is drawn when its name is first used. The ideal game is `prfIdeal B`. -/
noncomputable def manyReal (B : Comp (N × D) (fun _ => A) α) : PMF α :=
  rom (fun _ : N => key) (B.subst fun q => .query q.1 fun k => .pure (F k q.2))

def seen (ns : List N) (n : N) : List N := if n ∈ ns then ns else ns ++ [n]

/-- The names replaced by their numbers in the order of first use. -/
def numbered (B : Comp (N × D) (fun _ => A) α) : Comp (ℕ × D) (fun _ => A) α :=
  (B.sim (fun q ns => .query ((seen ns q.1).idxOf q.1, q.2) fun a => .pure (a, seen ns q.1)) []).bind fun o => .pure o.1

/-- `B` uses at most `n` names in any run. -/
def Names (n : ℕ) (B : Comp (N × D) (fun _ => A) α) : Prop := Asks (·.1 < n) (numbered B)

/-- Random functions under the numbers below `j`, keys under the others. -/
noncomputable def mixed (j : ℕ) (q : ℕ × D) (s : Log ℕ (fun _ => K) × Log (ℕ × D) fun _ => A) :
    PMF (A × Log ℕ (fun _ => K) × Log (ℕ × D) fun _ => A) :=
  if q.1 < j then (ro (unif _) q s.2).map fun o => (o.1, s.1, o.2) else (ro (fun _ => key) q.1 s.1).map fun o => (F o.1 q.2, o.2, s.2)

noncomputable def around (j : ℕ) (q : ℕ × D) (s : Log ℕ (fun _ => K) × Log (ℕ × D) fun _ => A) :
    Comp D (fun _ => A) (A × Log ℕ (fun _ => K) × Log (ℕ × D) fun _ => A) :=
  if q.1 = j then .query q.2 fun a => .pure (a, s) else .sample (mixed key F j q s) .pure

/-- The distinguisher for one key: it passes on the queries under name number `j` and answers the others itself. -/
noncomputable def hybrid (j : ℕ) (B : Comp (N × D) (fun _ => A) α) : Comp D (fun _ => A) α :=
  ((numbered B).sim (around key F j) ([], [])).bind fun o => .pure o.1

theorem run_fst (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R (α × τ)) (s) :
    ((c.bind fun o => .pure o.1).run h s).map Prod.fst = (c.run h s).map fun o => o.1.1 := by
  simp only [run_bind, Comp.run, PMF.map_bind, PMF.pure_map]; rfl

theorem rom_numbered {O O' X : Type} [DecidableEq O] [DecidableEq O'] (p : PMF X) (φ : X → D → A) (tag : N × D → O) (tag' : ℕ × D → O')
    (same : ∀ n n' i i' d d', (n = n' ↔ i = i') → (tag (n, d) = tag (n', d') ↔ tag' (i, d) = tag' (i', d')))
    (name : ∀ q q', tag q = tag q' → q.1 = q'.1) (name' : ∀ q q', tag' q = tag' q' → q.1 = q'.1) (B : Comp (N × D) (fun _ => A) α) :
    rom (fun _ => p) ((numbered B).subst fun q => .query (tag' q) fun x => .pure (φ x q.2)) =
      rom (fun _ => p) (B.subst fun q => .query (tag q) fun x => .pure (φ x q.2)) := by
  simp only [rom, run_subst, numbered, run_fst, run_sim, PMF.map_comp, Comp.run, PMF.pure_bind]
  refine run_rel (fun _ => True) (fun u L => u.1.Nodup ∧ (∀ n ∈ u.1, ∀ d, Log.get u.2 (tag' (u.1.idxOf n, d)) = Log.get L (tag (n, d))) ∧
    (∀ n ∉ u.1, ∀ d, Log.get L (tag (n, d)) = none) ∧ ∀ i, u.1.length ≤ i → ∀ d, Log.get u.2 (tag' (i, d)) = none) ?_ (asks_true B)
    ⟨.nil, nofun, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rintro ⟨n, d⟩ ⟨ns, L'⟩ L - ⟨nd, old, new, far⟩
  dsimp only at nd old new far
  have mem : n ∈ seen ns n := by unfold seen; split <;> simp [*]
  have nd' : (seen ns n).Nodup := by unfold seen; split <;> simp_all [List.nodup_append]; exact fun a h e => ‹n ∉ ns› (e ▸ h)
  have old' : ∀ m ∈ seen ns n, ∀ d, Log.get L' (tag' ((seen ns n).idxOf m, d)) = Log.get L (tag (m, d)) := fun m hm d => by
    by_cases c : n ∈ ns
    · rw [seen, if_pos c] at hm ⊢; exact old m hm d
    · rw [seen, if_neg c]
      by_cases h : m ∈ ns
      · rw [List.idxOf_append_of_mem h]; exact old m h d
      · rw [new m h, far]; rw [List.idxOf_append_of_notMem h]; omega
  have sub : ∀ m, m ∉ seen ns n → m ∉ ns := fun m h h' => h (by unfold seen; split <;> simp [*])
  have len : ns.length ≤ (seen ns n).length := by unfold seen; split <;> simp
  obtain ⟨o, b, e', e, -⟩ := ro_step p L' L (old' n mem d)
  refine ⟨X, o, fun x => φ x d, fun x => (seen ns n, if b then ⟨tag' ((seen ns n).idxOf n, d), x⟩ :: L' else L'), fun x => if b then ⟨tag (n, d), x⟩ :: L else L,
    by rw [e']; simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl,
    by rw [e, PMF.bind_map]; rfl, fun x => ⟨nd', ?_⟩⟩
  cases b
  · exact ⟨old', fun m h => new m (sub m h), fun i h => far i (len.trans h)⟩
  · refine ⟨fun m hm d' => ?_, fun m h d' => ?_, fun i h d' => ?_⟩ <;> simp only [if_true, get_head]
    · rw [old' m hm]; exact if_congr (same _ _ _ _ _ _ ⟨fun e => by rw [e], (List.idxOf_inj hm).1⟩).symm rfl rfl
    · rw [if_neg fun e => h ((show m = n from name (m, d') (n, d) e) ▸ mem), new m (sub m h)]
    · rw [if_neg fun e => by have := name' _ _ e; have := List.idxOf_lt_length_iff.2 mem; simp at *; omega, far i (len.trans h)]

theorem hybrid_real (j) (B : Comp (ℕ × D) (fun _ => A) α) :
    prfReal key F ((B.sim (around key F j) ([], [])).bind fun o => .pure o.1) = (B.run (mixed key F j) ([], [])).map Prod.fst := by
  have ev (k s) (B : Comp (ℕ × D) (fun _ => A) α) : ((B.sim (around key F j) s).bind fun o => .pure o.1).eval (F k) =
      (B.run (fun q s => (around key F j q s).eval (F k)) s).map Prod.fst := by rw [eval_bind, eval_sim]; rfl
  have hit (k) (B : Comp (ℕ × D) (fun _ => A) α) (s t) (h : s.2 = t.2 ∧ Log.get t.1 j = some k ∧ ∀ i ≠ j, Log.get s.1 i = Log.get t.1 i) :
      (B.run (fun q s => (around key F j q s).eval (F k)) s).map Prod.fst = (B.run (mixed key F j) t).map Prod.fst := by
    refine run_rel (fun _ => True) (fun s t => s.2 = t.2 ∧ Log.get t.1 j = some k ∧ ∀ i ≠ j, Log.get s.1 i = Log.get t.1 i) ?_ (asks_true B) h
    rintro ⟨i, d⟩ ⟨L, T⟩ ⟨L', T'⟩ - ⟨e₀, hk, h⟩
    dsimp only at e₀ hk h; subst e₀
    by_cases e : i = j
    · subst e
      exact ⟨Unit, PMF.pure (), fun _ => F k d, fun _ => (L, T), fun _ => (L', T), by simp [around, Comp.eval, PMF.pure_map],
        by simp only [mixed, lt_irrefl, if_false, ro, hk, PMF.pure_map], fun _ => ⟨rfl, hk, h⟩⟩
    · simp only [around, if_neg e, Comp.eval, PMF.bind_pure, mixed]
      split
      · exact ⟨_, ro (unif _) (i, d) T, Prod.fst, fun o => (L, o.2), fun o => (L', o.2), rfl, rfl, fun _ => ⟨rfl, hk, h⟩⟩
      · obtain ⟨o, b, e₁, e₂, -⟩ := ro_step key L L' (h i e)
        refine ⟨K, o, fun x => F x d, fun x => (if b then ⟨i, x⟩ :: L else L, T), fun x => (if b then ⟨i, x⟩ :: L' else L', T), by rw [e₁, PMF.map_comp]; rfl, by rw [e₂, PMF.map_comp]; rfl, fun x => ⟨rfl, ?_⟩⟩
        cases b
        · exact ⟨hk, h⟩
        · exact ⟨by simp only [if_true, get_head, if_neg (Ne.symm e), hk], fun i' h' => by simp only [if_true, get_head, h i' h']⟩
  simp only [prfReal, ev]
  suffices ∀ s : Log ℕ (fun _ => K) × Log (ℕ × D) fun _ => A, Log.get s.1 j = none → (key.bind fun k =>
    (B.run (fun q s => (around key F j q s).eval (F k)) s).map Prod.fst) = (B.run (mixed key F j) s).map Prod.fst from this _ rfl
  induction B with
  | pure a => intro s _; simp [Comp.run, PMF.pure_map]
  | sample p c ih => intro s h; simp only [Comp.run, PMF.map_bind, ← ih _ s h]; exact PMF.bind_comm ..
  | query q c ih =>
    intro s h
    simp only [Comp.run, PMF.map_bind]
    by_cases e : q.1 = j
    · have e₁ (k) : (around key F j q s).eval (F k) = PMF.pure (F k q.2, s) := by rw [around, if_pos e]; rfl
      have e₂ : mixed key F j q s = key.map fun k => (F k q.2, ⟨j, k⟩ :: s.1, s.2) := by
        subst e; simp only [mixed, lt_irrefl, if_false, ro, h, PMF.map_comp]; rfl
      simp only [e₁, e₂, PMF.pure_bind, PMF.bind_map]
      exact congrArg _ (funext fun k => hit k _ _ _ ⟨rfl, by simp [get_head], fun i h => by simp [get_head, h]⟩)
    · have e₁ (k) : (around key F j q s).eval (F k) = mixed key F j q s := by rw [around, if_neg e]; exact PMF.bind_pure _
      simp only [e₁]
      rw [PMF.bind_comm, mixed]
      split
      · simp only [PMF.bind_map]; exact congrArg _ (funext fun o => ih _ _ h)
      · obtain ⟨o, b, e₁, -⟩ := ro_step key s.1 s.1 (x := q.1) rfl
        simp only [e₁, PMF.bind_map]
        refine congrArg _ (funext fun x => ih _ _ ?_)
        cases b
        exacts [h, (get_head ..).trans ((if_neg (Ne.symm e)).trans h)]

theorem hybrid_ideal (j) (B : Comp (ℕ × D) (fun _ => A) α) :
    prfIdeal ((B.sim (around key F j) ([], [])).bind fun o => .pure o.1) = (B.run (mixed key F (j + 1)) ([], [])).map Prod.fst := by
  simp only [prfIdeal, rom, run_fst, run_sim, PMF.map_comp]
  refine run_rel (fun _ => True) (fun u t => u.1.1 = t.1 ∧ (∀ d, Log.get t.2 (j, d) = Log.get u.2 d) ∧
    ∀ q : ℕ × D, q.1 ≠ j → Log.get u.1.2 q = Log.get t.2 q) ?_ (asks_true B) ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  rintro ⟨i, d⟩ ⟨⟨L, T⟩, U⟩ ⟨L', T'⟩ - ⟨e₀, hj, h⟩
  dsimp only at e₀ hj h; subst e₀
  by_cases e : i = j
  · subst e
    obtain ⟨o, b, e₁, e₂, -⟩ := ro_step (PMF.uniformOfFintype A) T' U (hj d)
    refine ⟨A, o, id, fun a => ((L, T), if b then ⟨d, a⟩ :: U else U), fun a => (L, if b then ⟨(i, d), a⟩ :: T' else T'), ?_, ?_, fun a => ⟨rfl, ?_⟩⟩
    · simp only [around, if_true, Comp.run]; erw [e₂]; simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]; rfl
    · simp only [mixed, Nat.lt_succ_self, if_true]; erw [e₁]; rw [PMF.map_comp]; rfl
    · cases b
      · exact ⟨hj, h⟩
      · exact ⟨fun d' => by simp [get_head, hj], fun q hq => by simp only [if_true, get_head, if_neg fun c : q = (i, d) => hq (c ▸ rfl), h q hq]⟩
  · simp only [around, if_neg e, Comp.run, mixed, show i < j + 1 ↔ i < j by omega, PMF.map_bind, PMF.pure_map]
    split
    · obtain ⟨o, b, e₁, e₂, -⟩ := ro_step (PMF.uniformOfFintype A) T T' (h (i, d) e)
      refine ⟨A, o, id, fun a => ((L, if b then ⟨(i, d), a⟩ :: T else T), U), fun a => (L, if b then ⟨(i, d), a⟩ :: T' else T'), ?_, ?_, fun a => ⟨rfl, ?_⟩⟩
      · erw [e₁]; simp only [PMF.bind_map]; rfl
      · erw [e₂]; rw [PMF.map_comp]; rfl
      · cases b
        · exact ⟨hj, h⟩
        · exact ⟨fun d' => by simp [get_head, hj, Ne.symm e], fun q hq => by simp only [if_true, get_head, h q hq]⟩
    · exact ⟨_, ro (fun _ => key) i L, fun o => F o.1 d, fun o => ((o.2, T), U), fun o => (o.2, T'), by simp only [PMF.bind_map]; rfl, rfl, fun _ => ⟨rfl, hj, h⟩⟩

/-- The advantage under many keys is the sum of `n` advantages under one key. -/
theorem many_eq (B : Comp (N × D) (fun _ => A) Bool) {n} (h : Names n B) :
    (manyReal key F B true).toReal - (prfIdeal B true).toReal =
      ∑ j ∈ Finset.range n, ((prfReal key F (hybrid key F j B) true).toReal - (prfIdeal (hybrid key F j B) true).toReal) := by
  have first : manyReal key F B = ((numbered B).run (mixed key F 0) ([], [])).map Prod.fst := by
    rw [manyReal, ← rom_numbered key F Prod.fst Prod.fst (fun _ _ _ _ _ _ => id) (fun _ _ => id) fun _ _ => id, rom, run_subst]
    refine run_rel (fun _ => True) (fun L s => s.1 = L) ?_ (asks_true _) rfl
    rintro q _ s - rfl
    exact ⟨_, ro (fun _ => key) q.1 s.1, fun o => F o.1 q.2, Prod.snd, _, rfl, rfl, fun _ => rfl⟩
  have last : prfIdeal B = ((numbered B).run (mixed key F n) ([], [])).map Prod.fst := by
    have := rom_numbered (PMF.uniformOfFintype A) (fun a _ => a) id id (fun _ _ _ _ _ _ h => by simp [h]) (fun _ _ => congrArg _) (fun _ _ => congrArg _) B
    erw [subst_ask, subst_ask] at this
    refine this.symm.trans (run_rel (fun q : ℕ × D => q.1 < n) (fun L s => s.2 = L) ?_ h rfl)
    rintro q _ s lt rfl
    exact ⟨_, ro (unif _) q s.2, Prod.fst, Prod.snd, _, (PMF.map_id _).symm, if_pos lt, fun _ => rfl⟩
  simp only [hybrid, hybrid_real, hybrid_ideal]
  rw [Finset.sum_range_sub', first, last]

theorem cost_sim' {Q'} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ} {g : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hg : ∀ q s, (g q s).Cost w' (w q)) {c : Comp Q R α} {n} (h : c.Cost w n) (s) : (c.sim g s).Cost w' n := by
  simpa using cost_sim 0 (by simpa using hg) h h s

/-- Each distinguisher asks no more often than `B`. -/
theorem hybrid_cost {B : Comp (N × D) (fun _ => A) α} {q} (h : B.QBound q) (j) : (hybrid key F j B).QBound q := by
  have one : (numbered B).QBound q := by
    refine (cost_map ..).2 (cost_sim' (fun _ _ => ?_) h _)
    exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
  refine (cost_map ..).2 (cost_sim' (fun q s => ?_) one _)
  unfold around; split
  exacts [cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, .sample _ _ _ fun _ => .pure _ _]

theorem rolled_ro [DecidableEq Q] {p : ∀ q, PMF (R q)} (h : ∀ q, Rolled (p q)) (q L) : Rolled (ro p q L) := by
  unfold ro; split
  exacts [.pure _, (h q).map _]

/-- It rolls dice if `B` does and dice can draw the key. -/
theorem hybrid_rolls (hk : Rolled key) {B : Comp (N × D) (fun _ => A) α} (h : Rolls B) (j) : Rolls (hybrid key F j B) := by
  refine (Rolls.sim ((h.sim (fun _ _ => .query _ fun _ => .pure _) _).bind fun _ => .pure _) (fun q s => ?_) _).bind fun _ => .pure _
  unfold around mixed; split
  · exact .query _ fun _ => .pure _
  · split <;> refine .sample ((rolled_ro (fun _ => ?_) _ _).map _) .pure
    exacts [.unif _, hk]

theorem names_of (B : Comp (N × D) (fun _ => A) α) (n) (I : List N → Comp (N × D) (fun _ => A) α → Prop)
    (ask : ∀ ns q k, I ns (.query q k) → (seen ns q.1).length ≤ n ∧ ∀ a, I (seen ns q.1) (k a))
    (draw : ∀ ns β (p : PMF β) k, I ns (.sample p k) → ∀ b, I ns (k b)) (h : I [] B) : Names n B := by
  unfold Names numbered
  generalize [] = ns at h ⊢
  induction B generalizing ns with
  | pure => trivial
  | sample p k ih => exact fun b => ih b _ (draw _ _ _ _ h b)
  | query q k ih =>
    refine ⟨(List.idxOf_lt_length_iff.2 ?_).trans_le (ask _ _ _ h).1, fun a => ih a _ ((ask _ _ _ h).2 a)⟩
    unfold seen; split <;> simp [*]

/-- `q` queries use at most `q` names. -/
theorem names_of_cost {B : Comp (N × D) (fun _ => A) α} {q} (h : B.QBound q) : Names q B := by
  refine names_of B q (fun ns c => ∃ m, ns.length + m ≤ q ∧ c.QBound m) ?_ (fun _ _ _ _ ⟨m, le, h⟩ b => ⟨m, le, cost_sample.1 h b⟩) ⟨q, by simp, h⟩
  rintro ns x k ⟨m, le, h⟩
  have : (seen ns x.1).length ≤ ns.length + 1 := by unfold seen; split <;> simp
  have := (cost_query.1 h).1
  exact ⟨by omega, fun a => ⟨m - 1, by omega, (cost_query.1 h).2 a⟩⟩

/-- Names from a set `S` are at most as many as `S` has. -/
theorem names_of_set (S : Finset N) {B : Comp (N × D) (fun _ => A) α} (h : Asks (·.1 ∈ S) B) : Names S.card B := by
  refine names_of B _ (fun ns c => ns.Nodup ∧ (∀ n ∈ ns, n ∈ S) ∧ Asks (·.1 ∈ S) c) ?_ (fun _ _ _ _ h b => ⟨h.1, h.2.1, h.2.2 b⟩) ⟨.nil, nofun, h⟩
  rintro ns x k ⟨nd, sub, hx, h⟩
  have nd' : (seen ns x.1).Nodup := by unfold seen; split <;> simp_all [List.nodup_append]; exact fun a h e => ‹x.1 ∉ ns› (e ▸ h)
  have sub' : ∀ n ∈ seen ns x.1, n ∈ S := by unfold seen; split <;> simp_all [or_imp]
  exact ⟨by rw [← List.toFinset_card_of_nodup nd']; exact Finset.card_le_card fun n h => sub' n (List.mem_toFinset.1 h), fun a => ⟨nd', sub', h a⟩⟩

end Games
