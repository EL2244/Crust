import Vrf.Transparency.Proof.Cascade.SimHosts
/-! # The worlds part only at a guess in time, or at a collision -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
variable {Q J α β : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}
  {tag : Fin N → S.PK → J} {μ : PMF S.In} {g : (x : Q) → R x} {k : Fin N → S.PK} {sk : Fin N → S.SK}
  {X X' : Fin N × S.In → Prop} {u u' u'' : Ghost S N asked J × Prop × Prop}

theorem From.same {pt : Fin N × S.In → Cell S J} {W x n y y'} (f : From pt W (.inl x) n y) (f' : From pt W (.inl x) n y') : y = y' := by
  generalize e : Sum.inl x = o at f f'
  induction f generalizing y' with
  | name x => cases f'; rfl
  | next h _ w ih =>
    cases f' with
    | next h' f' w' => exact Option.some.inj (w.symm.trans (ih e f' ▸ w'))
    | drawn => cases e
  | drawn => cases e
variable (tag μ g k sk) in
abbrev dim (c) (u : Ghost S N asked J × Prop × Prop) := shadow tag μ g k sk (.inl c) u
theorem dim_left (p : Prog _ (Below S N asked J) α) (u : Ghost S N asked J × Prop × Prop) :
    lawWith (shadow tag μ g k sk) (left p) u = lawWith (dim tag μ g k sk) p u := by
  rw [Core.left, lawWith_via]; simp only [lawWith_call]
theorem dim_low {p : Prog _ (Below S N asked J) α} {r} (m : r ∈ (lawWith (dim tag μ g k sk) p u).support) :
    (r.1, r.2.1) ∈ (lawWith (low μ g) p u.1).support ∧ r.2.2.2 = u.2.2 := by
  refine ⟨?_, lawWith_inv (Inv := (·.2.2 = u.2.2)) (fun c v e r m => ?_) p rfl r m⟩
  · rw [← lawWith_abs (h := dim tag μ g k sk) Prod.fst (fun c v => ?_) p u]
    · exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩
    · rcases c with c | z <;> exact (PMF.map_comp ..).trans (PMF.map_id _)
  · rcases c with c | z <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;> exact e
variable (tag g k sk) in
/-- The first flag is set only at the point of an entry in `X` that is hidden. -/
def Quiet (X : Fin N × S.In → Prop) (u u' : Ghost S N asked J × Prop × Prop) : Prop :=
  u'.2.1 → u.2.1 ∨ ∃ e, X e ∧ point tag g k sk e ∈ u.1.2.2.map (point tag g k sk)
theorem Quiet.trans (a : Quiet tag g k sk X u u') (s : u'.1.2.2 = u.1.2.2) (b : Quiet tag g k sk X' u' u'') {Y : _ → Prop}
    (i : ∀ e, X e → Y e) (i' : ∀ e, X' e → Y e) : Quiet tag g k sk Y u u'' := fun d => (b d).elim
  (fun d => (a d).imp_right fun ⟨e, x, m⟩ => ⟨e, i e x, m⟩) fun ⟨e, x, m⟩ => .inr ⟨e, i' e x, s ▸ m⟩
theorem quiet_ask {c r} (m : r ∈ (lawWith (dim tag μ g k sk) (ask asked c) u).support) : Quiet tag g k sk X u r.2 := by
  simp only [ask, Core.left, Core.right, via_call, lawWith_call, shadow] at m
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inl
variable (plain : ∀ pk k x, NoDraw (S.eval pk k x))
include plain
theorem quiet_step (h : Held k sk (bare u.1.1)) {a j y r} (m : r ∈ (lawWith (dim tag μ g k sk) (step asked tag k a j y) u).support) :
    Quiet tag g k sk (· = (j, y)) u r.2 := by
  obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨r₃, m₃, rfl⟩ := mem_lawWith_map.1 m
  obtain ⟨e₁, -, -, v⟩ := ext_ask (tag := tag) (X := fun _ => True) h (dim_low m₁).1 fun _ b => absurd trivial b
  have v : r₁.1 = value g k sk (j, y) := by
    simpa only [System.host, fixed_map, fixed_output (asked := asked) g plain h (j, y), show u.1.1.1 = (bare u.1.1).1 from rfl,
      show u.1.1.2.1 = (bare u.1.1).2 from rfl, PMF.pure_map, PMF.mem_support_pure_iff] using v
  have s₂ : r₂.2.1.2.2 = r₁.2.1.2.2 := congrArg (·.2.2) (mem_hash (dim_low m₂).1).1
  have q₂ : Quiet tag g k sk (· = (j, y)) r₁.2 r₂.2 := by
    simp only [Core.right, via_call, lawWith_call, shadow] at m₂
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
    exact fun d => d.imp_right fun d => ⟨_, rfl, by have := d.1; rwa [v] at this⟩
  have q₃ : Quiet tag g k sk (· = (j, y)) r₂.2 r₃.2 := by
    rcases a with _ | a
    · obtain rfl := mem_lawWith_pure.1 m₃; exact .inl
    · obtain ⟨r₄, m₄, rfl⟩ := mem_lawWith_map.1 m₃; exact quiet_ask m₄
  exact ((quiet_ask m₁).trans e₁.same q₂ (fun _ => id) fun _ => id).trans (s₂.trans e₁.same) q₃ (fun _ => id) fun _ => id
theorem quiet_chain (h : Held k sk (bare u.1.1)) {a x n r} (le : n ≤ N)
    (m : r ∈ (lawWith (dim tag μ g k sk) (chain asked tag k a x n) u).support) :
    Quiet tag g k sk (fun e => e.1 < n ∧ From (point tag g k sk) r.2.1.2.1 (.inl x) e.1 e.2) u r.2 := by
  induction n generalizing r with
  | zero => obtain rfl := mem_lawWith_pure.1 m; exact .inl
  | succ n ih =>
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    rw [dif_pos (show n < N from le)] at m
    obtain ⟨r₂, m₂, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e₁, f⟩ := ext_chain plain h (Nat.le_of_succ_le le) (dim_low m₁).1
    obtain ⟨e₂, -⟩ := ext_step plain e₁.held (dim_low m₂).1
    exact (ih (by omega) m₁).trans e₁.same (quiet_step plain e₁.held m₂) (fun e b => ⟨by omega, b.2.mono e₂.grown⟩)
      fun e b => b ▸ ⟨Nat.lt_succ_self n, f.mono e₂.grown⟩
theorem quiet_all (h : Held k sk (bare u.1.1)) {a j} {ys : List S.In} {r}
    (m : r ∈ (lawWith (dim tag μ g k sk) (ys.mapM (step asked tag k a j)) u).support) : Quiet tag g k sk (·.1 = j) u r.2 := by
  induction ys generalizing u r with
  | nil => obtain rfl := mem_lawWith_pure.1 m; exact .inl
  | cons y ys ih =>
    rw [List.mapM_cons] at m
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
    obtain rfl := mem_lawWith_pure.1 m
    obtain ⟨e₁, -⟩ := ext_step plain h (dim_low m₁).1
    exact (quiet_step plain h m₁).trans e₁.same (ih e₁.held m₂) (fun e b => b ▸ rfl) fun _ => id
omit plain

variable (tag g k sk) in
/-- `all` lists insertions that were hidden, and `left` those among them that may still be. -/
structure Sound (gen : Fin N) (named looked : List S.In) (stolen : List (Fin N)) (labels : List S.In) (all left : List (S.In × Fin N × S.In))
    (u : Ghost S N asked J × Prop × Prop) : Prop where
  held : Held k sk (bare u.1.1)
  dom : ∀ e, u.1.2.1 (.inl (point tag g k sk e)) ≠ none → u.2.2 ∨ ¬ Fresh (log u.1) e ∨ e ∈ u.1.2.2
  later : ∀ e, gen < e.1 → Fresh (log u.1) e
  now : ∀ e, e.1 = gen → ¬ Fresh (log u.1) e → gen ∈ stolen ∨ ∃ x, From (point tag g k sk) u.1.2.1 (.inl x) e.1 e.2 ∧ (x ∈ named ∨ x ∈ looked)
  labels : ∀ y ∈ labels, ∃ x ∈ named, From (point tag g k sk) u.1.2.1 (.inl x) (gen + 1) y
  made : ∀ r ∈ all, r.1 ∈ named ∧ r.2.1 ≤ gen ∧ (∀ r' ∈ all, r'.1 = r.1 → r'.2.1 = r.2.1) ∧
    ∃ y, From (point tag g k sk) u.1.2.1 (.inl r.1) r.2.1 y ∧ u.1.2.1 (.inl (point tag g k sk (r.2.1, y))) = some r.2.2
  sub : left ⊆ all
  orig : ∀ e ∈ u.1.2.2, ∃ r ∈ left, r.2.1 = e.1 ∧ From (point tag g k sk) u.1.2.1 (.inl r.1) e.1 e.2
  secret : OneToOne u.1.2.1 → ¬ u.2.1 ∧ ∀ e ∈ u.1.2.2, Fresh (log u.1) e
variable (inj : Injective fun j => tag j (k j)) {gen gen' : Fin N} {named looked named' looked' labels labels' : List S.In}
  {stolen stolen' : List (Fin N)} {all all' left left' : List (S.In × Fin N × S.In)}
include inj
theorem point_inj {e e'} (p : point tag g k sk e = point tag g k sk e') : e = e' := Prod.ext (inj (congrArg (·.1) p)) (congrArg (·.2.1) p)
theorem Sound.ext (G : Sound tag g k sk gen named looked stolen labels all left u) (e : Ext tag g k sk X u.1 u'.1) (w : u'.2.2 = u.2.2)
    (q : Quiet tag g k sk X' u u') (i : ∀ e, X e → X' e) (le : gen ≤ gen') (sub : named ⊆ named') (later : ∀ e, X e → e.1 ≤ gen')
    (now : ∀ a, a.1 = gen' → ¬ Fresh (log u'.1) a → gen' ∈ stolen' ∨
      ∃ x, From (point tag g k sk) u'.1.2.1 (.inl x) a.1 a.2 ∧ (x ∈ named' ∨ x ∈ looked'))
    (labels : ∀ y ∈ labels', ∃ x ∈ named', From (point tag g k sk) u'.1.2.1 (.inl x) (gen' + 1) y)
    (miss : OneToOne u'.1.2.1 → ∀ a ∈ u.1.2.2, ¬ X' a) : Sound tag g k sk gen' named' looked' stolen' labels' all left u' where
  held := e.held
  dom a b := (e.dom _ b).elim (fun b => (G.dom a b).imp (w ▸ id) (.imp (mt (e.back a)) (e.same ▸ id)))
    fun ⟨_, p, f⟩ => .inr (.inl (point_inj inj p ▸ f))
  later a l := e.keep a (fun x => (later a x).not_gt l) (G.later a (le.trans_lt l))
  now := now
  labels := labels
  made r m := let ⟨a, b, c, y, f, v⟩ := G.made r m; ⟨sub a, b.trans le, c, y, f.mono e.grown, e.grown _ _ v⟩
  sub := G.sub
  orig a m := let ⟨r, b, c, f⟩ := G.orig a (e.same ▸ m); ⟨r, b, c, f.mono e.grown⟩
  secret o := let s := G.secret (o.of_grown e.grown)
    ⟨fun d => (q d).elim s.1 fun ⟨a, x, m⟩ => let ⟨a', m, p⟩ := List.mem_map.1 m; miss o a' m (point_inj inj p ▸ x),
      fun a m => e.keep a (mt (i a) (miss o a (e.same ▸ m))) (s.2 a (e.same ▸ m))⟩
include plain
/-- A chain for a name with no hidden insertion below generation `n`. -/
theorem Sound.chain (G : Sound tag g k sk gen named looked stolen labels all left u) {a x r} {n : ℕ} (le : n ≤ gen.val + 1)
    (m : r ∈ (lawWith (shadow tag μ g k sk) (Core.left (chain asked tag k a x n)) u).support) (free : ∀ s ∈ left, s.1 = x → n ≤ s.2.1)
    (b : named ⊆ named') (b' : looked ⊆ looked') (c : n ≤ gen ∨ x ∈ named' ∨ x ∈ looked') :
    Sound tag g k sk gen named' looked' stolen labels all left r.2 ∧ From (point tag g k sk) r.2.1.2.1 (.inl x) n (last x r.1) := by
  rw [dim_left] at m
  have le' : n ≤ N := le.trans gen.2
  obtain ⟨e, f⟩ := ext_chain plain G.held le' (dim_low m).1
  refine ⟨G.ext inj e (dim_low m).2 (quiet_chain plain G.held le' m) (fun _ => id) le_rfl b
    (fun e x => Fin.le_def.2 (by have := x.1; omega)) (fun z l f => ?_)
    (fun y m => let ⟨x, a, f⟩ := G.labels y m; ⟨x, b a, f.mono e.grown⟩) fun i z m p => ?_, f⟩
  · by_cases p : z.1 < n ∧ From (point tag g k sk) r.2.1.2.1 (.inl x) z.1 z.2
    · exact .inr ⟨_, p.2, c.resolve_left fun c => by have := p.1; rw [l] at this; omega⟩
    · exact (G.now z l (mt (e.keep z p) f)).imp_right fun ⟨o, f, w⟩ => ⟨o, f.mono e.grown, w.imp (@b o) (@b' o)⟩
  · obtain ⟨s, ms, es, f⟩ := G.orig z m
    exact (free s ms (Sum.inl.inj ((f.mono e.grown).unique (fun _ => rfl) i p.2))).not_gt (es ▸ p.1)
theorem Sound.tell (news : List (S.In × Fin N × S.In)) (G : Sound tag g k sk gen named looked stolen labels all left u) (sub : news ⊆ all)
    (rest : ∀ s ∈ left, s ∈ news ∨ s ∈ left') (sub' : left' ⊆ all) :
    ∀ r ∈ (lawWith (shadow tag μ g k sk) (tell asked tag k news) u).support, Sound tag g k sk gen named looked stolen labels all left' r.2 := by
  induction news generalizing u left with
  | nil =>
    intro r m
    obtain rfl := mem_lawWith_pure.1 m
    exact { G with sub := sub', orig := fun e m => let ⟨s, a, b⟩ := G.orig e m; ⟨s, (rest s a).resolve_left nofun, b⟩ }
  | cons s news ih =>
    intro r m
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨sn, sg, so, -⟩ := G.made s (sub (.head _))
    obtain ⟨G₁, f⟩ := G.chain plain inj (Nat.le_succ_of_le sg) m₁ (fun s' m e => (congrArg Fin.val (so s' (G.sub m) e)).ge)
      (List.Subset.refl _) (List.Subset.refl _) (.inl sg)
    obtain ⟨-, -, -, y, f', v⟩ := G₁.made s (sub (.head _))
    obtain rfl := f.same f'
    rw [lawWith_call] at m₂
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m₂
    have keep {e} (m : e ∈ r₁.2.1.2.2.filter (point tag g k sk · ≠ point tag g k sk (s.2.1, last s.1 r₁.1))) :
        e ∈ r₁.2.1.2.2 ∧ e ≠ (s.2.1, last s.1 r₁.1) := ⟨(List.mem_filter.1 m).1, fun q => by simpa [q] using (List.mem_filter.1 m).2⟩
    refine ih (left := left.filter (· ≠ s)) ?_ (fun _ m => sub (.tail _ m)) (fun s' m => ?_) r m
    swap
    · obtain ⟨a, b⟩ := List.mem_filter.1 m
      exact (rest s' a).imp_left fun m => (List.mem_cons.1 m).resolve_left (by simpa using b)
    refine { G₁ with
      dom := fun e p => ?_, later := fun e l => fresh_output.2 ⟨G₁.later e l, fun q => sg.not_gt (by rwa [q] at l)⟩, now := fun e l n => ?_,
      sub := fun _ m => G.sub (List.mem_filter.1 m).1, orig := fun e m => ?_,
      secret := fun o => ⟨fun d => d.elim (G₁.secret o).1 fun d => d.1 v, fun e m => fresh_output.2 ⟨(G₁.secret o).2 e (keep m).1, (keep m).2⟩⟩ }
    · by_cases q : e = (s.2.1, last s.1 r₁.1)
      · exact .inr (.inl fun f => (fresh_output.1 f).2 q)
      · exact (G₁.dom e p).imp_right (.imp (mt fun f => (fresh_output.1 f).1) fun m =>
          List.mem_filter.2 ⟨m, by simpa using mt (point_inj inj) q⟩)
    · by_cases q : e = (s.2.1, last s.1 r₁.1)
      · exact .inr ⟨s.1, by subst q; exact f, .inl sn⟩
      · exact G₁.now e l fun f => n (fresh_output.2 ⟨f, q⟩)
    · obtain ⟨s', a, b, c⟩ := G₁.orig e (keep m).1
      refine ⟨s', List.mem_filter.2 ⟨a, decide_eq_true fun q => (keep m).2 ?_⟩, b, c⟩
      subst q
      exact Prod.ext b.symm (c.same (b ▸ f))
omit inj plain in
theorem Sound.shrink (G : Sound tag g k sk gen named looked stolen labels all left u) : Sound tag g k sk gen named looked stolen labels left left u :=
  { G with sub := fun _ => id, made := fun r m => let ⟨a, b, c, d⟩ := G.made r (G.sub m); ⟨a, b, fun r' m => c r' (G.sub m), d⟩ }
theorem sound_mid (c) (t : Desk S.In N × List S.In) (u : Ghost S N asked J × Prop × Prop)
    (G : Sound tag g k sk t.1.gen t.1.named t.1.looked t.1.stolen t.2 t.1.secret t.1.secret u) :
    ∀ r ∈ (lawWith (shadow tag μ g k sk) (mid asked tag k c t) u).support,
      Sound tag g k sk r.1.2.1.gen r.1.2.1.named r.1.2.1.looked r.1.2.1.stolen r.1.2.2 r.1.2.1.secret r.1.2.1.secret r.2 := by
  intro r m
  have grow {W'} (w : Grown u.1.2.1 W') : (∀ e, e.1 = t.1.gen → ¬ Fresh (log u.1) e → t.1.gen ∈ t.1.stolen ∨
      ∃ x, From (point tag g k sk) W' (.inl x) e.1 e.2 ∧ (x ∈ t.1.named ∨ x ∈ t.1.looked)) :=
    fun e l f => (G.now e l f).imp_right fun ⟨o, f, q⟩ => ⟨o, f.mono w, q⟩
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [mid] at m
  · obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    simp only [Core.left, via_call, lawWith_call, shadow, ghost, System.host, fixed_map, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at m'
    exact m' ▸ G
  · obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    rw [lawWith_call] at m'
    obtain ⟨r, m'', rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    obtain ⟨s, w⟩ := mem_hash (z := z) (u := u.1) (by simpa only [Core.right, via_call, lawWith_call] using m'')
    rw [s] at w ⊢
    have names {e} (p : z = point tag g k sk e) (f : Fresh (log u.1) e) : Names g k sk u.1.1 z := ⟨e.1, by rw [p]; exact ⟨f, rfl⟩⟩
    refine { G with
      dom := fun e p => ?_, now := grow w, labels := fun y m => let ⟨o, q, f⟩ := G.labels y m; ⟨o, q, f.mono w⟩,
      made := fun r m => let ⟨a, b, c, y, f, v⟩ := G.made r m; ⟨a, b, c, y, f.mono w, w _ _ v⟩,
      orig := fun e m => let ⟨r, a, b, f⟩ := G.orig e m; ⟨r, a, b, f.mono w⟩,
      secret := fun i => let s := G.secret (i.of_grown w); ⟨fun d => d.elim s.1 fun d =>
        let ⟨e, m, p⟩ := List.mem_map.1 d.1; d.2 (.inr (names p.symm (s.2 e m))), s.2⟩ }
    by_cases q : z = point tag g k sk e
    · exact (Classical.em _).imp (fun f => .inr (names q f)) .inl
    · exact (G.dom e fun w => p ((put_ne (by simpa using Ne.symm q)).trans w)).imp_left .inl
  · split_ifs at m with q q'
    · obtain rfl := mem_lawWith_pure.1 m; exact G
    · obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
      obtain ⟨G₁, f⟩ := G.chain plain inj le_rfl m' (fun s m e => absurd (e ▸ (G.made s m).1) q) (List.subset_cons_self ..)
        (List.Subset.refl _) (.inr (.inl (.head _)))
      exact { G₁ with labels := fun y m => (List.mem_append.1 m).elim (G₁.labels y) fun m =>
        ⟨x, .head _, by rw [List.mem_singleton.1 m]; exact f⟩ }
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨G₁, f⟩ := G.chain plain inj (Nat.le_succ _) m₁ (fun s m e => absurd (e ▸ (G.made s m).1) q) (List.Subset.refl _)
      (List.Subset.refl _) (.inl le_rfl)
    rw [lawWith_call] at m₂
    obtain ⟨r, m'', rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
    obtain ⟨s, w⟩ := mem_hash (z := point tag g k sk (t.1.gen, last x r₁.1)) (u := r₁.2.1)
      (by simpa only [Core.right, via_call, lawWith_call] using m'')
    have v : r.2.2.1 (.inl (point tag g k sk (t.1.gen, last x r₁.1))) = some r.1 := by rw [s]; exact put_self ..
    have es : r.2.1 = r₁.2.1.1 := by rw [s]
    refine {
      held := es ▸ G₁.held, dom := fun e p => ?_, later := fun e l => show Fresh r.2.1.2.2 e from es ▸ G₁.later e l,
      now := fun e l n => (G₁.now e l fun f => n (show Fresh r.2.1.2.2 e from es ▸ f)).imp_right fun ⟨o, f, q⟩ =>
        ⟨o, f.mono w, q.imp_left (.tail _)⟩,
      labels := fun y m => (List.mem_append.1 m).elim (fun m => let ⟨o, q, f⟩ := G₁.labels y m; ⟨o, .tail _ q, f.mono w⟩) fun m =>
        ⟨x, .head _, by rw [List.mem_singleton.1 m]; exact .next t.1.gen.2 (f.mono w) v⟩,
      made := List.forall_mem_cons.2 ⟨⟨.head _, le_rfl, List.forall_mem_cons.2 ⟨fun _ => rfl, fun s m (e : s.1 = x) => absurd (e ▸ (G.made s m).1) q⟩,
        _, f.mono w, v⟩, fun s m => let ⟨a, b, c, y, f, v⟩ := G₁.made s m
          ⟨.tail _ a, b, List.forall_mem_cons.2 ⟨fun (e : x = s.1) => absurd (e ▸ a) q, c⟩, y, f.mono w, w _ _ v⟩⟩,
      sub := fun _ => id,
      orig := List.forall_mem_cons.2 ⟨⟨_, .head _, rfl, f.mono w⟩, fun e m => let ⟨s, a, b, f⟩ := G₁.orig e m; ⟨s, .tail _ a, b, f.mono w⟩⟩,
      secret := fun i => ?_ }
    · by_cases a : e = (t.1.gen, last x r₁.1)
      · exact .inr (.inr (a ▸ .head _))
      · refine (G₁.dom e fun w => p ?_).imp_right (.imp (fun n f => n (show Fresh r₁.2.1.1.2.2 e from es ▸ show Fresh r.2.1.2.2 e from f)) (.tail _))
        show r.2.2.1 _ = none
        rw [s]; exact (put_ne (by simpa using mt (point_inj inj) a)).trans w
    have i := i.of_grown w
    have fresh : Fresh (log r₁.2.1) (t.1.gen, last x r₁.1) := by_contra fun n => by
      obtain ⟨o, f', p⟩ := (G₁.now _ rfl n).resolve_left (mt .inr q')
      rw [Sum.inl.inj (f'.unique (fun _ => rfl) i f)] at p
      exact p.elim q (mt .inl q')
    refine ⟨fun d => d.elim (G₁.secret i).1 fun d => (G₁.dom _ d.1).elim d.2 (·.elim (· fresh) fun m => ?_),
      fun e m => show Fresh r.2.1.2.2 e from es ▸ (List.forall_mem_cons.2 ⟨fresh, (G₁.secret i).2⟩ e m)⟩
    obtain ⟨s, a, -, f'⟩ := G₁.orig _ m
    exact q (Sum.inl.inj (f'.unique (fun _ => rfl) i f) ▸ (G.made s a).1)
  · obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, rfl⟩ := mem_lawWith_map.1 m
    have G₁ := G.tell plain inj _ (left' := t.1.secret.filter (·.1 ≠ x)) List.filter_sublist.subset
      (fun s m => by by_cases q : s.1 = x <;> simp [m, q]) List.filter_sublist.subset r₁ m₁
    exact (G₁.chain plain inj le_rfl m₂ (fun s m e => by simp [e] at m) (List.Subset.refl _) (List.subset_cons_self ..)
      (.inr (.inr (.head _)))).1.shrink
  · split_ifs at m with q
    swap; · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    rw [dim_left] at m'
    obtain ⟨e, w⟩ := ext_all plain G.held (dim_low m').1
    refine G.ext inj e (dim_low m').2 (quiet_all plain G.held m') (fun _ => And.left) (Nat.le_succ _) (List.Subset.refl _)
      (fun _ x => x.1.le) (fun z l f => .inr ?_) (fun y m => ?_) fun _ z m p => ?_
    · obtain ⟨o, w, f⟩ := G.labels z.2 (by_contra fun n => f (e.keep z (fun p => n p.2) (G.later z (l ▸ Nat.lt_succ_self _))))
      exact ⟨o, l ▸ f.mono e.grown, .inl w⟩
    · obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
      obtain ⟨y, my, w⟩ := w s ms
      obtain ⟨o, p, f⟩ := G.labels y my
      exact ⟨o, p, .next q (f.mono e.grown) w⟩
    · obtain ⟨s, a, b, -⟩ := G.orig z m
      exact (G.made s a).2.1.not_gt (b ▸ p ▸ Nat.lt_succ_self _)
  · split_ifs at m with q
    swap; · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, rfl⟩ := mem_lawWith_map.1 m
    have G₁ := G.tell plain inj _ (left' := t.1.secret.filter (·.2.1 ≠ j)) List.filter_sublist.subset
      (fun s m => by by_cases q : s.2.1 = j <;> simp [m, q]) List.filter_sublist.subset r₁ m₁
    rw [dim_left] at m₂
    obtain ⟨e, -⟩ := ext_ask (tag := tag) (X := (·.1 = j)) (c := .act (.corrupt j)) G₁.held (dim_low m₂).1 fun e b _ _ f => fresh_after f b
    refine (G₁.ext inj e (dim_low m₂).2 (quiet_ask m₂) (fun _ => id) le_rfl (List.Subset.refl _) (fun _ x => x ▸ q) (fun z l f => ?_)
      (fun y m => let ⟨o, w, f⟩ := G₁.labels y m; ⟨o, w, f.mono e.grown⟩) fun _ z m p => ?_).shrink
    · by_cases p : z.1 = j
      · exact .inl (by rw [← l, p]; exact .head _)
      · exact (G₁.now z l (mt (e.keep z p) f)).imp (.tail _) fun ⟨o, f, w⟩ => ⟨o, f.mono e.grown, w⟩
    · obtain ⟨s, a, b, -⟩ := G₁.orig z m
      simpa [b, p] using (List.mem_filter.1 a).2
  · obtain rfl := mem_lawWith_pure.1 m; exact G
end Vrf.Transparency.Cascade
