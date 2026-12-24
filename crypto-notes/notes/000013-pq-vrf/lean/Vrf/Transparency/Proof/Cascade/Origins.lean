import Vrf.Transparency.Proof.Cascade.Hosts
/-! # Each label has one origin, so the inputs of challenges stay fresh -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
variable {Q J α β : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}

/-! ## Origins -/
section
variable (pt : Fin N × S.In → Cell S J) (W : Cell S J ⊕ ℕ → Option S.In)
/-- The input `u` of generation `n` comes from a name, or from a drawn label. -/
inductive From : S.In ⊕ ℕ → ℕ → S.In → Prop
  | name (x) : From (.inl x) 0 x
  | next {o n u y} (h : n < N) : From o n u → W (.inl (pt (⟨n, h⟩, u))) = some y → From o (n + 1) y
  | drawn {i y} (n) : W (.inr i) = some y → From (.inr i) (n + 1) y
variable {pt W}
def Grown {ι Y : Type} (W W' : ι → Option Y) : Prop := ∀ c y, W c = some y → W' c = some y
theorem From.mono {W'} (m : Grown W W') {o n u} (f : From pt W o n u) : From pt W' o n u := by
  induction f with
  | name x => exact .name x
  | next h _ e ih => exact .next h ih (m _ _ e)
  | drawn n e => exact .drawn n (m _ _ e)
theorem From.unique (p : ∀ e, (pt e).2.1 = e.2) (i : OneToOne W) {o o' n u} (f : From pt W o n u) (f' : From pt W o' n u) : o = o' := by
  induction f generalizing o' with
  | name x => cases f'; rfl
  | next h _ e ih =>
    cases f' with
    | next h' f' e' =>
      have := congrArg (·.2.1) (Sum.inl.inj (i _ _ _ e e'))
      simp only [p] at this
      exact ih (this ▸ f')
    | drawn _ e' => cases i _ _ _ e e'
  | drawn n e =>
    cases f' with
    | next h' f' e' => cases i _ _ _ e e'
    | drawn _ e' => cases i _ _ _ e e'; rfl
end
theorem OneToOne.of_grown {ι Y : Type} {W W' : ι → Option Y} (m : Grown W W') (i : OneToOne W') : OneToOne W :=
  fun c c' y a b => i c c' y (m _ _ a) (m _ _ b)
theorem grown_put {ι Y : Type} {W : ι → Option Y} {c y} (h : ∀ v, W c = some v → v = y) : Grown W (put W c y) := fun c' v e => by
  by_cases q : c' = c
  · rw [q, put_self, h v (q ▸ e)]
  · rwa [put_ne q]

/-! ## Code below the server -/
variable (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (sk : Fin N → S.SK)
abbrev log (u : Ghost S N asked J) := u.1.2.2
/-- From `u` to `u'` only entries in `X` are opened or asked for, and each new point of `H` is that of such an entry. -/
structure Ext (X : Fin N × S.In → Prop) (u u' : Ghost S N asked J) : Prop where
  held : Held k sk (bare u'.1)
  same : u'.2.2 = u.2.2
  grown : Grown u.2.1 u'.2.1
  side : ∀ n, u'.2.1 (.inr n) = u.2.1 (.inr n)
  keep : ∀ e, ¬ X e → Fresh (log u) e → Fresh (log u') e
  back : ∀ e, Fresh (log u') e → Fresh (log u) e
  dom : ∀ z, u'.2.1 (.inl z) ≠ none → u.2.1 (.inl z) ≠ none ∨ ∃ e, z = point tag g k sk e ∧ ¬ Fresh (log u') e
variable {tag μ g k sk} {X X' : Fin N × S.In → Prop} {u u' u'' : Ghost S N asked J}
theorem Ext.refl (h : Held k sk (bare u.1)) : Ext tag g k sk X u u :=
  ⟨h, rfl, fun _ _ => id, fun _ => rfl, fun _ _ => id, fun _ => id, fun _ => .inl⟩
theorem Ext.trans (a : Ext tag g k sk X u u') (b : Ext tag g k sk X u' u'') : Ext tag g k sk X u u'' :=
  ⟨b.held, b.same.trans a.same, fun c y e => b.grown c y (a.grown c y e), fun n => (b.side n).trans (a.side n),
    fun e x f => b.keep e x (a.keep e x f), fun e f => a.back e (b.back e f), fun z h => (b.dom z h).elim
      (fun h => (a.dom z h).imp_right fun ⟨e, p, f⟩ => ⟨e, p, mt (b.back e) f⟩) .inr⟩
theorem Ext.mono (a : Ext tag g k sk X u u') (i : ∀ e, X e → X' e) : Ext tag g k sk X' u u' :=
  { a with keep := fun e x => a.keep e (mt (i e) x) }
variable (μ g) in
abbrev low (c) (u : Ghost S N asked J) := ghost μ g (.inl c) u
theorem law_left (p : Prog _ (Below S N asked J) α) (u : Ghost S N asked J) : lawWith (ghost μ g) (left p) u = lawWith (low μ g) p u := by
  rw [Core.left, lawWith_via]; simp only [lawWith_call]
theorem fresh_after {l : (Keys S N asked).Log} {a r e} (f : Fresh l e)
    (h : match a with | .prove j x _ => e ≠ (j, x) | .corrupt j => e.1 ≠ j) : Fresh (S := Keys S N asked) (⟨.act a, r⟩ :: l) e := by
  refine fresh_act.2 ⟨f, fun ⟨l', s, o⟩ => (List.suffix_cons_iff.1 s).elim (fun q => ?_) fun s => f.1 ⟨l', s, o⟩⟩
  subst q
  rcases o with ⟨m, s, t⟩ | ⟨x, a', m, t⟩
  · rcases List.suffix_cons_iff.1 s with q | s
    · obtain rfl : _ = a := (Prod.mk.inj (List.cons.inj q).1).1
      exact h rfl
    · exact f.1 ⟨_, List.suffix_refl _, .inl ⟨m, s, t⟩⟩
  · rcases List.mem_cons.1 m with q | m
    · obtain rfl : _ = a := (Prod.mk.inj q).1
      exact h (Prod.ext rfl (t.resolve_right id).symm)
    · exact f.1 ⟨_, List.suffix_refl _, .inr ⟨x, a', m, t⟩⟩
theorem ext_ask (h : Held k sk (bare u.1)) {c r} (m : r ∈ (lawWith (low μ g) (ask asked c) u).support)
    (x : ∀ e, ¬ X e → ∀ l r, Fresh l e → Fresh ((Keys S N asked).note c r l) e) :
    Ext tag g k sk X u r.2 ∧ r.2.2 = u.2 ∧ log r.2 = (Keys S N asked).note c r.1 (log u) ∧
      r.1 ∈ ((fixed g ((Keys S N asked).host (.inr c) u.1)).map (·.1)).support := by
  simp only [ask, Core.left, Core.right, via_call, lawWith_call, ghost] at m
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have n := (fixed_leaves g (host_note c u.1) a ha).2
  exact ⟨⟨fixed_leaves g (held_host h _) a ha, rfl, fun _ _ => id, fun _ => rfl, fun e b f => show Fresh a.2.2.2 e from n ▸ x e b _ a.1 f,
    fun e f => fresh_note (show Fresh ((Keys S N asked).note c a.1 u.1.2.2) e from n ▸ f), fun _ => .inl⟩, rfl, n, (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩⟩
theorem mem_hash {z r} (m : r ∈ (lawWith (low μ g) (right (call (R := fun _ => S.In) z)) u).support) :
    r.2 = (u.1, put u.2.1 (.inl z) r.1, u.2.2) ∧ Grown u.2.1 r.2.2.1 := by
  simp only [Core.right, via_call, lawWith_call, ghost] at m
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨rfl, grown_put fun v e => by rw [e] at ha; exact ((PMF.mem_support_pure_iff ..).1 ha).symm⟩
variable (plain : ∀ pk k x, NoDraw (S.eval pk k x))
include plain
theorem ext_step (h : Held k sk (bare u.1)) {a j y r} (m : r ∈ (lawWith (low μ g) (step asked tag k a j y) u).support) :
    Ext tag g k sk (· = (j, y)) u r.2 ∧ r.2.2.1 (.inl (point tag g k sk (j, y))) = some r.1.1 := by
  obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨r₃, m₃, rfl⟩ := mem_lawWith_map.1 m
  obtain ⟨e₁, -, l₁, v⟩ := ext_ask (tag := tag) (X := (· = (j, y))) h m₁ fun e b _ _ f => fresh_output.2 ⟨f, b⟩
  have v : r₁.1 = value g k sk (j, y) := by
    simpa only [System.host, fixed_map, fixed_output (asked := asked) g plain h (j, y), show u.1.1 = (bare u.1).1 from rfl,
      show u.1.2.1 = (bare u.1).2 from rfl, PMF.pure_map, PMF.mem_support_pure_iff] using v
  obtain ⟨s₂, g₂⟩ := mem_hash m₂
  have e₂ : Ext tag g k sk (· = (j, y)) r₁.2 r₂.2 := by
    refine ⟨s₂ ▸ e₁.held, s₂ ▸ rfl, g₂, fun n => s₂ ▸ put_ne Sum.inr_ne_inl, fun _ _ f => s₂ ▸ f, fun _ f => by rwa [s₂] at f, fun z b => ?_⟩
    rw [s₂] at b ⊢
    by_cases q : z = (tag j (k j), y, r₁.1)
    · exact .inr ⟨(j, y), by rw [q, v]; rfl, fun f => (fresh_output.1 (l₁ ▸ f)).2 rfl⟩
    · exact .inl fun w => b ((put_ne (by simpa using q)).trans w)
  have e₃ : Ext tag g k sk (· = (j, y)) r₂.2 r₃.2 := by
    rcases a with _ | a
    · obtain rfl := mem_lawWith_pure.1 m₃; exact .refl e₂.held
    · obtain ⟨r₄, m₄, rfl⟩ := mem_lawWith_map.1 m₃
      exact (ext_ask e₂.held m₄ fun e b _ _ f => fresh_after f b).1
  exact ⟨(e₁.trans e₂).trans e₃, e₃.grown _ _ (by rw [s₂, v]; exact put_self ..)⟩
theorem ext_chain (h : Held k sk (bare u.1)) {a x n r} (le : n ≤ N) (m : r ∈ (lawWith (low μ g) (chain asked tag k a x n) u).support) :
    Ext tag g k sk (fun e => e.1 < n ∧ From (point tag g k sk) r.2.2.1 (.inl x) e.1 e.2) u r.2 ∧
      From (point tag g k sk) r.2.2.1 (.inl x) n (last x r.1) := by
  induction n generalizing r with
  | zero => obtain rfl := mem_lawWith_pure.1 m; exact ⟨.refl h, .name x⟩
  | succ n ih =>
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    rw [dif_pos (show n < N from le)] at m
    obtain ⟨r₂, m₂, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e₁, f⟩ := ih (by omega) m₁
    obtain ⟨e₂, w⟩ := ext_step plain e₁.held m₂
    exact ⟨(e₁.mono fun e b => ⟨by omega, b.2.mono e₂.grown⟩).trans (e₂.mono fun e b => b ▸ ⟨Nat.lt_succ_self n, f.mono e₂.grown⟩),
      .next le (f.mono e₂.grown) w⟩
theorem ext_all (h : Held k sk (bare u.1)) {a j} {ys : List S.In} {r}
    (m : r ∈ (lawWith (low μ g) (ys.mapM (step asked tag k a j)) u).support) : Ext tag g k sk (fun e => e.1 = j ∧ e.2 ∈ ys) u r.2 ∧
      ∀ s ∈ r.1, ∃ y ∈ ys, r.2.2.1 (.inl (point tag g k sk (j, y))) = some s.1 := by
  induction ys generalizing u r with
  | nil => obtain rfl := mem_lawWith_pure.1 m; exact ⟨.refl h, nofun⟩
  | cons y ys ih =>
    rw [List.mapM_cons] at m
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
    obtain rfl := mem_lawWith_pure.1 m
    obtain ⟨e₁, w⟩ := ext_step plain h m₁
    obtain ⟨e₂, w'⟩ := ih e₁.held m₂
    exact ⟨(e₁.mono fun e b => b ▸ ⟨rfl, .head _⟩).trans (e₂.mono fun e b => ⟨b.1, .tail _ b.2⟩),
      List.forall_mem_cons.2 ⟨⟨y, .head _, e₂.grown _ _ w⟩, fun s m => let ⟨y, m, w⟩ := w' s m; ⟨y, .tail _ m, w⟩⟩⟩
omit plain

/-! ## The server's invariant -/
variable (tag g k sk) in
structure Good (t : Books S.In (Cell S J) N) (u : Ghost S N asked J) : Prop where
  held : Held k sk (bare u.1)
  hid : t.hidden = u.2.2
  free : ∀ n, u.2.2.length ≤ n → u.2.1 (.inr n) = none
  dom : ∀ z, u.2.1 (.inl z) ≠ none → z ∈ t.hashed ∨ ∃ e, z = point tag g k sk e ∧ ¬ Fresh (log u) e
  later : ∀ e, t.gen < e.1 → Fresh (log u) e
  now : ∀ e, e.1 = t.gen → ¬ Fresh (log u) e → t.gen ∈ t.stolen ∨
    ∃ o, From (point tag g k sk) u.2.1 o e.1 e.2 ∧ ∀ x, o = .inl x → x ∈ t.named ∨ x ∈ t.looked
  labels : ∀ y ∈ t.labels, ∃ o, From (point tag g k sk) u.2.1 o (t.gen + 1) y ∧ ∀ x, o = .inl x → x ∈ t.named
  first : ∀ f ∈ t.first, f ≤ t.gen
  orig : ∀ e ∈ u.2.2, e.1 ≤ t.gen ∧ (∃ f ∈ t.first, f ≤ e.1) ∧ ∃ x ∈ t.barred, From (point tag g k sk) u.2.1 (.inl x) e.1 e.2
  secret : OneToOne u.2.1 → (∀ e ∈ u.2.2, Fresh (log u) e) ∧ u.2.2.Nodup
variable {t t' : Books S.In (Cell S J) N}
/-- The part of the invariant that passes any code below, if `X` misses the inputs of challenges. -/
theorem Good.ext (G : Good tag g k sk t u) (e : Ext tag g k sk X u u') (hid : t'.hidden = t.hidden) (hashed : t'.hashed = t.hashed)
    (first : t'.first = t.first) (barred : t'.barred = t.barred) (gen : t.gen ≤ t'.gen) (later : ∀ e, X e → e.1 ≤ t'.gen)
    (now : ∀ a, a.1 = t'.gen → ¬ Fresh (log u') a → t'.gen ∈ t'.stolen ∨
      ∃ o, From (point tag g k sk) u'.2.1 o a.1 a.2 ∧ ∀ x, o = .inl x → x ∈ t'.named ∨ x ∈ t'.looked)
    (labels : ∀ y ∈ t'.labels, ∃ o, From (point tag g k sk) u'.2.1 o (t'.gen + 1) y ∧ ∀ x, o = .inl x → x ∈ t'.named)
    (miss : OneToOne u'.2.1 → ∀ a ∈ u.2.2, ¬ X a) : Good tag g k sk t' u' where
  held := e.held
  hid := hid.trans (G.hid.trans e.same.symm)
  free n l := (e.side n).trans (G.free n (e.same ▸ l))
  dom z b := (e.dom z b).elim (fun b => (G.dom z b).imp (hashed ▸ id) fun ⟨a, p, f⟩ => ⟨a, p, mt (e.back a) f⟩) .inr
  later a l := e.keep a (fun x => (later a x).not_gt l) (G.later a (gen.trans_lt l))
  now := now
  labels := labels
  first f m := (G.first f (first ▸ m)).trans gen
  orig a m := let ⟨l, f, x, b, o⟩ := G.orig a (e.same ▸ m); ⟨l.trans gen, first ▸ f, x, barred ▸ b, o.mono e.grown⟩
  secret i := let s := G.secret (i.of_grown e.grown)
    ⟨fun a m => e.keep a (miss i a (e.same ▸ m)) (s.1 a (e.same ▸ m)), e.same ▸ s.2⟩
/-- A chain for a name that is not barred. -/
theorem Good.chain (G : Good tag g k sk t u) {x} {n : ℕ} (nb : x ∉ t.barred) (le : n ≤ t.gen.val + 1)
    (e : Ext tag g k sk (fun e => e.1 < n ∧ From (point tag g k sk) u'.2.1 (.inl x) e.1 e.2) u u') {labels named looked}
    (a : t.named ⊆ named) (b : t.looked ⊆ looked) (c : n ≤ t.gen ∨ x ∈ named ∨ x ∈ looked)
    (d : ∀ y ∈ labels, y ∈ t.labels ∨ From (point tag g k sk) u'.2.1 (.inl x) (t.gen + 1) y ∧ x ∈ named) :
    Good tag g k sk { t with labels, named, looked } u' := by
  refine G.ext e rfl rfl rfl rfl le_rfl (fun e x => Fin.le_def.2 (by have := x.1; simp only; omega)) (fun z l f => ?_) (fun y m => ?_)
    fun i z m p => ?_
  · by_cases p : z.1 < n ∧ From (point tag g k sk) u'.2.1 (.inl x) z.1 z.2
    · exact .inr ⟨_, p.2, fun _ q => Sum.inl.inj q ▸ c.resolve_left fun c => by have := p.1; rw [l] at this; simp only at this; omega⟩
    · exact (G.now z l (mt (e.keep z p) f)).imp_right fun ⟨o, f, w⟩ => ⟨o, f.mono e.grown, fun x q => (w x q).imp (@a x) (@b x)⟩
  · exact (d y m).elim (fun m => let ⟨o, f, w⟩ := G.labels y m; ⟨o, f.mono e.grown, fun x q => a (w x q)⟩)
      fun f => ⟨_, f.1, fun _ q => Sum.inl.inj q ▸ f.2⟩
  · obtain ⟨-, -, x', bx, f⟩ := G.orig z m
    exact nb (Sum.inl.inj ((f.mono e.grown).unique (fun _ => rfl) i p.2) ▸ bx)
include plain in
theorem good_front (b c) (t) (u : Ghost S N asked J) (G : Good tag g k sk t u) :
    ∀ r ∈ (lawWith (ghost μ g) (front asked tag k b c t) u).support, Good tag g k sk r.1.2 r.2 := by
  intro r m
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [front] at m
  · obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    simp only [Core.left, via_call, lawWith_call, ghost, System.host, fixed_map, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at m'
    exact m' ▸ G
  · obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨s, w⟩ := mem_hash (law_left _ u ▸ m')
    rw [s] at w ⊢
    refine { G with
      free := fun n l => (put_ne Sum.inr_ne_inl).trans (G.free n l), dom := fun z' p => ?_,
      now := fun e l f => (G.now e l f).imp_right fun ⟨o, f, q⟩ => ⟨o, f.mono w, q⟩,
      labels := fun y m => let ⟨o, f, q⟩ := G.labels y m; ⟨o, f.mono w, q⟩,
      orig := fun e m => let ⟨l, f, x, b, o⟩ := G.orig e m; ⟨l, f, x, b, o.mono w⟩, secret := fun i => G.secret (i.of_grown w) }
    by_cases q : z' = z
    · exact .inl (q ▸ .head _)
    · exact (G.dom z' fun w => p ((put_ne (by simpa using q)).trans w)).imp_left (.tail _)
  · split_ifs at m with q
    · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e, f⟩ := ext_chain plain G.held t.gen.2 (law_left _ u ▸ m')
    exact G.chain (mt .inl q) le_rfl e (List.subset_cons_self ..) (List.Subset.refl _) (.inr (.inl (.head _))) fun y m =>
      (List.mem_append.1 m).imp_right fun m => ⟨by rw [List.mem_singleton.1 m]; exact f, .head _⟩
  · split_ifs at m with q
    · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    exact G.chain q le_rfl (ext_chain plain G.held t.gen.2 (law_left _ u ▸ m')).1 (List.Subset.refl _) (List.subset_cons_self ..)
      (.inr (.inr (.head _))) fun _ => .inl
  · split_ifs at m with q
    swap; · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e, w⟩ := ext_all plain G.held (law_left _ u ▸ m')
    refine G.ext e rfl rfl rfl rfl (Nat.le_succ _) (fun _ x => x.1.le) (fun z l f => .inr ?_) (fun y m => ?_)
      fun _ z m p => (G.orig z m).1.not_gt (p.1 ▸ Nat.lt_succ_self _)
    · obtain ⟨o, f, w⟩ := G.labels z.2 (by_contra fun n => f (e.keep z (fun p => n p.2) (G.later z (l ▸ Nat.lt_succ_self _))))
      exact ⟨o, l ▸ f.mono e.grown, fun x q => .inl (w x q)⟩
    · obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
      obtain ⟨y, my, w⟩ := w s ms
      obtain ⟨o, f, p⟩ := G.labels y my
      exact ⟨o, .next q (f.mono e.grown) w, p⟩
  · split_ifs at m with q
    swap; · obtain rfl := mem_lawWith_pure.1 m; exact G
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e, -⟩ := ext_ask (tag := tag) (X := (·.1 = j)) (c := .act (.corrupt j)) G.held (law_left _ u ▸ m') fun e b _ _ f => fresh_after f b
    refine G.ext e rfl rfl rfl rfl le_rfl (fun _ x => x ▸ q.1) (fun z l f => ?_)
      (fun y m => let ⟨o, f, w⟩ := G.labels y m; ⟨o, f.mono e.grown, w⟩) fun _ z m p => ?_
    · by_cases p : z.1 = j
      · exact .inl (by rw [← l, p]; exact .head _)
      · exact (G.now z l (mt (e.keep z p) f)).imp (.tail _) fun ⟨o, f, w⟩ => ⟨o, f.mono e.grown, w⟩
    · obtain ⟨-, ⟨f, m, l⟩, -⟩ := G.orig z m
      exact (q.2 f m).not_ge (p ▸ l)
  · by_cases q : t.gen ∈ t.stolen ∨ ∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ t.named
    · rw [if_pos q] at m; obtain rfl := mem_lawWith_pure.1 m; exact G
    rw [if_neg q] at m
    have mx : (if b then x₁ else x₀) ∈ [x₀, x₁] := by cases b <;> simp
    generalize (if b then x₁ else x₀) = x at m mx
    have nx := fun h => q (.inr ⟨x, mx, h⟩)
    obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
    obtain rfl := mem_lawWith_pure.1 m
    obtain ⟨e, f⟩ := ext_chain plain G.held t.gen.2.le (law_left _ u ▸ m₁)
    have G₁ : Good tag g k sk t r₁.2 := G.chain (mt .inl nx) (Nat.le_succ _) e (List.Subset.refl _) (List.Subset.refl _) (.inl le_rfl) fun _ => .inl
    simp only [Core.right, via_call, lawWith_call, ghost] at m₂
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
    have w : Grown r₁.2.2.1 (put r₁.2.2.1 (.inr r₁.2.2.2.length) y) := grown_put fun v e => by rw [G₁.free _ le_rfl] at e; cases e
    have fst : ∃ f ∈ t.first.or (some t.gen), f ≤ t.gen ∧ ∀ f' ∈ t.first, f' = f := by
      rcases h : t.first with _ | f
      exacts [⟨_, rfl, le_rfl, nofun⟩, ⟨f, rfl, G.first f h, fun _ e => (Option.some.inj e).symm⟩]
    obtain ⟨f₀, mf, lf, ef⟩ := fst
    refine { G₁ with
      hid := congrArg _ G₁.hid, free := fun n l => (put_ne fun e => ?_).trans (G₁.free n (Nat.le_of_succ_le l)),
      dom := fun z p => G₁.dom z fun w => p ((put_ne Sum.inl_ne_inr).trans w),
      now := fun e l f => (G₁.now e l f).imp_right fun ⟨o, f, q⟩ => ⟨o, f.mono w, q⟩,
      labels := fun y' m => (List.mem_append.1 m).elim (fun m => let ⟨o, f, q⟩ := G₁.labels y' m; ⟨o, f.mono w, q⟩) fun m =>
        ⟨_, .drawn _ ((put_self ..).trans (congrArg some (List.mem_singleton.1 m).symm)), nofun⟩,
      first := fun f m => Option.mem_unique m mf ▸ lf,
      orig := List.forall_mem_cons.2 ⟨⟨le_rfl, ⟨f₀, mf, lf⟩, x, List.mem_append_left t.barred mx, f.mono w⟩, fun e m =>
        let ⟨l, ⟨f, mf', lf'⟩, x, b, o⟩ := G₁.orig e m; ⟨l, ⟨f₀, mf, ef f mf' ▸ lf'⟩, x, .tail _ (.tail _ b), o.mono w⟩⟩,
      secret := fun i => ?_ }
    · exact (Nat.lt_of_succ_le l).ne' (Sum.inr.inj e)
    have i := i.of_grown w
    refine ⟨List.forall_mem_cons.2 ⟨by_contra fun n => ?_, (G₁.secret i).1⟩, List.nodup_cons.2 ⟨fun m => ?_, (G₁.secret i).2⟩⟩
    · obtain ⟨o, f', p⟩ := (G₁.now _ rfl n).resolve_left (mt .inl q)
      exact nx (.inr (p x (f'.unique (fun _ => rfl) i f)).symm)
    · obtain ⟨-, -, x', bx, f'⟩ := G₁.orig _ m
      exact nx (.inl (Sum.inl.inj (f'.unique (fun _ => rfl) i f) ▸ bx))
end Vrf.Transparency.Cascade
