import Ledger.GoodTerms
/-! Rules for DB -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {G G1 G0 G' G1' G0' : Entry U T → Prop} {D V W : List T} {C : List (T × T)}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
local notation "ST" => StFixed P S rs G G1 G0
theorem Top.mono {M M' V V' x} (h : Top P S rs G G1 G0 V M x) (g : ∀ e, G e → ∃ e', G' e' ∧ e'.co ET = e.co ET)
    (g1 : ∀ e, G1 e → G1' e) (g0 : ∀ e, G0 e → G0' e) (v : ∀ e i, G0 e → tt (rcId e i) ∈ V' → tt (rcId e i) ∈ V)
    (m : ∀ r p, M r p → M' r p) : Top P S rs G' G1' G0' V' M' x := by
  cases h with
  | ord e i a => obtain ⟨e', b, c⟩ := g e a; exact (congrFun (congrFun c 0) i ▸ .ord e' i b : Top P S rs G' G1' G0' V' M' (e.co ET 0 i))
  | mask e a => obtain ⟨e', b, c⟩ := g e a; exact (congrFun (congrFun c 7) 0 ▸ .mask e' b : Top P S rs G' G1' G0' V' M' (e.co ET 7 0))
  | A e j a => exact .A e j (g1 e a)
  | pad e j a => exact .pad e j (g1 e a)
  | rc e j a => exact .rc e j (g1 e a)
  | nf a k r p f b => exact .nf a k r p f (m r p b)
  | cm e i y u a b c => exact .cm e i y u (g0 e a) b fun q => c (v e i a q)
  | _ => constructor
theorem Wt.top {u M} (h : ST D V W C) (w : Wt P S rs G0 u) : Top P S rs G G1 G0 V M u ∧ (kindT u = 0 → u.IsW) := by
  rcases w with w | ⟨i, rfl⟩ | ⟨e, i, g, rfl⟩
  · obtain ⟨v, rfl⟩ := isW_iff.1 w; exact ⟨.w v, fun _ => trivial⟩
  · exact ⟨.z i, by simp [kind_z]⟩
  · exact ⟨.rc e i (h.s0 e g), by simp [kind_rc]⟩
/-- x may be tested -/
def Tst (P : Params) (S : Scheme Nat) (rs : List Nat) (G G1 G0 : Entry U T → Prop) (D V : List T) (x : T) : Prop :=
  Top P S rs G G1 G0 V (fun r p => r ∈ D ∧ Mk P S rs G0 r p) x ∧ (¬ x.IsW → x ∉ V) ∧ (kindT x = 11 → Wt P S rs G0 x)
local notation "TS" => Tst P S rs G G1 G0
theorem StFixed.addW (h : ST D V W C) {x C'} (t : TS D V x) (c : C ⊆ C') : ST D V (x :: W) C' :=
  { h with
    top := fun y m => (List.mem_cons.1 (List.perm_middle.subset m)).elim (· ▸ t.1) (h.top y)
    vk := fun y m => (h.vk y m).imp_right fun a => ⟨a.1, fun q => (List.mem_cons.1 q).elim
      (fun e => t.2.1 (fun w => by obtain ⟨v, rfl⟩ := isW_iff.1 w; cases e; cases a.1) (e ▸ m)) a.2.1, a.2.2⟩
    wk := List.forall_mem_cons.2 ⟨t.2.2, h.wk⟩
    prs := fun u a u' b => (h.prs u a u' b).imp_right (.imp_right (.imp (@c _) (@c _))) }
theorem StFixed.cmp (hP : P.Ok) (h : ST D V W C) {x y} {k : Nx} (tx : TS D V x) (ty : TS D V y) (ne : x ≠ y)
    (g : ∀ W' C', ST D V W' C' → C ⊆ C' → (x.IsW ∧ y.IsW ∨ (x, y) ∈ C' ∨ (y, x) ∈ C') → k W' C') :
    CmpD V x y k W C := by
  unfold CmpD; split
  · exact ⟨⟨tx.1.unif.resolve_left ‹_›, tx.2.1 ‹_›, ne, ty.1.unif⟩,
      ((h.addW ty fun _ a => a).addW tx fun _ a => a).good hP,
      g _ _ ((h.addW ty fun _ a => a).addW tx fun _ => .tail _) (fun _ => .tail _) (.inr (.inl (.head _)))⟩
  split
  · exact ⟨⟨ty.1.unif.resolve_left ‹_›, ty.2.1 ‹_›, ne.symm, tx.1.unif⟩,
      ((h.addW tx fun _ a => a).addW ty fun _ a => a).good hP,
      g _ _ ((h.addW tx fun _ a => a).addW ty fun _ => .tail _) (fun _ => .tail _) (.inr (.inr (.head _)))⟩
  · exact g _ _ h (fun _ a => a) (.inl ⟨not_not.1 ‹_›, not_not.1 ‹_›⟩)
theorem StFixed.ties (hP : P.Ok) (h : ST D V W C) {x} {k : List T → Nx}
    (w : ∀ u, watch x = some u → Wt P S rs G0 u ∧ (¬ u.IsW → u ∉ V))
    (g : ∀ D' W' C', ST D' V W' C' → D ⊆ D' → (∀ u, watch x = some u → u ∈ D') → k D' W' C') :
    TiesD V x D k W C := by
  rcases e : watch x with _ | u <;> simp only [TiesD, e]
  · exact g _ _ _ h (fun _ a => a) (by simp [e])
  obtain ⟨w1, w2⟩ := w u e
  split
  · exact g _ _ _ h (fun _ a => a) (by simp [*])
  rename_i nu
  have key : ∀ l ⊆ D, ∀ W C, ST D V W C → (∀ W' C', ST D V W' C' → C ⊆ C' →
      (∀ y ∈ l, u.IsW ∧ y.IsW ∨ (u, y) ∈ C' ∨ (y, u) ∈ C') → k (u :: D) W' C') →
      l.foldr (CmpD V u) (k (u :: D)) W C := by
    intro l; induction l with
    | nil => exact fun _ W C h g => g W C h (fun _ a => a) nofun
    | cons y l ih =>
      intro s W C h g
      have m := s (.head _); have t := (h.dw y m).top (M := fun r p => r ∈ D ∧ Mk P S rs G0 r p) h
      exact h.cmp hP ⟨(w1.top h).1, w2, fun _ => w1⟩ ⟨t.1, fun n v => (h.vk y v).elim (fun a => n (t.2 a)) (·.2.2 m),
        fun _ => h.dw y m⟩ (fun e => nu (e ▸ m)) fun W1 C1 h1 c1 p1 => ih (fun _ a => s (.tail _ a)) _ _ h1
        fun W2 C2 h2 c2 p2 => g _ _ h2 (fun _ a => c2 (c1 a))
          (List.forall_mem_cons.2 ⟨p1.imp_right (.imp (@c2 _) (@c2 _)), p2⟩)
  refine key D (fun _ a => a) W C h fun W' C' h _ p => g _ _ _ { h with
    zs := fun e a => .tail _ (h.zs e a)
    top := fun y m => (h.top y m).mono (fun e a => ⟨e, a, rfl⟩) (fun _ a => a) (fun _ a => a) (fun _ _ _ a => a)
      fun _ _ a => ⟨.tail _ a.1, a.2⟩
    vk := fun y m => (h.vk y m).imp_right fun a => ⟨a.1, a.2.1, fun q => (List.mem_cons.1 q).elim
      (fun e => w2 (fun w => by obtain ⟨v, rfl⟩ := isW_iff.1 w; cases e; cases a.1) (e ▸ m)) a.2.2⟩
    dw := List.forall_mem_cons.2 ⟨w1, h.dw⟩
    prs := List.forall_mem_cons.2 ⟨List.forall_mem_cons.2 ⟨.inl rfl, fun y m => .inr (p y m)⟩, fun y m =>
      List.forall_mem_cons.2 ⟨.inr ((p y m).imp .symm .symm), h.prs y m⟩⟩ } (fun _ => .tail _) (by simp [e])
theorem StFixed.addV (h : ST D V W C) {y} (t : Top P S rs G G1 G0 V (fun r p => r ∈ D ∧ Mk P S rs G0 r p) y)
    (k : kindT y = 0 ∨ ∃ e i, y = tt (rcId e i) ∧ G1 e ∧ ¬ G0 e) : ST D (y :: V) W C := by
  have ne : ∀ e i, G0 e → tt (rcId e i) ≠ y := fun e i g q => by
    rcases k with k | ⟨e', i', rfl, a, b⟩
    · rw [← q, kind_rc] at k; cases k
    · exact b ((rc_lit h.inj (h.s1 _ (h.s0 _ g)) (h.s1 _ a) q).1 ▸ g)
  refine { h with
    top := fun x m => ((List.mem_cons.1 m).elim (· ▸ t) (h.top x)).mono (fun e a => ⟨e, a, rfl⟩) (fun _ a => a)
      (fun _ a => a) (fun e i g a => (List.mem_cons.1 a).resolve_left (ne e i g)) fun _ _ a => a
    vk := List.forall_mem_cons.2 ⟨k.imp_right ?_, h.vk⟩ }
  rintro ⟨e, i, rfl, a, b⟩
  have : ¬ Wt P S rs G0 (tt (rcId e i)) := by
    rintro (w | ⟨j, w⟩ | ⟨e', i', g, w⟩)
    exacts [tm_nw _ w, (by cases i <;> cases w), ne e' i' g w.symm]
  exact ⟨kind_rc .., fun m => this (h.wk _ m (kind_rc ..)), fun m => this (h.dw _ m)⟩

def In (L : List (T × Nat)) (x : T) : Prop := ∃ v, (x, v) ∈ L
inductive Kw (L : List (T × Nat)) : T → Prop
  | w v : Kw L (.w v) | mem {x} : In L x → Kw L x | h t a : (∀ x ∈ a, Kw L x) → Kw L (.h t a)
theorem In.mono {L L' x} (h : In L x) (s : L ⊆ L') : In L' x := h.imp fun _ => @s _
theorem Kw.mono {L L' x} (h : Kw L x) (s : L ⊆ L') : Kw L' x := by
  induction h with | w => exact .w _ | mem a => exact .mem (a.mono s) | h t a _ ih => exact .h t a ih
theorem Kw.isW {L x} (h : x.IsW) : Kw L x := by obtain ⟨v, rfl⟩ := isW_iff.1 h; exact .w v
structure SFixed where (L : List (T × Nat)) (ans : List Nat) (n : T → T) (D V W : List T) (C : List (T × T))
def SFixed.DB (ω : K Tag Nat → Nat) (σ : SFixed) (p : Play Tag) : Prop := PrunedLedger.DB ω p σ.L σ.ans σ.n σ.D σ.V σ.W σ.C
def Opn (P : Params) (S : Scheme Nat) (rs : List Nat) (L : List (T × Nat)) (e : Entry U T) (i : Option Nat) : Prop :=
  In L (tm P (envT S rs) (psId P e i)) ∧ ∀ y v, Src e i y v → Kw L y
theorem Opn.mono {L L' e i} (h : Opn (U := U) P S rs L e i) (s : L ⊆ L') : Opn P S rs L' e i :=
  ⟨h.1.mono s, fun y v a => (h.2 y v a).mono s⟩
structure ZFixed (P : Params) (S : Scheme Nat) (rs ω) (G G1 G0 : Entry U T → Prop) (σ : SFixed) : Prop where
  st : StFixed P S rs G G1 G0 σ.D σ.V σ.W σ.C
  F : Fix ω σ.L σ.ans σ.n
  dr : ∀ y ∈ σ.L, Top P S rs G G1 G1 [] (fun _ _ => True) y.1 ∧ ∃ t a, y.1 = .h t a
  vl : ∀ z ∈ σ.V, ∃ L0 ⊆ σ.L, ∃ y ∈ σ.L, z = can L0 y.1
  op : ∀ e i, G0 e → In σ.L (tm P (envT S rs) (rcId e i)) → Opn P S rs σ.L e i
local notation "ZZ" => ZFixed P S rs ω G G1 G0
variable {σ : SFixed}
theorem ZFixed.hit (z : ZZ σ) {x v} (m : (x, v) ∈ σ.L) : σ.n x = .w v :=
  z.F.hit _ m _ (.rfl' (by obtain ⟨_, _, e⟩ := (z.dr _ m).2; cases e; exact id))
theorem ZFixed.kw (z : ZZ σ) {x} (h : Kw σ.L x) : (σ.n x).IsW := by
  induction h with
  | w => rw [z.F.w]; trivial
  | mem a => exact isW_iff.2 ⟨_, z.hit a.choose_spec⟩
  | h t a _ ih => exact z.F.isW_of_opened ih
theorem sw_cases (L x) : (sw L x = x ∧ ¬ In L x) ∨ ∃ v, (x, v) ∈ L ∧ sw L x = .w v := by
  unfold sw; split
  · rename_i e h; obtain rfl : e.1 = x := by simpa using List.find?_some h
    exact .inr ⟨_, List.mem_of_find?_eq_some h, rfl⟩
  · rename_i h; exact .inl ⟨rfl, fun ⟨v, m⟩ => by simpa using List.find?_eq_none.1 h _ m⟩
theorem can_cases (L x) : can L x = x ∨ ∃ a b r p f, x = .h .nf [.h .mk [a, b, r, p], f] ∧
    can L x = .h .nf [.h .mk [a, b, sw L r, sw L p], f] := by
  unfold can; split
  · split; exacts [.inr ⟨_, _, _, _, _, rfl, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem ZFixed.can (z : ZZ σ) {L} (s : L ⊆ σ.L) (x) : σ.n (can L x) = σ.n x := by
  have a : ∀ x, σ.n (sw L x) = σ.n x := fun x => by
    rcases sw_cases L x with ⟨e, -⟩ | ⟨v, m, e⟩ <;> rw [e]; rw [z.F.w, z.hit (s m)]
  rcases can_cases L x with e | ⟨_, _, _, _, _, rfl, e⟩ <;> rw [e]
  exact z.F.congr ⟨rfl, List.cons_eq_cons.2 ⟨z.F.congr ⟨rfl, by simp [a]⟩, rfl⟩⟩
theorem ZFixed.notV (z : ZZ σ) {x} (s : Sec σ.n x) : x ∉ σ.V := fun m => by
  obtain ⟨L, a, y, b, rfl⟩ := z.vl x m; exact s (isW_iff.2 ⟨_, (z.can a _).trans (z.hit b)⟩)
theorem ZFixed.rcV (z : ZZ σ) {e i} (m : tt (rcId e i) ∈ σ.V) : In σ.L (tt (rcId e i)) := by
  obtain ⟨L, a, y, b, q⟩ := z.vl _ m
  rcases can_cases L y.1 with e | ⟨_, _, _, _, _, -, e⟩ <;> rw [e] at q
  · exact ⟨y.2, q ▸ b⟩
  · cases i <;> cases q
theorem ZFixed.known (z : ZZ σ) {x : Id U} (w : x.Wf G) (t : x.tag ≠ .cm ∧ x.tag ≠ .nf) {v} (e : σ.n (tt x) = .w v) :
    In σ.L (tt x) := by
  have : ∀ y ∈ σ.L, ∃ i : Id U, tt i = y.1 ∧ i.Wf G := fun y m => by
    obtain ⟨a, _, _, b⟩ := z.dr y m
    generalize y.1 = x at a b
    cases a with
    | w => cases b
    | z => cases b
    | ord e i g => exact ⟨_, rfl, g, .inl rfl⟩
    | mask e g => exact ⟨_, rfl, g, by simp⟩
    | A e j g => exact ⟨_, rfl, z.st.s1 e g⟩
    | pad e j g => exact ⟨_, rfl, z.st.s1 e g⟩
    | rc e j g => exact ⟨_, rfl, (rc_wf (z.st.s1 e g)).1⟩
    | cm e i y u g s => exact ⟨_, rfl, z.st.s1 e g, s⟩
    | _ => exact ⟨_, rfl, trivial⟩
  have : Nonempty (Id U) := ⟨x⟩
  choose! f f1 f2 using ‹∀ y ∈ σ.L, _›
  have l : ((σ.L.map fun y => (f y, y.2)).map fun y => (tt y.1, y.2)) = σ.L := by
    rw [List.map_map]; exact (List.map_congr_left (g := id) fun y m => by simp [f1 y m]).trans (List.map_id _)
  have at' : ∀ i, σ.n (.atom i) = .atom i := fun i => z.F.atom i fun y m s => by
    obtain ⟨_, _, b⟩ := (z.dr y m).2; rw [b] at s; exact s
  have C : Ctx P S rs ω G (σ.L.map fun y => (f y, y.2)) σ.ans σ.n := ⟨l.symm ▸ z.F, List.forall_mem_map.2 f2,
    fun e e' g g' s => z.st.inj e e' g g' (by
      have := (List.cons.inj (List.cons.inj s.2).2).1
      obtain ⟨i, a⟩ := (z.st.ok e g).z; obtain ⟨j, b⟩ := (z.st.ok e' g').z
      rwa [a, b, at', at', ← a, ← b] at this)⟩
  obtain ⟨y, m, q⟩ := C.entry w (C.closed t.1) e
  exact ⟨v, l ▸ List.mem_map.2 ⟨_, m, by rw [q.eq (.inl t.2)]⟩⟩
/-- a node as honest code writes it -/
abbrev Raw (P : Params) (S : Scheme Nat) (rs : List Nat) (G G1 G0 : Entry U T → Prop) (x : T) : Prop :=
  Top P S rs G G1 G0 [] (Mk P S rs G0) x
theorem ZFixed.prep (z : ZZ σ) {x} (ok : ∀ e, G' e → ∃ i, e.z = .atom (2 * i + 1)) (s1 : ∀ e, G1 e → G' e)
    (r : Raw P S rs G' G1 G0 x) (s : Sec σ.n x) : kindT (PrunedLedger.can σ.L x) = kindT x ∧
    (∀ u, watch (PrunedLedger.can σ.L x) = some u → Wt P S rs G0 u ∧ (¬ u.IsW → u ∉ σ.V)) ∧ ∀ D : List T,
    (∀ u, watch (PrunedLedger.can σ.L x) = some u → u ∈ D) →
      Top P S rs G' G1 G0 σ.V (fun r p => r ∈ D ∧ Mk P S rs G0 r p) (PrunedLedger.can σ.L x) := by
  have co : ∀ e, G' e → ∀ u, some e.z = some u → Wt P S rs G0 u ∧ (¬ u.IsW → u ∉ σ.V) := by
    rintro e g _ ⟨⟩; obtain ⟨i, a⟩ := ok e g
    exact ⟨.inr (.inl ⟨i, a⟩), fun _ m => by have := z.st.vk _ m; simp [a, kind_z] at this⟩
  cases r with
  | ord e i g => exact ⟨rfl, co e g, fun _ _ => .ord e i g⟩
  | mask e g => exact ⟨rfl, co e g, fun _ _ => .mask e g⟩
  | rc e i g => cases i; exacts [⟨rfl, co e (s1 e g), fun _ _ => .rc e none g⟩, ⟨rfl, co e (s1 e g), fun _ _ => .rc e (some _) g⟩]
  | A e i g => exact ⟨rfl, nofun, fun _ _ => .A e i g⟩
  | pad e i g => exact ⟨rfl, nofun, fun _ _ => .pad e i g⟩
  | cm e i y v g a =>
    refine ⟨rfl, nofun, fun _ _ => .cm e i y v g a fun m => s (z.kw ?_)⟩
    have o := z.op e i g (z.rcV m)
    refine .h _ _ ?_
    simp only [List.forall_mem_cons, tm_rc, tm_ps]
    exact ⟨.h _ _ (List.forall_mem_cons.2 ⟨.mem (z.rcV m), List.forall_mem_singleton.2 (o.2 y v a)⟩), .mem o.1, .w _, nofun⟩
  | nf a k r p f m =>
    have e : PrunedLedger.can σ.L (tt (.nf a k r p f)) = if (sw σ.L r).IsW then tt (.nf a k (sw σ.L r) (sw σ.L p) f)
      else tt (.nf a k r p f) := rfl
    have w : ∀ x, x.IsW ∨ In σ.L x → (sw σ.L x).IsW := fun x h => by
      rcases sw_cases σ.L x with ⟨e, n⟩ | ⟨v, -, e⟩ <;> rw [e]; exacts [h.resolve_right n, trivial]
    rw [e]; clear e; split <;> rename_i c
    · refine ⟨rfl, by rintro _ ⟨⟩; exact ⟨.inl c, fun n => absurd c n⟩,
        fun D h => .nf _ _ _ _ _ ⟨h _ rfl, .inl ⟨c, w p ?_⟩⟩⟩
      rcases m with m | ⟨e, i, g, rfl, rfl⟩
      · exact .inl m.2
      · rcases sw_cases σ.L (tt (rcId e i)) with ⟨q, -⟩ | ⟨v, b, -⟩
        exacts [absurd (q ▸ c) (tm_nw _), .inr (z.op e i g ⟨v, b⟩).1]
    · refine ⟨rfl, ?_, fun D h => .nf _ _ _ _ _ ⟨h _ rfl, m⟩⟩
      rintro _ ⟨⟩
      rcases m with m | ⟨e, i, g, rfl, rfl⟩
      · exact absurd (w r (.inl m.1)) c
      · exact ⟨.inr (.inr ⟨e, i, g, rfl⟩), fun _ v => c (w _ (.inr (z.rcV v)))⟩
  | _ => exact ⟨rfl, nofun, fun _ _ => by constructor⟩
/-- a draw; the set of plans may grow to G' once the new z is watched -/
theorem ZFixed.draw (hP : P.Ok) (z : ZZ σ) {x} {k : Nat → Play Tag} (r : Raw P S rs G' G1 G0 x) (sub : ∀ e, G e → G' e)
    (ok : ∀ e, G' e → EOkFixed P S rs G0 e) (inj : ∀ e e', G' e → G' e' → e.z = e'.z → e = e')
    (zs : ∀ e, G' e → G e ∨ watch (PrunedLedger.can σ.L x) = some e.z)
    (kd : kindT x = 0 ∨ ∃ e i, x = tt (rcId e i) ∧ G1 e ∧ ¬ G0 e)
    (old : ∀ v, σ.n x = .w v → σ.DB ω (k v))
    (new : ∀ v σ', ZFixed P S rs ω G' G1 G0 σ' → σ'.L = (x, v) :: σ.L → σ'.DB ω (k v)) : σ.DB ω (.shw x k) := by
  refine ⟨old, fun s => ?_⟩
  have s1 := fun e a => sub e (z.st.s1 e a)
  obtain ⟨p1, p2, p3⟩ := z.prep (fun e g => (ok e g).z) s1 r s
  refine z.st.ties hP p2 fun D W C h sD w => ?_
  have h' : StFixed P S rs G' G1 G0 D σ.V W C := { h with
    s1 := s1, ok := ok, inj := inj, zs := fun e g => (zs e g).elim (h.zs e) (w _)
    top := fun y m => (h.top y m).mono (fun e a => ⟨e, sub e a, rfl⟩) (fun _ a => a) (fun _ a => a)
      (fun _ _ _ a => a) fun _ _ a => a }
  have s' : Sec σ.n (PrunedLedger.can σ.L x) := by rwa [Sec, z.can fun _ a => a]
  have h2 := h'.addV (p3 D w) (kd.imp p1.trans fun ⟨e, i, a, b, c⟩ => ⟨e, i, by subst a; cases i <;> rfl, b, c⟩)
  refine ⟨(p3 D w).unif.resolve_left fun q => s' (z.kw (.isW q)), z.notV s', h2.good hP, fun v n' F =>
    new v ⟨_, _, n', D, _, W, C⟩ ⟨h2, F, List.forall_mem_cons.2 ⟨⟨r.mono (fun e a => ⟨e, a, rfl⟩) (fun _ a => a)
      z.st.s0 nofun fun _ _ _ => trivial, ?_⟩, fun y m => ⟨(z.dr y m).1.mono (fun e a => ⟨e, sub e a, rfl⟩)
      (fun _ a => a) (fun _ a => a) nofun fun _ _ a => a, (z.dr y m).2⟩⟩, List.forall_mem_cons.2
      ⟨⟨σ.L, fun _ => .tail _, _, .head _, rfl⟩, fun y m => ?_⟩, fun e i g ⟨u, m⟩ => .mono ?_ fun _ => .tail _⟩ rfl⟩
  · cases x with
    | w => exact absurd (z.kw (.w _)) s
    | h => exact ⟨_, _, rfl⟩
    | atom j =>
      rcases kd with q | ⟨e, i, q, -⟩
      · simp only [kindT] at q; split at q <;> cases q
      · cases i <;> cases q
  · obtain ⟨L, a, y, b, c⟩ := z.vl y m; exact ⟨L, fun _ q => .tail _ (a q), y, .tail _ b, c⟩
  · rcases List.mem_cons.1 m with q | m
    swap; exact z.op e i g ⟨u, m⟩
    cases q
    rcases kd with q | ⟨e', i', q, g', o⟩
    · rw [kind_rc] at q; cases q
    · obtain ⟨rfl, rfl⟩ := rc_lit inj (s1 _ (z.st.s0 _ g)) (s1 _ g') q; exact absurd g o
/-- known from L, or a node of kind 0 -/
def Us (P : Params) (S : Scheme Nat) (rs : List Nat) (G G1 G0 : Entry U T → Prop) (L : List (T × Nat)) (x : T) : Prop :=
  Kw L x ∨ Raw P S rs G G1 G0 x ∧ kindT x = 0
theorem ZFixed.test (hP : P.Ok) (z : ZZ σ) {x y} {k : Bool → Play Tag} (ux : Us P S rs G G1 G0 σ.L x)
    (uy : Us P S rs G G1 G0 σ.L y) (h : ∀ r σ', ZZ σ' → σ'.L = σ.L → σ'.DB ω (k r)) : σ.DB ω (.test x y k) := by
  have rep : ∀ x, Us P S rs G G1 G0 σ.L x → σ.n (repn σ.L σ.n x) = σ.n x ∧
      (∀ u, watch (repn σ.L σ.n x) = some u → Wt P S rs G0 u ∧ (¬ u.IsW → u ∉ σ.V)) ∧ ∀ D,
      (∀ u, watch (repn σ.L σ.n x) = some u → u ∈ D) → TS D σ.V (repn σ.L σ.n x) := by
    intro x u; unfold repn; split <;> rename_i c
    · obtain ⟨v, e⟩ := isW_iff.1 c; rw [e]
      exact ⟨z.F.w v, nofun, fun _ _ => ⟨.w v, fun n => absurd trivial n, nofun⟩⟩
    · obtain ⟨r, k⟩ := u.resolve_left fun a => c (z.kw a)
      obtain ⟨p1, p2, p3⟩ := z.prep (fun e g => (z.st.ok e g).z) z.st.s1 r c
      exact ⟨z.can (fun _ a => a) x, p2, fun D w => ⟨p3 D w, fun _ => z.notV (by rwa [Sec, z.can fun _ a => a]),
        fun q => by rw [p1, k] at q; cases q⟩⟩
  obtain ⟨a1, a2, a3⟩ := rep x ux; obtain ⟨b1, b2, b3⟩ := rep y uy
  exact ⟨h _ σ z rfl, fun ne => z.st.ties hP a2 fun D W C h1 _ w1 => h1.ties hP b2 fun D W C h2 s w2 =>
    h2.cmp hP (a3 D fun u e => s (w1 u e)) (b3 D w2) (fun e => ne (by rw [← a1, e, b1]))
      fun W C h3 _ _ => h false ⟨_, _, _, D, _, W, C⟩ ⟨h3, z.F, z.dr, z.vl, z.op⟩ rfl⟩
end PrunedLedger
