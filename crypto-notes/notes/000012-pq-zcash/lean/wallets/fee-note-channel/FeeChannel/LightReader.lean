/-! A light reader, abstractly: items ask a key by epoch; a hit gives new items. Rows served are true; absence is true between heights lo and c only. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LightReaderBox
open List
/-- I items, R rows, K keys. t: height of birth; lim x f: x counts hits in epoch f -/
structure Sys (I R K : Type) where
  E : Nat
  ht : R → Nat
  t : I → Nat
  key : I → K
  lim : I → Nat → Bool
  files : K → R → Bool
  next : I → R → List I
/-- advice: height below which absence was final, items, hits (height, item) -/
structure Adv (I : Type) where
  h : Nat := 0
  S : List I := []
  dead : List (Nat × I) := []
variable {I R K : Type} [DecidableEq I] (Y : Sys I R K)
namespace Sys
def hit (x : I) (b : R) : Bool := Y.lim x (Y.ht b / Y.E) && Y.files (Y.key x) b
variable (ask : Nat → K → Option (Option R)) (up st cur : I → Nat) (lo c : K → Nat) (h tip : Nat)
/-- x = y.1 is asked from height y.2 on, in epochs below up x where lim x holds -/
def asks (y : I × Nat) : List Nat := (range (up y.1)).filter fun f => y.2 / Y.E ≤ f && Y.lim y.1 f
def round (todo : List (I × Nat)) : Option (List (I × R)) :=
  ((todo.flatMap fun y => (Y.asks up y).map (y.1, ·)).mapM fun y => (ask y.2 (Y.key y.1)).map (·.map (y.1, ·))).map fun l => (l.filterMap id).filter fun y => Y.t y.1 < Y.ht y.2
def loop : Nat → List I → List (I × Nat) → List (Nat × I) → Option (Adv I)
  | _, S, [], d => some ⟨h, S, d⟩
  | 0, _, _, _ => none
  | n + 1, S, todo, d => (Y.round ask up todo).bind fun hs =>
    let new := ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups
    loop n (S ++ new) (new.map fun x => (x, Y.t x)) (d ++ hs.map fun y => (Y.ht y.2, y.1))
/-- one session; st x: where an old item resumes (only a hit below it retires x; mu deletes that test); new: the items that the lists gave; h: the cursor to store -/
def sync (a : Adv I) (new : List I) (mu : Bool) : Option (Adv I) := let new := new.filter (!a.S.contains ·)
  Y.loop ask up h (tip + 1) (a.S ++ new) ((a.S.filter fun x => !a.dead.any fun d => d.2 == x && (mu || d.1 < st x)).map (fun x => (x, max (Y.t x) (st x))) ++ new.map fun x => (x, Y.t x)) a.dead
/-- The walk with no step counter: it ends when nothing is left to ask. -/
inductive Loop : List I → List (I × Nat) → List (Nat × I) → Adv I → Prop
  | done {S d} : Loop S [] d ⟨h, S, d⟩
  | step {S todo d hs new a} : todo ≠ [] → Y.round ask up todo = some hs → new = ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups →
      Loop (S ++ new) (new.map fun x => (x, Y.t x)) (d ++ hs.map fun y => (Y.ht y.2, y.1)) a → Loop S todo d a
/-- one session, with no step counter, ends in v -/
def Sync (a : Adv I) (new : List I) (mu : Bool) (v : Adv I) : Prop := let new := new.filter (!a.S.contains ·)
  Y.Loop ask up h (a.S ++ new) ((a.S.filter fun x => !a.dead.any fun d => d.2 == x && (mu || d.1 < st x)).map (fun x => (x, max (Y.t x) (st x))) ++ new.map fun x => (x, Y.t x)) a.dead v
/-- after a fork at height h -/
def cut (a : Adv I) : Adv I := ⟨min a.h h, a.S.filter (Y.t · < h), a.dead.filter (·.1 < h)⟩
/-- THE record: a function of keys and chain -/
inductive Rec (base : List I) (bs : List R) : I → Prop
  | base {x} : x ∈ base → Rec base bs x
  | next {x b y} : Rec base bs x → b ∈ bs → Y.hit x b = true → y ∈ Y.next x b → Rec base bs y
variable (base : List I) (bs : List R)
structure Tidy : Prop where
  born : ∀ x b, ∀ y ∈ Y.next x b, Y.t y = Y.ht b
  above : ∀ x, Y.Rec base bs x → ∀ b ∈ bs, Y.files (Y.key x) b = true → Y.t x < Y.ht b
  once : ∀ x, Y.Rec base bs x → ∀ b ∈ bs, ∀ b' ∈ bs, Y.files (Y.key x) b = true → Y.files (Y.key x) b' = true → b = b'
  tip : (∀ x ∈ base, Y.t x < tip) ∧ ∀ b ∈ bs, Y.ht b < tip
/-- void, a true row, or absence that is true from lo to c (true-or-void box: 0, tip; bare: c = the end of the files under hist; lists: the true windows read) -/
structure Box : Prop where
  ans : ∀ f k r, ask f k = some r → match r with
    | none => ∀ b ∈ bs, Y.ht b / Y.E = f → lo k ≤ Y.ht b → Y.ht b < c k → Y.files k b = false
    | some b => b ∈ bs ∧ Y.ht b / Y.E = f ∧ Y.files k b = true ∧ lo k ≤ Y.ht b
  low : ∀ x b, ∀ y ∈ Y.next x b, lo (Y.key y) ≤ lo (Y.key x)
def Marks (S : List I) (d : List (Nat × I)) : Prop := ∀ m ∈ d, ∃ b ∈ bs, Y.ht b = m.1 ∧ Y.hit m.2 b = true ∧ Y.next m.2 b ⊆ S
/-- true facts and marks; every hit on x below cur x is marked -/
structure Good (a : Adv I) : Prop where
  S : ∀ x ∈ a.S, Y.Rec base bs x
  tru : Y.Marks bs a.S a.dead
  all : ∀ x ∈ a.S, ∀ b ∈ bs, Y.ht b < cur x → Y.hit x b = true → (Y.ht b, x) ∈ a.dead
variable {Y ask up st cur lo c h tip base bs} {base' : List I} {bs' : List R}
theorem good_nil : Y.Good cur base bs {} := ⟨nofun, nofun, nofun⟩
theorem Good.mono {a cur'} (g : Y.Good cur base bs a) (l : ∀ x, cur' x ≤ cur x) : Y.Good cur' base bs a :=
  ⟨g.S, g.tru, fun x m b u v => g.all x m b u (Nat.lt_of_lt_of_le v (l x))⟩
theorem mapM_mem {α β} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → m.length = l.length ∧ ∀ y, y ∈ m ↔ ∃ x ∈ l, f x = some y
  | [], m, e => by cases e; simp
  | a :: l, m, e => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, u, r, v, rfl⟩ := e
    simp [mapM_mem v, u, eq_comm]
theorem mapM_all {α β} {f : α → Option β} : ∀ {l : List α}, (l.mapM f).isSome = true ↔ ∀ x ∈ l, (f x).isSome = true
  | [] => by simp
  | a :: l => by rw [forall_mem_cons, ← mapM_all, mapM_cons]; cases f a <;> cases mapM f l <;> simp
theorem hit_files {x b} (u : Y.hit x b = true) : Y.files (Y.key x) b = true := (Bool.and_eq_true_iff.1 u).2
theorem Loop.of {n S todo d a} (e : Y.loop ask up h n S todo d = some a) : Y.Loop ask up h S todo d a := by
  induction n generalizing S todo d <;> cases todo
  case zero.cons => cases e
  case succ.cons n ih x l =>
    rw [loop] at e; rotate_left; nofun
    obtain ⟨hs, e0, e⟩ := Option.bind_eq_some_iff.1 e
    exact .step nofun e0 rfl (ih e)
  all_goals rw [loop] at e; cases e; exact .done
/-- a walk that ends is a run of loop on every large enough counter -/
theorem Loop.run {S todo d a} (r : Y.Loop ask up h S todo d a) : ∃ m, ∀ n, m ≤ n → Y.loop ask up h n S todo d = some a := by
  induction r with
  | done => exact ⟨0, fun n _ => by rw [loop]⟩
  | @step S todo d hs new a ne e0 en _ ih =>
    obtain ⟨m, k⟩ := ih
    refine ⟨m + 1, fun n l => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n by omega)
    obtain ⟨x, l', rfl⟩ := exists_cons_of_ne_nil ne
    rw [loop, e0, Option.bind_some]; rotate_left; nofun
    exact en ▸ k n (by omega)
theorem Loop.det {S todo d a a'} (r : Y.Loop ask up h S todo d a) (r' : Y.Loop ask up h S todo d a') : a = a' :=
  let ⟨m, k⟩ := r.run; let ⟨m', k'⟩ := r'.run; Option.some.inj ((k _ (Nat.le_max_left m m')).symm.trans (k' _ (Nat.le_max_right m m')))
theorem Sync.iff {a new mu v} : Y.Sync ask up st h a new mu v ↔ ∃ n, Y.sync ask up st h n a new mu = some v :=
  ⟨fun r => let ⟨m, k⟩ := Loop.run r; ⟨m, k _ (Nat.le_succ m)⟩, fun ⟨_, e⟩ => .of e⟩
/-- On rows below tip, true or not, the counter of sync never binds. -/
theorem Loop.fits (born : ∀ x b, ∀ y ∈ Y.next x b, Y.t y = Y.ht b) (lt : ∀ f k b, ask f k = some (some b) → Y.ht b < tip) {S todo d a}
    (r : Y.Loop ask up h S todo d a) {n} (w : ∀ x ∈ todo, tip ≤ Y.t x.1 + n) : Y.loop ask up h (n + 1) S todo d = some a := by
  induction r generalizing n with
  | done => rw [loop]
  | @step S todo d hs new a ne e0 en r ih =>
    have p : ∀ y ∈ new, ∃ x ∈ todo, Y.t x.1 < Y.t y ∧ Y.t y < tip := fun y m => by
      obtain ⟨u, mu, v⟩ := mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 (en ▸ m))).1
      obtain ⟨l, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
      simp only [mem_filter, decide_eq_true_eq, mem_filterMap, id, exists_eq_right, (mapM_mem e1).2, mem_flatMap, mem_map, Option.map_eq_some_iff] at mu
      obtain ⟨⟨_, ⟨x, m, f, _, rfl⟩, _, q, b, rfl, rfl⟩, ab⟩ := mu
      exact ⟨x, m, born _ _ _ v ▸ ⟨ab, lt _ _ _ q⟩⟩
    obtain ⟨x, l', rfl⟩ := exists_cons_of_ne_nil ne
    rw [loop, e0, Option.bind_some]; rotate_left; nofun
    rw [← en]
    cases n with
    | succ n => exact ih (forall_mem_map.2 fun y m => let ⟨z, u, v, _⟩ := p y m; by have := w z u; dsimp only; omega)
    | zero =>
      obtain rfl : new = [] := eq_nil_iff_forall_not_mem.2 fun y m => let ⟨z, u, v, t⟩ := p y m; by have := w z u; omega
      cases r with
      | done => rfl
      | step ne => exact (ne rfl).elim
theorem Sync.fits (born : ∀ x b, ∀ y ∈ Y.next x b, Y.t y = Y.ht b) (lt : ∀ f k b, ask f k = some (some b) → Y.ht b < tip) {a new mu v} :
    Y.Sync ask up st h a new mu v ↔ Y.sync ask up st h tip a new mu = some v := ⟨fun r => Loop.fits born lt r fun _ _ => Nat.le_add_left .., .of⟩
/-- Where only true rows are served, the counter of sync never binds. -/
theorem Sync.true_rows (T : Y.Tidy tip base bs) (tv : Y.Box ask lo c bs) {a new mu v} : Y.Sync ask up st h a new mu v ↔ Y.sync ask up st h tip a new mu = some v :=
  fits T.born fun _ _ b e => T.tip.2 b (tv.ans _ _ _ e).1
variable (T : Y.Tidy tip base bs)
include T
theorem Rec.lt {x} (r : Y.Rec base bs x) : Y.t x < tip := by
  cases r with
  | base m => exact T.tip.1 _ m
  | next _ m _ y => exact T.born _ _ _ y ▸ T.tip.2 _ m
/-- induction on the record below h -/
theorem Rec.under {Q : I → Prop} (e : ∀ x ∈ base, Y.t x < h → Q x) (e' : ∀ x, Y.Rec base bs x → Q x → ∀ b ∈ bs, Y.ht b < h → Y.hit x b = true → ∀ y ∈ Y.next x b, Q y)
    {x} (r : Y.Rec base bs x) (l : Y.t x < h) : Q x := by
  induction r with
  | base m => exact e _ m l
  | next r m u y ih => rw [T.born _ _ _ y] at l; exact e' _ r (ih (Nat.lt_trans (T.above _ r _ m (hit_files u)) l)) _ m l u _ y
/-- STABLE: an item at height t rests on rows up to t only -/
theorem Rec.move (e : ∀ x ∈ base, Y.t x < h → x ∈ base') (e' : ∀ b ∈ bs, Y.ht b < h → b ∈ bs') {x} (r : Y.Rec base bs x) (l : Y.t x < h) : Y.Rec base' bs' x :=
  r.under T (fun x m l => .base (e x m l)) (fun _ _ q b m l u _ y => .next q (e' b m l) u y) l
/-- advice of another branch, cut at the fork, is good -/
theorem Good.cut {a} (e : ∀ x ∈ base, Y.t x < h → x ∈ base') (e' : ∀ b, Y.ht b < h → (b ∈ bs ↔ b ∈ bs')) (g : Y.Good cur base bs a) :
    Y.Good (fun x => min (cur x) h) base' bs' (Y.cut h a) := by
  refine ⟨fun x u => ?_, fun m u => ?_, fun x u b mb l k => ?_⟩ <;> simp only [Sys.cut, mem_filter, decide_eq_true_eq, Nat.lt_min] at *
  · exact (g.S x u.1).move T e (fun x m l => (e' x l).1 m) u.2
  · obtain ⟨b, mb, k, f, n⟩ := g.tru m u.1
    exact ⟨b, (e' b (k ▸ u.2)).1 mb, k, f, fun y v => mem_filter.2 ⟨n v, decide_eq_true (T.born _ _ _ v ▸ k ▸ u.2)⟩⟩
  · exact ⟨g.all x u.1 b ((e' b l.2).2 mb) l.1 k, l.2⟩
theorem Good.step {a} (g : Y.Good cur base bs a) {x b} (m : x ∈ a.S) (mb : b ∈ bs) (l : Y.ht b < cur x) (u : Y.hit x b = true) : Y.next x b ⊆ a.S := by
  obtain ⟨b', mb', _, u', n⟩ := g.tru _ (g.all x m b mb l u)
  cases T.once x (g.S x m) b mb b' mb' (hit_files u) (hit_files u'); exact n
/-- WHOLE: where the lists were read and absence was final, good advice holds the record -/
theorem Good.whole {a} (g : Y.Good cur base bs a) (l : ∀ x, h ≤ cur x) (e : ∀ x ∈ base, Y.t x < h → x ∈ a.S) {x} (r : Y.Rec base bs x) (k : Y.t x < h) : x ∈ a.S :=
  r.under T e (fun x _ m _ mb k u _ v => g.step T m mb (Nat.lt_of_lt_of_le k (l x)) u v) k
variable (tv : Y.Box ask lo c bs)
include tv
theorem round_spec {todo hs} (r : ∀ x ∈ todo, Y.Rec base bs x.1) (e0 : Y.round ask up todo = some hs) :
    (∀ y ∈ hs, (∃ l, (y.1, l) ∈ todo) ∧ y.2 ∈ bs ∧ Y.hit y.1 y.2 = true ∧ lo (Y.key y.1) ≤ Y.ht y.2) ∧
    ∀ x ∈ todo, ∀ b ∈ bs, x.2 ≤ Y.ht b → lo (Y.key x.1) ≤ Y.ht b → Y.ht b < c (Y.key x.1) → Y.ht b / Y.E < up x.1 → Y.hit x.1 b = true → (x.1, b) ∈ hs := by
  obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  simp only [mem_filter, decide_eq_true_eq, mem_filterMap, id, exists_eq_right, (mapM_mem e).2, mem_flatMap, mem_map, Option.map_eq_some_iff]
  refine ⟨?_, fun x m b mb l l0 l1 l2 u => ?_⟩
  · rintro _ ⟨⟨_, ⟨x, m, f, mf, rfl⟩, _, a, b, rfl, rfl⟩, _⟩
    obtain ⟨u, rfl, v, w⟩ := tv.ans _ _ _ a
    exact ⟨⟨_, m⟩, u, Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 (mem_filter.1 mf).2).2, v⟩, w⟩
  · obtain ⟨u1, u2⟩ := Bool.and_eq_true_iff.1 u
    have mf : Y.ht b / Y.E ∈ Y.asks up x := mem_filter.2 ⟨mem_range.2 l2, Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.div_le_div_right l), u1⟩⟩
    have := mapM_all.1 (Option.isSome_of_eq_some e) (x.1, _) (mem_flatMap.2 ⟨x, m, mem_map_of_mem mf⟩)
    obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
    have t := tv.ans _ _ _ ea
    cases a with
    | none => rw [t b mb rfl l0 l1] at u2; cases u2
    | some b' => exact ⟨⟨_, ⟨x, m, _, mf, rfl⟩, _, ea, b', rfl, by rw [T.once _ (r x m) b mb b' t.1 u2 t.2.2.1]⟩, T.above _ (r x m) b mb u2⟩
theorem loop_spec {n S todo d} (r : ∀ x ∈ S, Y.Rec base bs x) (s : ∀ x ∈ todo, x.1 ∈ S) (t : Y.Marks bs S d)
    (w : ∀ x ∈ S, ∀ b ∈ bs, Y.ht b < c (Y.key x) → Y.ht b / Y.E < up x → Y.hit x b = true → (∃ l ≤ Y.ht b, lo (Y.key x) ≤ l ∧ (x, l) ∈ todo) ∨ (Y.ht b, x) ∈ d) :
    (∀ a, Y.loop ask up h n S todo d = some a → a.h = h ∧ S ⊆ a.S ∧ (∀ x ∈ a.S, Y.Rec base bs x) ∧ Y.Marks bs a.S a.dead ∧
      ∀ x ∈ a.S, ∀ b ∈ bs, Y.ht b < c (Y.key x) → Y.ht b / Y.E < up x → Y.hit x b = true → (Y.ht b, x) ∈ a.dead) ∧
    ((∀ f k, (ask f k).isSome = true) → (∀ x ∈ todo, tip ≤ Y.t x.1 + n) → (Y.loop ask up h n S todo d).isSome = true) := by
  induction n generalizing S todo d <;> cases todo
  case zero.cons x l => exact ⟨nofun, fun _ k => by have := k x (.head _); have := (r _ (s x (.head _))).lt T; omega⟩
  case succ.cons n ih x0 l =>
    rw [loop]; rotate_left; nofun
    generalize x0 :: l = todo at *
    cases e : Y.round ask up todo with
    | none => exact ⟨nofun, fun k _ => by
        have : (Y.round ask up todo).isSome = true := by rw [round, Option.isSome_map]; exact mapM_all.2 fun y _ => Option.isSome_map.trans (k _ _)
        rw [e] at this; cases this⟩
    | some hs =>
      obtain ⟨p1, p2⟩ := round_spec T tv (fun x m => r _ (s x m)) e
      have nw {y} : y ∈ ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups ↔ (∃ u ∈ hs, y ∈ Y.next u.1 u.2) ∧ y ∉ S := by simp [mem_eraseDups, -Prod.exists]
      rw [Option.bind_some]
      generalize ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups = new at nw
      have rn : ∀ y ∈ new, Y.Rec base bs y := fun y m => let ⟨⟨u, a, b⟩, _⟩ := nw.1 m; let ⟨⟨_, c⟩, d, e, _⟩ := p1 u a; .next (r _ (s _ c)) d e b
      refine (ih (forall_mem_append.2 ⟨r, rn⟩) (forall_mem_map.2 fun _ => mem_append_right _) (forall_mem_append.2
        ⟨fun m u => let ⟨b, v1, v2, v3, v4⟩ := t m u; ⟨b, v1, v2, v3, fun _ k => mem_append_left _ (v4 k)⟩, forall_mem_map.2 fun y m => ⟨_, (p1 y m).2.1, rfl, (p1 y m).2.2.1,
          fun z v => mem_append.2 ((Decidable.em _).imp_right fun n => nw.2 ⟨⟨_, m, v⟩, n⟩)⟩⟩)
        (forall_mem_append.2 ⟨fun x m b mb l1 l2 u => .inr (mem_append.2 ((w x m b mb l1 l2 u).symm.imp_right fun ⟨_, l, l0, a⟩ => mem_map_of_mem (p2 _ a b mb l (Nat.le_trans l0 l) l1 l2 u))),
          fun y m b mb _ _ u => .inl ⟨_, Nat.le_of_lt (T.above y (rn y m) b mb (hit_files u)),
            let ⟨⟨v, a, e⟩, _⟩ := nw.1 m; T.born _ _ _ e ▸ Nat.le_trans (tv.low _ _ _ e) (p1 v a).2.2.2, mem_map_of_mem m⟩⟩)).imp
        (fun g a e => (g a e).imp_right (·.imp_left (append_subset.1 · |>.1))) fun g k w => g k (forall_mem_map.2 fun y m => ?_)
      obtain ⟨⟨v, a, e⟩, _⟩ := nw.1 m
      obtain ⟨⟨_, a1⟩, a2, a3, _⟩ := p1 v a
      have := w _ a1; have := T.born _ _ _ e; have := T.above _ (r _ (s _ a1)) _ a2 (hit_files a3); dsimp only at *; omega
  all_goals exact ⟨fun a e => by rw [loop] at e; cases e; exact ⟨rfl, Subset.refl _, r, t, fun x m b v l1 l2 u => (w x m b v l1 l2 u).resolve_left nofun⟩, fun _ _ => rfl⟩
/-- A session keeps advice good up to c in the epochs asked and holds what the lists gave; with no void answer it ends. -/
theorem sync_spec {a new mu} (g : Y.Good (fun x => min (st x) (c (Y.key x))) base bs a) (e : ∀ x ∈ new, x ∈ base ∧ lo (Y.key x) ≤ Y.t x) (l0 : ∀ x, lo (Y.key x) ≤ st x)
    (u : ∀ x, cur x ≤ c (Y.key x) ∧ ∀ t < cur x, t / Y.E < up x) :
    (∀ a', Y.sync ask up st h tip a new mu = some a' → a'.h = h ∧ a.S ++ new ⊆ a'.S ∧ Y.Good cur base bs a') ∧
    ((∀ f k, (ask f k).isSome = true) → (Y.sync ask up st h tip a new mu).isSome = true) := by
  refine (loop_spec T tv (forall_mem_append.2 ⟨g.S, fun x m => .base (e x (mem_filter.1 m).1).1⟩) (forall_mem_append.2
      ⟨forall_mem_map.2 fun _ m => mem_append_left _ (mem_filter.1 m).1, forall_mem_map.2 fun _ => mem_append_right _⟩)
    (fun m u => let ⟨b, v1, v2, v3, v4⟩ := g.tru m u; ⟨b, v1, v2, v3, fun _ k => mem_append_left _ (v4 k)⟩)
    (forall_mem_append.2 ⟨fun x m b mb l1 _ u => ?_, fun x m b mb _ _ u => let ⟨e1, e2⟩ := e x (mem_filter.1 m).1
      .inl ⟨_, Nat.le_of_lt (T.above x (.base e1) b mb (hit_files u)), e2, mem_append_right _ (mem_map_of_mem m)⟩⟩)).imp (fun k a' e => ?_) fun k w => k w fun _ _ => by omega
  · refine (Decidable.em _).symm.imp_left fun n => ⟨_, Nat.max_le.2 ⟨Nat.le_of_lt (T.above x (g.S x m) b mb (hit_files u)),
      Nat.le_of_not_lt fun l => n (g.all x m b mb (Nat.lt_min.2 ⟨l, l1⟩) u)⟩, Nat.le_trans (l0 x) (Nat.le_max_right ..), mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨m, ?_⟩))⟩
    simp only [Bool.not_eq_true', any_eq_false, beq_iff_eq, Bool.and_eq_true]
    rintro d md ⟨rfl, _⟩
    obtain ⟨b', mb', e1, f, _⟩ := g.tru d md
    cases T.once _ (g.S _ m) b mb b' mb' (hit_files u) (hit_files f); exact n (e1 ▸ md)
  · obtain ⟨k1, k2, k3, k4, k5⟩ := k a' e
    exact ⟨k1, fun x m => k2 (mem_append.2 ((Decidable.em _).imp_right fun n => mem_filter.2 ⟨(mem_append.1 m).resolve_left n, by simpa using n⟩)),
      k3, k4, fun x m b mb v => k5 x m b mb (Nat.lt_of_lt_of_le v (u x).1) ((u x).2 _ v)⟩
end Sys
end LedgerRules.LightReaderBox
#print axioms LedgerRules.LightReaderBox.Sys.sync_spec
#print axioms LedgerRules.LightReaderBox.Sys.Good.cut
#print axioms LedgerRules.LightReaderBox.Sys.Good.whole
