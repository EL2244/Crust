import ShieldedLedger.QueuedTries
/-! The pruned validator state, its filing and update rules (with the nonzero test on nullifiers). -/
namespace ShieldedLedgerModel
open Tm (z H)

structure Params where
  dig : Dig
  c : Nat := 5
  g : Nat := 8       -- anchor grid
  G : Nat := 64      -- t - G <= h
  K : Nat := 64      -- snapshots at grid heights in [t-K, t-1] (the last 8) hold the window open
  fin : Nat := 128
  finMid : Nat := 192
  big : Nat := 256
  small : Nat := 16
  cap : Nat := 1024
  on : Bool := true  -- update items enabled
  -- rule switches, for the negative examples only
  rNz : Bool := true
  rFresh : Bool := true
  rUx : Bool := true
  rKd : Bool := true
  rCl : Bool := true

def Params.ok (P : Params) : Prop :=
  P.G ≤ P.K ∧ P.rNz = true ∧ P.rFresh = true ∧ P.rUx = true ∧ P.rKd = true ∧ P.rCl = true

abbrev Shard := List (Fin 8)
def shard (P : Params) (nf : Tm) : Shard := (List.range P.c).map (P.dig nf)

structure Kept where
  root : Tm
  F : Nat
  b : Nat   -- the pair is the one after block b
structure Sh where
  F : Nat := 0
  root : Tm := Zr
  kept : List Kept := []
  base : Nat := 0
  win : List (Tm × Nat) := []   -- Log[base..) with filing heights
structure QS where
  t : Nat
  sh : Shard → Sh
def QS.init : QS := ⟨0, fun _ => {}⟩
def QS.set (q : QS) (s : Shard) (x : Sh) : QS := ⟨q.t, fun s' => if s' = s then x else q.sh s'⟩

/-- node rj p: the cell is active under d' = H_cl(.. nf_j, rj ..); the node checked X(rj, nf_j) unless rj = 0.
rCl: this clause counts only with e_j = 1, so rj is the root at the anchor. -/
inductive How | isZ | raw (p : Path) | node (rj : Tm) (p : Path)
structure Ev where
  h : Nat   -- the anchor of the version
  rt : Tm
  how : How

def evOK (P : Params) (nf : Tm) (e : Ev) : Bool :=
  match e.how with
  | .isZ => e.rt = Zr
  | .raw p => xCheck P.dig P.c e.rt nf p
  | .node rj p => (P.rCl → rj = e.rt) ∧ (rj ≠ z → xCheck P.dig P.c rj nf p ∧ p.sibs.length ≤ 17)

def named (P : Params) (t : Nat) (x : Sh) (h : Nat) (rt : Tm) : Bool :=
  ∃ k ∈ x.kept, k.root = rt ∧ k.b = h ∧ t ≤ h + P.G

/-- The nonzero test and the filing rules for one nullifier. -/
def qtFile (P : Params) (q : QS) (nf : Tm) (e : Ev) : Option QS :=
  let x := q.sh (shard P nf)
  if (P.rNz → nf ≠ z) ∧ (P.rFresh → nf ∉ x.win.map (·.1)) ∧ named P q.t x e.h e.rt ∧ evOK P nf e then
    some (q.set (shard P nf) { x with win := x.win ++ [(nf, q.t)] })
  else none

/-- An update item with the witness of its update fact. -/
structure Item where
  s : Shard
  n : Nat
  rt' : Tm
  keys : List Tm
  ws : List (Path × Nat)

def Params.deep (P : Params) (n : Nat) : Nat := if n = P.big then P.fin else P.finMid

def qtItem (P : Params) (q : QS) (it : Item) : Option QS :=
  let x := q.sh it.s
  let ks := (x.win.drop (x.F - x.base)).take it.n
  let kb := (x.win.drop (x.F - x.base)).take P.big
  if (it.n = P.big ∨ it.n = P.small) ∧ kb.length = P.big ∧
      (∀ k ∈ kb, k.2 + P.deep it.n ≤ q.t) ∧
      it.keys.length = it.n ∧ (P.rKd → kdc it.keys = kdc (ks.map (·.1))) ∧
      uRun P.rUx P.dig P.c x.root it.keys it.ws = some it.rt' then
    some (q.set it.s { x with F := x.F + it.n, root := it.rt' })
  else none

def qtItems (P : Params) : QS → List Item → Option QS
  | q, [] => some q
  | q, it :: l => (qtItem P q it).bind (fun q' => qtItems P q' l)

def least (F : Nat) : List Kept → Nat
  | [] => F
  | k :: l => min k.F (least F l)

/-- After block t: record the pair at grid heights. -/
def snap (P : Params) (t : Nat) (x : Sh) : Sh :=
  if t % P.g = 0 then { x with kept := ⟨x.root, x.F, t⟩ :: x.kept } else x

/-- Before block t: forget old pairs, cut the window at the least F kept. -/
def prune (P : Params) (t : Nat) (x : Sh) : Sh :=
  let b' := least x.F (x.kept.filter (fun k => t ≤ k.b + P.K))
  { x with kept := x.kept.filter (fun k => t ≤ k.b + max P.G P.K), base := b', win := x.win.drop (b' - x.base) }

/-- End of block: update items, then pruning, height + 1. -/
def qtEnd (P : Params) (q : QS) (its : List Item) : Option QS :=
  if its.length ≤ P.cap ∧ (P.on = false → its.length = 0) then
    (qtItems P q its).map (fun q' => ⟨q'.t + 1, fun s => prune P (q'.t + 1) (snap P q'.t (q'.sh s))⟩)
  else none

def slog (P : Params) (s : Shard) (log : List Tm) : List Tm := log.filter (fun k => shard P k = s)

structure ShInv (P : Params) (t : Nat) (x : Sh) (L : List Tm) : Prop where
  win : x.win.map (·.1) = L.drop x.base
  bF : x.base ≤ x.F
  FL : x.F ≤ L.length
  root : Canon P.dig P.c (L.take x.F) x.root
  kept : ∀ k ∈ x.kept, k.F ≤ L.length ∧ Canon P.dig P.c (L.take k.F) k.root ∧ (t ≤ k.b + P.K → x.base ≤ k.F)

/-- One snapshot for every anchor that the age rule allows, and only one. -/
structure Snaps (P : Params) (t : Nat) (l : List Kept) : Prop where
  ex : ∀ h, h % P.g = 0 → h < t → t ≤ h + P.G → ∃ k ∈ l, k.b = h
  lt : ∀ k ∈ l, k.b < t
  one : l.Pairwise (fun k k' => k'.b < k.b)

/-- log = every nullifier ever filed, oldest first; it is not part of the state. -/
def Inv (P : Params) (q : QS) (log : List Tm) : Prop :=
  (z ∉ log ∧ ∀ s, Snaps P q.t (q.sh s).kept) ∧ ∀ s, ShInv P q.t (q.sh s) (slog P s log)

theorem Inv_init (P) : Inv P QS.init [] :=
  ⟨⟨by simp, fun _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), by simp [QS.init], .nil⟩⟩, fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, .leaf _ _ (by simp [slog]), by simp [QS.init]⟩⟩

theorem slog_snoc (P s log nf) :
    slog P s (log ++ [nf]) = if s = shard P nf then slog P s log ++ [nf] else slog P s log := by
  unfold slog
  split
  · rename_i h; simp [List.filter_append, h]
  · rename_i h
    have : ¬ shard P nf = s := fun e => h e.symm
    simp [List.filter_append, this]

theorem mem_split {L : List Tm} {x b f} (h : b ≤ f) (m : x ∈ L) : x ∈ L.take f ∨ x ∈ L.drop b := by
  rw [← List.take_append_drop f L] at m
  rcases List.mem_append.1 m with m | m
  · exact .inl m
  · refine .inr ?_
    rw [show f = b + (f - b) by omega, ← List.drop_drop] at m
    exact List.mem_of_mem_drop m

theorem Canon.ne_z {dig i L r} (h : Canon dig i L r) : r ≠ z := by
  cases h <;> simp [leafOf, leaf3, leafD, ShieldedLedgerModel.node]

theorem ev_sound {P : Params} {L nf e} (r : P.rCl = true) (h : Canon P.dig P.c L e.rt) (hz : z ∉ L) (ok : evOK P nf e = true) :
    nf ∉ L := by
  unfold evOK at ok
  split at ok
  · simp at ok; rw [ok] at h; simp [zr_empty h hz]
  · exact xCheck_sound h ok
  · simp only [decide_eq_true_eq] at ok
    rw [ok.1 r] at ok; exact xCheck_sound h (ok.2 h.ne_z).1

theorem file_sound {P q log nf e q'} (hP : P.ok) (I : Inv P q log) (h : qtFile P q nf e = some q') :
    nf ∉ log ∧ Inv P q' (log ++ [nf]) := by
  obtain ⟨hG, r1, r2, -, -, r5⟩ := hP
  simp only [qtFile] at h
  split at h
  case isFalse => simp at h
  rename_i g
  obtain ⟨g1, g2, g3, g4⟩ := g
  have g1 := g1 r1
  have g2 := g2 r2
  have S := I.2 (shard P nf)
  have hz : ∀ f, z ∉ (slog P (shard P nf) log).take f :=
    fun f m => I.1.1 (List.mem_filter.1 (List.mem_of_mem_take m)).1
  constructor
  · intro m
    have m' : nf ∈ slog P (shard P nf) log := List.mem_filter.2 ⟨m, by simp⟩
    rw [S.win] at g2
    simp only [named, decide_eq_true_eq] at g3
    obtain ⟨k, hk, g3, g5, g6⟩ := g3
    · obtain ⟨_, k2, k3⟩ := S.kept k hk
      rcases mem_split (k3 (by omega)) m' with m | m
      · exact ev_sound r5 (g3 ▸ k2) (hz _) g4 m
      · exact g2 m
  · cases h
    refine ⟨⟨by simp [I.1.1, g1.symm], fun s => ?_⟩, fun s => ?_⟩
    · simp only [QS.set]; split
      · exact I.1.2 _
      · exact I.1.2 s
    rw [slog_snoc]
    simp only [QS.set]
    split
    · rename_i e; subst e
      have := S.bF; have := S.FL
      refine ⟨?_, S.bF, by simp; omega, ?_, fun k hk => ?_⟩
      · simp only [List.map_append, S.win]
        rw [List.drop_append_of_le_length (by omega)]; rfl
      · rw [List.take_append_of_le_length S.FL]; exact S.root
      · obtain ⟨k1, k2, k3⟩ := S.kept k hk
        exact ⟨by simp; omega, by rw [List.take_append_of_le_length k1]; exact k2, k3⟩
    · exact I.2 s

theorem file_height {P q nf e q'} (h : qtFile P q nf e = some q') : q'.t = q.t := by
  simp only [qtFile] at h
  split at h <;> cases h; rfl

/-- No burn at the backend: under any anchor that the age rule allows, an unfiled nonzero value has evidence (a raw path). -/
theorem file_complete {P q log nf h} (I : Inv P q log) (hz : nf ≠ z) (hn : nf ∉ log)
    (h1 : h % P.g = 0) (h2 : h < q.t) (h3 : q.t ≤ h + P.G) :
    ∃ e q', e.h = h ∧ qtFile P q nf e = some q' := by
  have S := I.2 (shard P nf)
  have hn' : nf ∉ slog P (shard P nf) log := fun m => hn (List.mem_filter.1 m).1
  obtain ⟨k, hk, kb⟩ := (I.1.2 (shard P nf)).ex h h1 h2 h3
  obtain ⟨p, hp⟩ := xCheck_complete (S.kept k hk).2.1 hz (fun m => hn' (List.mem_of_mem_take m))
  refine ⟨⟨h, k.root, .raw p⟩, ?_⟩
  simp only [qtFile, true_and]
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine ⟨fun _ => hz, fun _ => ?_, decide_eq_true ⟨k, hk, rfl, kb, h3⟩, hp⟩
    rw [S.win]; exact fun m => hn' (List.mem_of_mem_drop m)

theorem keys_eq {P t x L} (S : ShInv P t x L) (n) :
    ((x.win.drop (x.F - x.base)).take n).map (·.1) = (L.drop x.F).take n := by
  have := S.bF
  rw [List.map_take, List.map_drop, S.win, List.drop_drop, show x.base + (x.F - x.base) = x.F by omega]

theorem item_sound {P q log it q'} (hP : P.ok) (I : Inv P q log) (h : qtItem P q it = some q') :
    Inv P q' log ∧ q'.t = q.t := by
  obtain ⟨-, -, -, r3, r4, -⟩ := hP
  simp only [qtItem] at h
  split at h
  case isFalse => simp at h
  rename_i g
  obtain ⟨-, -, -, g5, g6, g7⟩ := g
  have S := I.2 it.s
  have e := kdc_inj (g6 r4)
  rw [keys_eq S] at e
  cases h
  refine ⟨⟨⟨I.1.1, fun s => ?_⟩, fun s => ?_⟩, rfl⟩
  · simp only [QS.set]; split
    · exact I.1.2 _
    · exact I.1.2 s
  simp only [QS.set]
  split
  · rename_i es; subst es
    have := S.bF; have := S.FL
    rw [e] at g5 g7; rw [r3] at g7
    have u := uRun_sound S.root (by
      rw [← List.take_add]; exact fun m => I.1.1 (List.mem_filter.1 (List.mem_of_mem_take m)).1) g7
    rw [← List.take_add] at u
    refine ⟨S.win, by simp; omega, ?_, u.1, fun k hk => ?_⟩
    · simp at g5 ⊢; omega
    · exact S.kept k hk
  · exact I.2 s

theorem items_sound {P log} (hP : P.ok) : ∀ {its q q'}, Inv P q log → qtItems P q its = some q' →
    Inv P q' log ∧ q'.t = q.t
  | [], _, _, I, h => by cases h; exact ⟨I, rfl⟩
  | _ :: _, _, _, I, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b⟩ := item_sound hP I h1
    obtain ⟨c, d⟩ := items_sound hP a h2
    exact ⟨c, d.trans b⟩

theorem least_le (F) : ∀ l, least F l ≤ F ∧ ∀ k ∈ l, least F l ≤ k.F
  | [] => ⟨Nat.le_refl _, by simp⟩
  | k :: l => by
    obtain ⟨a, b⟩ := least_le F l
    refine ⟨by simp only [least]; omega, fun k' hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · simp only [least]; omega
    · have := b k' hk; simp only [least]; omega
theorem le_least {F b} (h : b ≤ F) : ∀ l : List Kept, (∀ k ∈ l, b ≤ k.F) → b ≤ least F l
  | [], _ => h
  | k :: l, g => by
    have := le_least h l (fun k' hk => g k' (by simp [hk]))
    have := g k (by simp)
    simp only [least]; omega

theorem prune_sound {P t x L} (S : ShInv P t x L) : ShInv P (t+1) (prune P (t+1) x) L := by
  have lo := le_least S.bF (x.kept.filter (fun k => t + 1 ≤ k.b + P.K)) (fun k hk => by
    have := List.mem_filter.1 hk
    exact (S.kept k this.1).2.2 (by have := this.2; simp at this; omega))
  have hi := least_le x.F (x.kept.filter (fun k => t + 1 ≤ k.b + P.K))
  refine ⟨?_, hi.1, S.FL, S.root, fun k hk => ?_⟩
  · simp only [prune]
    rw [List.map_drop, S.win, List.drop_drop]; congr 1; omega
  · have hk := (List.mem_filter.1 hk).1
    exact ⟨(S.kept k hk).1, (S.kept k hk).2.1, fun g => hi.2 k (List.mem_filter.2 ⟨hk, by simpa using g⟩)⟩

theorem snap_sound {P t x L} (S : ShInv P t x L) : ShInv P t (snap P t x) L := by
  unfold snap; split
  · refine ⟨S.win, S.bF, S.FL, S.root, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨S.FL, S.root, fun _ => S.bF⟩
    · exact S.kept k hk
  · exact S
theorem snap_mem {P t x k} (h : k ∈ x.kept) : k ∈ (snap P t x).kept := by
  unfold snap; split
  · exact List.mem_cons_of_mem _ h
  · exact h
theorem snaps_step {P t x} (S : Snaps P t x.kept) : Snaps P (t+1) (prune P (t+1) (snap P t x)).kept := by
  refine ⟨fun h h1 h2 h3 => ?_, fun k hk => ?_, List.Pairwise.filter _ ?_⟩
  · have : ∃ k ∈ (snap P t x).kept, k.b = h := by
      rcases Nat.lt_or_ge h t with g | g
      · obtain ⟨k, a, b⟩ := S.ex h h1 g (by omega); exact ⟨k, snap_mem a, b⟩
      · have : h = t := by omega
        subst this; exact ⟨⟨x.root, x.F, h⟩, by simp [snap, h1], rfl⟩
    obtain ⟨k, a, b⟩ := this
    exact ⟨k, List.mem_filter.2 ⟨a, by simp; omega⟩, b⟩
  · have hk := (List.mem_filter.1 hk).1
    unfold snap at hk; split at hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · simp
      · have := S.lt k hk; omega
    · have := S.lt k hk; omega
  · unfold snap; split
    · exact List.pairwise_cons.2 ⟨S.lt, S.one⟩
    · exact S.one

theorem end_sound' {P q log its q'} (hP : P.ok) (I : Inv P q log) (h : qtEnd P q its = some q') :
    Inv P q' log ∧ q'.t = q.t + 1 := by
  unfold qtEnd at h
  split at h
  case isFalse => simp at h
  obtain ⟨q1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b⟩ := items_sound hP I h1
  exact ⟨⟨⟨a.1.1, fun s => snaps_step (a.1.2 s)⟩, fun s => prune_sound (snap_sound (a.2 s))⟩, by simp [b]⟩
theorem end_sound {P q log its q'} (hP : P.ok) (I : Inv P q log) (h : qtEnd P q its = some q') :
    Inv P q' log := (end_sound' hP I h).1
/-- Pruning can always go on: P.big keys past F, all deep for n, with the shard log separated below digit N, admit an item of n keys. -/
theorem item_complete {P q log s n N} (hP : P.ok) (I : Inv P q log) (hn : n = P.big ∨ n = P.small)
    (hd : n ≤ P.big) (hl : (q.sh s).F + P.big ≤ (slog P s log).length)
    (deep : ∀ k ∈ (((q.sh s).win.drop ((q.sh s).F - (q.sh s).base)).take P.big),
      k.2 + P.deep n ≤ q.t)
    (sep : Sep P.dig P.c N (slog P s log)) :
    ∃ it q', it.s = s ∧ it.n = n ∧ qtItem P q it = some q' := by
  have S := I.2 s
  have e := keys_eq S n
  obtain ⟨ws, r, u⟩ := uRun_complete (N := N) (ks := ((slog P s log).drop (q.sh s).F).take n) S.root
    (by rw [← List.take_add]; exact fun m => I.1.1 (List.mem_filter.1 (List.mem_of_mem_take m)).1)
    (by rw [← List.take_add]; exact List.Pairwise.sublist (List.take_sublist _ _) sep)
  have len : (((slog P s log).drop (q.sh s).F).take n).length = n := by simp; omega
  refine ⟨⟨s, n, r, ((slog P s log).drop (q.sh s).F).take n, ws⟩, ?_⟩
  simp only [qtItem, true_and]
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine ⟨hn, ?_, deep, len, fun _ => by rw [e], by rw [hP.2.2.2.1]; exact u⟩
    have := congrArg List.length (keys_eq S P.big)
    simp at this ⊢; omega

/-- Separation inside a shard follows from separation of full keys. -/
theorem sep_shard {P : Params} {s log N} (h : Sep P.dig 0 N log) : Sep P.dig P.c N (slog P s log) := by
  refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ h)
  intro a b ha hb ⟨l, _, h2, h3⟩
  refine ⟨l, Nat.le_of_not_lt fun g => h3 ?_, h2, h3⟩
  have e : shard P a = shard P b := by
    have h1 := (List.mem_filter.1 ha).2; have h2 := (List.mem_filter.1 hb).2
    simp at h1 h2; rw [h1, h2]
  exact List.map_inj_left.1 e l (by simpa using g)

/-! Whole runs. -/
inductive Op | file (nf : Tm) (e : Ev) | fin (its : List Item)
def qtRun (P : Params) : QS → List Op → Option QS
  | q, [] => some q
  | q, .file nf e :: l => (qtFile P q nf e).bind (fun q' => qtRun P q' l)
  | q, .fin its :: l => (qtEnd P q its).bind (fun q' => qtRun P q' l)
def filedBy : List Op → List Tm
  | [] => []
  | .file nf _ :: l => nf :: filedBy l
  | .fin _ :: l => filedBy l

theorem run_sound {P} (hP : P.ok) : ∀ {ops q log q'}, Inv P q log → log.Nodup → qtRun P q ops = some q' →
    Inv P q' (log ++ filedBy ops) ∧ (log ++ filedBy ops).Nodup
  | [], _, _, _, I, nd, h => by cases h; simpa [filedBy] using ⟨I, nd⟩
  | .file nf e :: l, _, log, _, I, nd, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b⟩ := file_sound hP I h1
    have := run_sound hP b (List.nodup_append.2 ⟨nd, by simp, fun x hx y hy => by
      simp at hy; subst hy; exact fun e => a (e ▸ hx)⟩) h2
    simpa [filedBy] using this
  | .fin its :: l, _, _, _, I, nd, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact run_sound (ops := l) hP (end_sound hP I h1) nd h2

/-- No value is filed twice, whatever evidence and items are supplied. -/
theorem no_double_filing {P ops q'} (hP : P.ok) (h : qtRun P QS.init ops = some q') : (filedBy ops).Nodup := by
  simpa using (run_sound hP (Inv_init P) List.nodup_nil h).2

/-! Evidence is not voided early: the root after block t0 stays usable while t <= t0 + G. -/
def Live (q : QS) (s : Shard) (rt : Tm) (t0 : Nat) : Prop :=
  ∃ k ∈ (q.sh s).kept, k.root = rt ∧ k.b = t0
theorem live_file {P q nf e q' s rt t0} (L : Live q s rt t0) (h : qtFile P q nf e = some q') : Live q' s rt t0 := by
  simp only [qtFile] at h
  split at h <;> cases h
  simp only [Live, QS.set]; split
  · rename_i e; subst e; exact L
  · exact L
theorem live_item {P q it q' s rt t0} (L : Live q s rt t0) (h : qtItem P q it = some q') : Live q' s rt t0 := by
  simp only [qtItem] at h
  split at h <;> cases h
  simp only [Live, QS.set]; split
  · rename_i e; subst e; exact L
  · exact L
theorem live_items {P s rt t0} : ∀ {its q q'}, Live q s rt t0 → qtItems P q its = some q' → Live q' s rt t0
  | [], _, _, L, h => by cases h; exact L
  | _ :: _, _, _, L, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact live_items (live_item L h1) h2
theorem live_end {P q its q' s rt t0} (L : Live q s rt t0) (h : qtEnd P q its = some q') (ht : q'.t ≤ t0 + P.G) :
    Live q' s rt t0 := by
  unfold qtEnd at h
  split at h
  case isFalse => simp at h
  obtain ⟨q1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨k, c, d, e⟩ := live_items L h1
  refine ⟨k, List.mem_filter.2 ⟨snap_mem c, ?_⟩, d, e⟩
  simp at ht ⊢; omega
theorem run_mono {P} (hP : P.ok) : ∀ {ops q log q'}, Inv P q log → qtRun P q ops = some q' → q.t ≤ q'.t
  | [], _, _, _, _, h => by cases h; exact Nat.le_refl _
  | .file _ _ :: l, _, _, _, I, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have := run_mono (ops := l) hP (file_sound hP I h1).2 h2
    have := file_height h1; omega
  | .fin _ :: l, _, _, _, I, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have := run_mono (ops := l) hP (end_sound hP I h1) h2
    have := (end_sound' hP I h1).2; omega
theorem live_run {P s rt t0} (hP : P.ok) : ∀ {ops q log q'}, Inv P q log → Live q s rt t0 →
    qtRun P q ops = some q' → q'.t ≤ t0 + P.G → Live q' s rt t0
  | [], _, _, _, _, L, h, _ => by cases h; exact L
  | .file _ _ :: l, _, _, _, I, L, h, ht => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact live_run (ops := l) hP (file_sound hP I h1).2 (live_file L h1) h2 ht
  | .fin _ :: l, _, _, _, I, L, h, ht => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have := run_mono hP (end_sound hP I h1) h2
    exact live_run (ops := l) hP (end_sound hP I h1) (live_end L h1 (by omega)) h2 ht
/-- Evidence lives as long as its version: what is accepted in q is accepted in every later state up to
height h + G, whatever items were applied, unless nf itself was filed meanwhile. -/
theorem path_lives {P q log ops q' nf e q1} (hP : P.ok) (I : Inv P q log) (nd : log.Nodup)
    (x : qtFile P q nf e = some q1) (h : qtRun P q ops = some q')
    (ht : q'.t ≤ e.h + P.G) (hn : nf ∉ log ++ filedBy ops) : ∃ q'', qtFile P q' nf e = some q'' := by
  simp only [qtFile] at x
  split at x
  case isFalse => simp at x
  rename_i g
  obtain ⟨g1, -, g3, g4⟩ := g
  obtain ⟨k, a, b, c, -⟩ := of_decide_eq_true g3
  obtain ⟨k, a, b, c⟩ := live_run (s := shard P nf) hP I ⟨k, a, b, c⟩ h ht
  have S := (run_sound hP I nd h).1.2 (shard P nf)
  simp only [qtFile]
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine ⟨g1, fun _ => ?_, decide_eq_true ⟨k, a, b, c, ht⟩, g4⟩
    rw [S.win]; exact fun m => hn (List.mem_filter.1 (List.mem_of_mem_drop m)).1

/-! Update items switched off. -/
def ItemsOff (q : QS) : Prop := ∀ s, (q.sh s).F = 0 ∧ (q.sh s).root = Zr ∧ (∀ k ∈ (q.sh s).kept, k.root = Zr) ∧ (q.sh s).base = 0
theorem itemsOff_init : ItemsOff QS.init := fun _ => ⟨rfl, rfl, by simp [QS.init], rfl⟩
theorem itemsOff_file {P q nf e q'} (D : ItemsOff q) (h : qtFile P q nf e = some q') : ItemsOff q' := by
  simp only [qtFile] at h
  split at h <;> cases h
  intro s; simp only [QS.set]; split
  · exact D _
  · exact D s
theorem itemsOff_end {P q its q'} (off : P.on = false) (D : ItemsOff q) (h : qtEnd P q its = some q') : ItemsOff q' := by
  unfold qtEnd at h
  split at h
  case isFalse => simp at h
  rename_i g
  rw [List.length_eq_zero_iff.1 (g.2 off)] at h
  cases h
  intro s; obtain ⟨a, b, c, d⟩ := D s
  have f : (snap P q.t (q.sh s)).F = 0 := by unfold snap; split <;> exact a
  refine ⟨f, by simp only [prune]; unfold snap; split <;> exact b, fun k hk => ?_, ?_⟩
  · have hk := (List.mem_filter.1 hk).1
    unfold snap at hk; split at hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact b
      · exact c k hk
    · exact c k hk
  · simp only [prune, f]; exact Nat.le_zero.1 (least_le 0 _).1
/-- With update items off the rule is the native set: the window is the whole shard log and evidence (Z) is free. -/
theorem items_off_native {P q log} (hP : P.ok) (I : Inv P q log) (D : ItemsOff q) :
    (∀ s, (q.sh s).win.map (·.1) = slog P s log) ∧
    ∀ nf h, h % P.g = 0 → h < q.t → q.t ≤ h + P.G →
      ((qtFile P q nf ⟨h, Zr, .isZ⟩).isSome = true ↔ nf ≠ z ∧ nf ∉ log) := by
  have w : ∀ s, (q.sh s).win.map (·.1) = slog P s log := fun s => by
    rw [(I.2 s).win, (D s).2.2.2]; rfl
  refine ⟨w, fun nf h h1 h2 h3 => ?_⟩
  obtain ⟨k, hk, kb⟩ := (I.1.2 (shard P nf)).ex h h1 h2 h3
  have nm : named P q.t (q.sh (shard P nf)) h Zr = true := decide_eq_true ⟨k, hk, (D _).2.2.1 k hk, kb, h3⟩
  obtain ⟨-, r1, r2, -⟩ := hP
  simp [qtFile, w, r1, r2, nm, evOK, slog]
end ShieldedLedgerModel
