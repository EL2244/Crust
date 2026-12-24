import ShieldedLedger.PrunedValidatorExamples
/-! An upgrade at height A raises c by one. Pointers become relative (the pruned validator cannot count old keys). -/
namespace ShieldedLedgerModel
open Tm (z H)
variable {A : Nat}

/-- Inv with snapshots promised only for anchors >= A -/
def SnapsA (A : Nat) (P : Params) (t : Nat) (l : List Kept) : Prop :=
  ∀ h, A ≤ h → h % P.g = 0 → h < t → t ≤ h + P.G → ∃ k ∈ l, k.b = h
def InvA (A : Nat) (P : Params) (q : QS) (log : List Tm) : Prop :=
  (z ∉ log ∧ ∀ s, SnapsA A P q.t (q.sh s).kept) ∧ ∀ s, ShInv P q.t (q.sh s) (slog P s log)
theorem Inv.toA {P q log} (I : Inv P q log) : InvA 0 P q log := ⟨⟨I.1.1, fun s h _ => (I.1.2 s).ex h⟩, I.2⟩

theorem file_soundA {P q log nf e q'} (hP : P.ok) (I : InvA A P q log) (h : qtFile P q nf e = some q') :
    nf ∉ log ∧ InvA A P q' (log ++ [nf]) := by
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

theorem file_completeA {P q log nf h} (I : InvA A P q log) (hz : nf ≠ z) (hn : nf ∉ log)
    (h0 : A ≤ h) (h1 : h % P.g = 0) (h2 : h < q.t) (h3 : q.t ≤ h + P.G) :
    ∃ e q', e.h = h ∧ qtFile P q nf e = some q' := by
  have S := I.2 (shard P nf)
  have hn' : nf ∉ slog P (shard P nf) log := fun m => hn (List.mem_filter.1 m).1
  obtain ⟨k, hk, kb⟩ := (I.1.2 (shard P nf)) h h0 h1 h2 h3
  obtain ⟨p, hp⟩ := xCheck_complete (S.kept k hk).2.1 hz (fun m => hn' (List.mem_of_mem_take m))
  refine ⟨⟨h, k.root, .raw p⟩, ?_⟩
  simp only [qtFile, true_and]
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine ⟨fun _ => hz, fun _ => ?_, decide_eq_true ⟨k, hk, rfl, kb, h3⟩, hp⟩
    rw [S.win]; exact fun m => hn' (List.mem_of_mem_drop m)

theorem item_soundA {P q log it q'} (hP : P.ok) (I : InvA A P q log) (h : qtItem P q it = some q') :
    InvA A P q' log ∧ q'.t = q.t := by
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

theorem items_soundA {P log} (hP : P.ok) : ∀ {its q q'}, InvA A P q log → qtItems P q its = some q' →
    InvA A P q' log ∧ q'.t = q.t
  | [], _, _, I, h => by cases h; exact ⟨I, rfl⟩
  | _ :: _, _, _, I, h => by
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b⟩ := item_soundA hP I h1
    obtain ⟨c, d⟩ := items_soundA hP a h2
    exact ⟨c, d.trans b⟩

theorem snaps_stepA {P t x} (S : SnapsA A P t x.kept) : SnapsA A P (t+1) (prune P (t+1) (snap P t x)).kept := by
  intro h h0 h1 h2 h3
  have : ∃ k ∈ (snap P t x).kept, k.b = h := by
    rcases Nat.lt_or_ge h t with g | g
    · obtain ⟨k, a, b⟩ := S h h0 h1 g (by omega); exact ⟨k, snap_mem a, b⟩
    · have : h = t := by omega
      subst this; exact ⟨⟨x.root, x.F, h⟩, by simp [snap, h1], rfl⟩
  obtain ⟨k, a, b⟩ := this
  exact ⟨k, List.mem_filter.2 ⟨a, by simp; omega⟩, b⟩
theorem end_soundA {P q log its q'} (hP : P.ok) (I : InvA A P q log) (h : qtEnd P q its = some q') :
    InvA A P q' log ∧ q'.t = q.t + 1 := by
  unfold qtEnd at h
  split at h
  case isFalse => simp at h
  obtain ⟨q1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b⟩ := items_soundA hP I h1
  exact ⟨⟨⟨a.1.1, fun s => snaps_stepA (a.1.2 s)⟩, fun s => prune_sound (snap_sound (a.2 s))⟩, by simp [b]⟩

/-! the rules read pointers only relative to each other -/
def shK (o : Nat) (k : Kept) : Kept := { k with F := k.F + o }
def shS (o : Nat) (x : Sh) : Sh := { x with F := x.F + o, base := x.base + o, kept := x.kept.map (shK o) }
def shift (off : Shard → Nat) (q : QS) : QS := ⟨q.t, fun s => shS (off s) (q.sh s)⟩
theorem shift_set (off q s x) : shift off (QS.set q s x) = (shift off q).set s (shS (off s) x) := by
  simp only [shift, QS.set]; congr 1; funext s'; split
  · rename_i e; rw [e]
  · rfl
theorem shift_file (P off q nf e) : qtFile P (shift off q) nf e = (qtFile P q nf e).map (shift off) := by
  have nm : named P (shift off q).t ((shift off q).sh (shard P nf)) e.h e.rt = named P q.t (q.sh (shard P nf)) e.h e.rt := by
    unfold named; refine decide_eq_decide.2 ?_
    exact ⟨fun ⟨k, a, b⟩ => by obtain ⟨k', a', rfl⟩ := List.mem_map.1 a; exact ⟨k', a', b⟩,
      fun ⟨k, a, b⟩ => ⟨_, List.mem_map_of_mem a, b⟩⟩
  have w : ((shift off q).sh (shard P nf)).win = (q.sh (shard P nf)).win := rfl
  simp only [qtFile, nm, w]
  split
  · rw [Option.map_some, shift_set]; rfl
  · rfl
theorem shift_item (P off q it) : qtItem P (shift off q) it = (qtItem P q it).map (shift off) := by
  have d : ((shift off q).sh it.s).F - ((shift off q).sh it.s).base = (q.sh it.s).F - (q.sh it.s).base := by
    simp only [shift, shS]; omega
  have w : ((shift off q).sh it.s).win = (q.sh it.s).win := rfl
  have r : ((shift off q).sh it.s).root = (q.sh it.s).root := rfl
  have t : (shift off q).t = q.t := rfl
  simp only [qtItem, d, w, r, t]
  split
  · rw [Option.map_some, shift_set]; simp only [shift, shS, Nat.add_right_comm]
  · rfl
theorem shift_items (P off) : ∀ its q, qtItems P (shift off q) its = (qtItems P q its).map (shift off)
  | [], _ => rfl
  | it :: l, q => by
    simp only [qtItems, shift_item]
    cases qtItem P q it with
    | none => rfl
    | some q1 => exact shift_items P off l q1
theorem least_sh (F o) : ∀ l, least (F + o) (l.map (shK o)) = least F l + o
  | [] => rfl
  | k :: l => by simp only [List.map_cons, least, least_sh F o l, shK]; omega
theorem shift_ps (P t o x) : prune P (t+1) (snap P t (shS o x)) = shS o (prune P (t+1) (snap P t x)) := by
  have a : snap P t (shS o x) = shS o (snap P t x) := by unfold snap; split <;> rfl
  have f : ∀ (n) (l : List Kept), (l.map (shK o)).filter (fun k => t + 1 ≤ k.b + n) = (l.filter (fun k => t + 1 ≤ k.b + n)).map (shK o) :=
    fun n l => by rw [List.filter_map]; rfl
  rw [a]; generalize snap P t x = y
  simp only [prune, shS, f, least_sh, Nat.add_sub_add_right]
theorem shift_end (P off q its) : qtEnd P (shift off q) its = (qtEnd P q its).map (shift off) := by
  simp only [qtEnd, shift_items]
  split
  · cases qtItems P q its with
    | none => rfl
    | some q1 => simp only [Option.map_some, shift, shift_ps]
  · rfl

/-- the invariant up to a ghost offset per shard -/
def Safe (A : Nat) (P : Params) (q : QS) (log : List Tm) : Prop := ∃ off, InvA A P (shift off q) log
theorem Inv.safe {P q log} (I : Inv P q log) : Safe 0 P q log := by
  refine ⟨fun _ => 0, ?_⟩
  have : shift (fun _ => 0) q = q := by
    have e : shK 0 = id := rfl
    simp [shift, shS, e]
  rw [this]; exact I.toA
theorem safe_file {P q log nf e q'} (hP : P.ok) (I : Safe A P q log) (h : qtFile P q nf e = some q') :
    nf ∉ log ∧ Safe A P q' (log ++ [nf]) := by
  obtain ⟨off, I⟩ := I
  have := file_soundA (nf := nf) (e := e) hP I (by rw [shift_file, h]; rfl)
  exact ⟨this.1, off, this.2⟩
theorem safe_end {P q log its q'} (hP : P.ok) (I : Safe A P q log) (h : qtEnd P q its = some q') : Safe A P q' log := by
  obtain ⟨off, I⟩ := I
  exact ⟨off, (end_soundA (its := its) hP I (by rw [shift_end, h]; rfl)).1⟩
theorem safe_complete {P q log nf h} (I : Safe A P q log) (hz : nf ≠ z) (hn : nf ∉ log)
    (h0 : A ≤ h) (h1 : h % P.g = 0) (h2 : h < q.t) (h3 : q.t ≤ h + P.G) : ∃ e q', e.h = h ∧ qtFile P q nf e = some q' := by
  obtain ⟨off, I⟩ := I
  obtain ⟨e, q', a, b⟩ := file_completeA I hz hn h0 h1 h2 h3
  rw [shift_file] at b
  obtain ⟨q1, c, _⟩ := Option.map_eq_some_iff.1 b
  exact ⟨e, q1, a, c⟩

/-- open one node or leaf -/
def openChild (dig : Dig) (c : Nat) (j : Fin 8) : Tm → Tm
  | H (.qp _ _) (H _ (c0 ∥ c1 ∥ c2) ∥ H _ (c3 ∥ c4 ∥ c5) ∥ H _ (c6 ∥ c7 ∥ _)) => [c0, c1, c2, c3, c4, c5, c6, c7].getD j z
  | H .qleaf (k1 ∥ k2 ∥ k3) => leafOf (sub dig c j ([k1, k2, k3].filter (· ≠ z)))
  | _ => Zr
theorem open_canon {dig c L r} (j) (h : Canon dig c L r) (hz : z ∉ L) : Canon dig (c+1) (sub dig c j L) (openChild dig c j r) := by
  rcases h.cases' with ⟨g, rfl⟩ | ⟨_, cs, rfl, hc⟩
  · have e : [L.getD 0 z, L.getD 1 z, L.getD 2 z].filter (· ≠ z) = L := by
      rcases short g with e | ⟨q1, e⟩ | ⟨q1, q2, e⟩ | ⟨q1, q2, q3, e⟩ <;> subst e <;> simp at hz ⊢ <;> grind
    show Canon dig (c+1) _ (leafOf (sub dig c j ([L.getD 0 z, L.getD 1 z, L.getD 2 z].filter (· ≠ z))))
    rw [e]; exact .leaf _ _ (Nat.le_trans (List.length_filter_le _ _) g)
  · have : openChild dig c j (node c cs) = cs j := by
      rcases fin8 j with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;> rfl
    rw [this]; exact hc j

/-- atBase = true: the pointer at the start of the window; false: at the current F.
    keep = true: old anchors name the opened root (no anchor gap); false: snapshots dropped. -/
def child (atBase keep : Bool) (P : Params) (x : Sh) (j : Fin 8) : Sh :=
  { root := openChild P.dig P.c j x.root,
    kept := if keep then x.kept.map fun k => ⟨openChild P.dig P.c j x.root, 0, k.b⟩ else [],
    win := (if atBase then x.win else x.win.drop (x.F - x.base)).filter fun k => P.dig k.1 P.c = j }
def raise (atBase keep : Bool) (P : Params) (q : QS) : QS :=
  ⟨q.t, fun s => match s.getLast? with
    | some j => child atBase keep P (q.sh s.dropLast) j
    | none => { kept := (q.sh s).kept.map fun k => ⟨Zr, 0, k.b⟩ }⟩
def Params.up (P : Params) : Params := { P with c := P.c + 1 }
theorem shard_up (P nf) : shard (Params.up P) nf = shard P nf ++ [P.dig nf P.c] := by
  simp [shard, Params.up, List.range_succ]
theorem slog_up (P s j log) : slog (Params.up P) (s ++ [j]) log = sub P.dig P.c j (slog P s log) := by
  simp only [slog, sub, List.filter_filter, shard_up]
  congr 1; funext k; simp [Bool.and_comm]

theorem raise_safe {P q log} (keep) (I : Safe A P q log) :
    Safe (if keep then A else q.t) P.up (raise false keep P q) log := by
  obtain ⟨off, I⟩ := I
  refine ⟨fun s => match s.getLast? with
    | some j => (sub P.dig P.c j ((slog P s.dropLast log).take ((shift off q).sh s.dropLast).F)).length
    | none => 0, ⟨I.1.1, fun s h h0 h1 h2 h3 => ?_⟩, fun s => ?_⟩
  · cases keep
    · exact absurd h2 (Nat.not_lt.2 h0)
    · rcases List.eq_nil_or_concat s with rfl | ⟨s, j, rfl⟩
      · obtain ⟨k, a, b⟩ := I.1.2 [] h h0 h1 h2 h3
        obtain ⟨k', a', rfl⟩ := List.mem_map.1 a
        exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem a'), b⟩
      · obtain ⟨k, a, b⟩ := I.1.2 s h h0 h1 h2 h3
        obtain ⟨k', a', rfl⟩ := List.mem_map.1 a
        simp only [shift, raise, shS, List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, child, ite_true]
        exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem a'), b⟩
  · rcases List.eq_nil_or_concat s with rfl | ⟨s, j, rfl⟩
    · have : slog P.up [] log = [] := by simp [slog, shard_up]
      rw [this]
      refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, .leaf _ _ (by simp), fun k hk => ?_⟩
      obtain ⟨k1, a, rfl⟩ := List.mem_map.1 hk
      obtain ⟨k2, _, rfl⟩ := List.mem_map.1 a
      exact ⟨Nat.le_refl _, .leaf _ _ (by simp), fun _ => Nat.le_refl _⟩
    · have S := I.2 s
      rw [List.concat_eq_append, slog_up]
      have hz : z ∉ (slog P s log).take ((shift off q).sh s).F := fun m => I.1.1 (List.mem_filter.1 (List.mem_of_mem_take m)).1
      have cn := open_canon j S.root hz
      have w : ((q.sh s).win.drop ((q.sh s).F - (q.sh s).base)).map (·.1) = (slog P s log).drop ((shift off q).sh s).F := by
        have a : (q.sh s).win.map (·.1) = _ := S.win
        have b := S.bF
        rw [List.map_drop, a, List.drop_drop]; congr 1
        simp only [shift, shS] at b ⊢; omega
      simp only [List.getLast?_concat, List.dropLast_concat, raise, shift] at *
      generalize (shS (off s) (q.sh s)).F = F at *
      generalize slog P s log = L at *
      have sp : sub P.dig P.c j L = sub P.dig P.c j (L.take F) ++ sub P.dig P.c j (L.drop F) := by
        unfold sub; rw [← List.filter_append, List.take_append_drop]
      rw [sp]
      have cn' : Canon P.up.dig P.up.c ((sub P.dig P.c j (L.take F) ++ sub P.dig P.c j (L.drop F)).take
          (0 + (sub P.dig P.c j (L.take F)).length)) (openChild P.dig P.c j (q.sh s).root) := by
        rw [Nat.zero_add, List.take_left]; exact cn
      refine ⟨?_, Nat.le_refl _, by simp [shS, child], cn', fun k hk => ?_⟩
      · simp only [shS, child, Nat.zero_add, List.drop_left, ← w, sub, List.filter_map]; rfl
      · obtain ⟨k1, a, rfl⟩ := List.mem_map.1 hk
        cases keep
        · simp [child] at a
        · obtain ⟨k2, _, rfl⟩ := List.mem_map.1 a
          exact ⟨by simp [shK], cn', fun _ => Nat.le_refl _⟩

/-- runs with any number of raises; A is the least anchor: the height of the last raise if snapshots are dropped, else 0 -/
inductive RReach (keep : Bool) (P0 : Params) : Nat → Params → QS → List Tm → Prop
  | init : RReach keep P0 0 P0 QS.init []
  | file {A P q log nf e q'} : RReach keep P0 A P q log → qtFile P q nf e = some q' → RReach keep P0 A P q' (log ++ [nf])
  | fin {A P q log its q'} : RReach keep P0 A P q log → qtEnd P q its = some q' → RReach keep P0 A P q' log
  | raise {A P q log} : RReach keep P0 A P q log → RReach keep P0 (if keep then A else q.t) P.up (raise false keep P q) log
theorem raise_no_double {keep P0 P q log} (hP : P0.ok) (h : RReach keep P0 A P q log) :
    log.Nodup ∧ P.ok ∧ (keep = true → A = 0) ∧ Safe A P q log := by
  induction h with
  | init => exact ⟨.nil, hP, fun _ => rfl, (Inv_init _).safe⟩
  | file _ hf ih =>
    obtain ⟨a, b, k, c⟩ := ih
    have := safe_file b c hf
    exact ⟨List.nodup_append.2 ⟨a, by simp, fun x hx y hy => by simp at hy; subst hy; exact fun e => this.1 (e ▸ hx)⟩, b, k, this.2⟩
  | fin _ he ih => obtain ⟨a, b, k, c⟩ := ih; exact ⟨a, b, k, safe_end b c he⟩
  | raise _ ih => obtain ⟨a, b, k, c⟩ := ih; exact ⟨a, b, fun e => by simp [e, k e], raise_safe keep c⟩
/-- after any raises, an unfiled nonzero value has evidence under every anchor in the window that is not below A -/
theorem raise_complete {keep P0 P q log nf h} (hP : P0.ok) (r : RReach keep P0 A P q log) (hz : nf ≠ z) (hn : nf ∉ log)
    (h0 : A ≤ h) (h1 : h % P.g = 0) (h2 : h < q.t) (h3 : q.t ≤ h + P.G) : ∃ e q', e.h = h ∧ qtFile P q nf e = some q' :=
  safe_complete (raise_no_double hP r).2.2.2 hz hn h0 h1 h2 h3
theorem RReach.run {keep P0 P} : ∀ {ops q log q'}, RReach keep P0 A P q log → qtRun P q ops = some q' →
    RReach keep P0 A P q' (log ++ filedBy ops)
  | [], _, _, _, r, h => by cases h; simpa [filedBy] using r
  | .file _ _ :: l, _, _, _, r, h => by
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
    simpa [filedBy] using RReach.run (ops := l) (r.file a) b
  | .fin _ :: l, _, _, _, r, h => by
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
    exact RReach.run (ops := l) (r.fin a) b

/-- if the key at the pointer is already under the root, no item is ever valid for that shard -/
theorem stall {P q it L k t w} (hP : P.ok) (hn : 0 < P.big ∧ 0 < P.small) (cn : Canon P.dig P.c L (q.sh it.s).root) (hz : z ∉ L)
    (hw : (q.sh it.s).win.drop ((q.sh it.s).F - (q.sh it.s).base) = (k, t) :: w) (hk : k ∈ L) : qtItem P q it = none := by
  simp only [qtItem]
  split
  case isFalse => rfl
  rename_i g
  obtain ⟨g1, -, -, -, g6, g7⟩ := g
  have e := kdc_inj (g6 hP.2.2.2.2.1)
  obtain ⟨n, en⟩ : ∃ n, it.n = n + 1 := ⟨it.n - 1, by omega⟩
  rw [hw, en] at e
  rw [e, hP.2.2.2.1] at g7
  cases hws : it.ws with
  | nil => simp [hws, uRun] at g7
  | cons w1 ws =>
    simp only [hws, List.take_succ_cons, List.map_cons, uRun] at g7
    obtain ⟨r, u, _⟩ := Option.bind_eq_some_iff.1 g7
    exact absurd hk (uStep_sound cn hz u).1

namespace PrunedSetExamples
def atUp (atBase keep : Bool) : Option QS := (qtRun P0 QS.init (pre ++ [skip])).map (raise atBase keep P0)   -- t = 4, window still holds L4
def R2 := build dg 2 2 L4
def frFile (k : Tm) (h : Nat) : Op := .file k ⟨h, R2, .raw (mk 2 2 L4 k)⟩
def after (atBase keep : Bool) (ops : List Op) : Bool := ((atUp atBase keep).bind (qtRun P0.up · ops)).isSome
theorem raise_sane : after false false [skip, frFile k5 4, fz k6 4] = true ∧ after false false [skip, frFile k1 4] = false ∧
    after false false [skip, fz k7 4] = false ∧ after false false [frFile k5 2] = false ∧ after false true [frFile k5 2] = true := by
  decide +kernel
/-- with atBase: shard [0,1] has root R(L4), pointer 0 and k1 first in the window, so `stall` applies -/
theorem base_pointer_stall : (atUp true false).any (fun q => let x := q.sh [0, 1]
    decide (x.root = R2 ∧ (x.win.drop (x.F - x.base)).head? = some (k1, 1)) && fits dg 2 2 L4) = true := by decide +kernel
/-- old snapshots kept unopened (root Z of anchor 0) with the window cut at F: a double filing -/
theorem neg_stale_snapshot : ((atUp false false).bind fun q =>
    qtRun P0.up (q.set [0, 1] { q.sh [0, 1] with kept := [⟨Zr, 0, 0⟩] }) [fz k1 0]).isSome = true := by decide +kernel
/-- The hypotheses of raise_complete hold at the default parameters with snapshots dropped: one value is filed, the shards split at
    height 8, and at height 19 the anchors 8 and 16 lie in the window. The anchor 0 lies in it too, below A, and is refused. -/
theorem raise_play : ∃ q, RReach false { dig := dg } 8 (Params.up { dig := dg }) q [k1] ∧ q.t = 19 ∧
    ∀ e, e.h = 0 → qtFile (Params.up { dig := dg }) q k2 e = none := by
  have : ((qtRun { dig := dg } QS.init (skip :: fz k1 :: List.replicate 7 skip)).any fun q => q.t == 8 &&
      (qtRun (Params.up { dig := dg }) (raise false false { dig := dg } q) (List.replicate 11 skip)).any fun q' => q'.t == 19 &&
        (q'.sh (shard (Params.up { dig := dg }) k2)).kept.all (·.b != 0)) = true := by decide +kernel
  obtain ⟨q, a, b⟩ := (Option.any_eq_true _ _).1 this
  simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨q', c, d⟩ := (Option.any_eq_true _ _).1 b.2
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at d
  have r := ((RReach.init (keep := false)).run a).raise.run c
  rw [b.1] at r
  refine ⟨q', r, d.1, fun e h => if_neg fun g => ?_⟩
  obtain ⟨k, m, -, u, -⟩ := of_decide_eq_true g.2.2.1
  exact d.2 k m (u.trans h)
end PrunedSetExamples
end ShieldedLedgerModel
