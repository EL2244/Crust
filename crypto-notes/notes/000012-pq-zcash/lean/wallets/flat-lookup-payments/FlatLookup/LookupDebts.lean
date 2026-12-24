import LookupModel.IdealLookup
/-! MODEL and proof: FL's session over the lookup box, as steps in ANY order: names, words (Wd, files, send), Gets, cuts. Unmet jobs are debts. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LookupSessions
open List LightReaderBox.Sys
def inT (T : Tab) (h : Nat) : Bool := T.1 ≤ h && h < T.2
/-- a need released: header, heights, part (entries and marks by any rule; none: mints) -/
abbrev Rl (R : Type) := Nat × Tab × (Option (R × Nat) → Bool)
def Rl.at (y : Rl R) (i : Nat) (z : Option (R × Nat)) : Bool := inT y.2.1 i && y.2.2 z
/-- each item names the height of the header under which it was learnt. none: heights with no hit on a note; floor: below it facts stand for rows -/
structure Fs (I R V : Type) where
  read : List (Rl R) := []
  met : List (Job I R V) := []
  debts : List (Nat × Nat × (Nat ⊕ V)) := []
  none : List (Nat × Tab × I) := []
  floor : List (Nat × Nat) := []
/-- under headers up to t, heights bd .. b - 1 lie below a floor or have all their needs released -/
def Fs.Covers (w : Fs I R V) (t bd b : Nat) : Prop := ∀ i, bd ≤ i → i < b → (∃ f ∈ w.floor, f.1 ≤ t ∧ i < f.2) ∨ ∀ z, ∃ y ∈ w.read, y.1 ≤ t ∧ y.at i z = true
namespace Sy
variable {I R K V N : Type} [DecidableEq I] [DecidableEq V] [DecidableEq N] (Y : Sy I R K V N) (s : Srv I R V N) (w : Fs I R V)
def asks (n : Nat) (l : List (Tab × List (Need V N))) : Option (List (Tab × Need V N × List Pl)) := (l.mapM (Y.ask s n)).map flatten
/-- Pages are asked, turn k on, until none is pending; ws are the hits. -/
inductive Finds (tabs : List Tab) : Nat → List (Tab × N × Nat) → List (Nat × (Nat ⊕ V)) → Prop
  | done {k} : Finds tabs k [] []
  | step {k pend rs ws} : pend ≠ [] → Y.asks s k (tabs.map fun T => (T, (pend.filter (·.1 == T)).map (.inl ·.2))) = some rs →
      Finds tabs (k + 1) (rs.filterMap Y.more) ws → Finds tabs k pend (rs.flatMap Y.wants ++ ws)
def release (u : Job.Unit N) (lo : Nat) (pt : Option (R × Nat) → Bool) (ws : List (Nat × (Nat ⊕ V))) (l : List I) : Fs I R V :=
  { w with read := (u.h, (lo, u.b), pt) :: w.read, met := w.met ++ l.map .ext, debts := w.debts ++ (ws.filter (!Y.off 12 && !u.ra ·.1)).map (u.h, ·) }
/-- filter and N for part pt of heights lo .. u.b - 1: when N has ended the need is released and its hits are debts; else it stays owed -/
def StepN (u : Job.Unit N) (lo : Nat) (pt : Option (R × Nat) → Bool) (w' : Fs I R V) : Prop :=
  ∃ ws l, Y.Finds s u.tabs 0 (u.tabs.flatMap fun T => (u.names T).map (T, ·, 0)) ws ∧ s.ext = some l ∧ w' = Y.release w u lo pt ws l
/-- Finds and StepN as programs for the examples, cut off after n turns -/
def find (tabs : List Tab) : Nat → Nat → List (Tab × N × Nat) → Option (List (Nat × (Nat ⊕ V)))
  | 0, _, _ => none
  | n + 1, k, pend => if pend.isEmpty then some [] else (Y.asks s k (tabs.map fun T => (T, (pend.filter (·.1 == T)).map (.inl ·.2)))).bind fun rs =>
      (find tabs n (k + 1) (rs.filterMap Y.more)).map (rs.flatMap Y.wants ++ ·)
def stepN (n : Nat) (u : Job.Unit N) (lo : Nat) (pt : Option (R × Nat) → Bool) : Option (Fs I R V) := do
  let ws ← (Y.find s u.tabs n 0 (u.tabs.flatMap fun T => (u.names T).map (T, ·, 0))).or (if Y.off 8 then some [] else none)
  pure (Y.release w u lo pt ws (← s.ext))
/-- Wd (or F) at the notes xs; a table comes with its parts by epoch, and the word of each is asked -/
def stepW (h : Nat) (tp : List (Tab × List Tab)) (xs : List I) : Option (Fs I R V) := (Y.asks s 0 (tp.map fun T => (T.1, T.2.flatMap (Y.words xs)))).map fun rs =>
  { w with debts := w.debts ++ (rs.flatMap Y.wants).map (h, ·)
           none := w.none ++ tp.flatMap fun T => T.2.flatMap fun U => (xs.filter fun x => Y.off 11 || rs.all fun y => y.1 = T.1 ∧ y.2.1 = .inr (Y.wd x U.1) → y.2.2 = []).map (h, U, ·) }
def stepG (js : List (Nat × (Nat ⊕ V))) : Fs I R V := { w with met := w.met ++ js.filterMap fun j => ((s.get 0 j).filter (Y.fits · j.2)).map (.row j.1 · j.2) }
/-- met by place, by a row below the debt's header -/
def paid (d : Nat × Nat × (Nat ⊕ V)) : Bool := Y.has d.1 (fun _ => false) w.met d.2
def cutF (h : Nat) : Fs I R V := ⟨w.read.filter (Y.off 15 || ·.1 ≤ h), w.met.filter (Y.off 10 || Y.jh · < h), w.debts.filter (Y.off 17 || ·.1 ≤ h), w.none.filter (Y.off 16 || ·.1 ≤ h),
  w.floor.filter (Y.off 14 || ·.1 ≤ h)⟩
/-- rows, pairs and hits met below m go; their facts stay -/
def gcF (t m : Nat) : Fs I R V := { w with
  met := (Y.close w.met m).map .ext ++ w.met.filter (m ≤ Y.jh ·), read := w.read.map fun y => (y.1, (max m y.2.1.1, y.2.1.2), y.2.2), floor := (t, m) :: w.floor }
/-- Send's test on an input: each height from its birth to b was asked with no hit -/
def clean (b : Nat) (x : I) : Bool := (range b).all fun h => h ≤ Y.t x || w.none.any (fun y => y.2.2 == x && inT y.2.1 h) || Y.off 13 && w.read.any (inT ·.2.1 h)
variable (bs : List R) (ex : List I)
/-- of the valid chain: a row that files a word of x (of a height below n) spends x, and the word is that of its epoch -/
def Words (n : Nat) (x : I) : Prop := ∀ c ∈ bs, ∀ f < n, (Y.filed c).contains (Y.wd x f) = true → Y.Hit bs x c ∧ Y.wd x (Y.ht c) = Y.wd x f
def Parts (h : Nat) (tp : List (Tab × List Tab)) : Prop := ∀ T ∈ tp, T.1.2 ≤ h ∧ ∀ U ∈ T.2, ∀ i, inT U i = true → inT T.1 i = true ∧ i / Y.E = U.1 / Y.E
/-- F_LK serves tables below header u.h that cover lo .. u.b - 1; rows skipped by rank lie outside; every admitted name of the part is asked and passes; mints come by their rule -/
structure Reads (s : Srv I R V N) (u : Job.Unit N) (lo : Nat) (pt : Option (R × Nat) → Bool) : Prop where
  box : Y.Exact bs ex s
  le : ∀ T ∈ u.tabs, T.2 ≤ u.h
  all : ∀ i, inT (lo, u.b) i = true → ∃ T ∈ u.tabs, inT T i = true
  low : ∀ i, u.ra i = true → ∀ c, bs[i]? = some c → inT (lo, u.b) (Y.ht c) = false
  names : ∀ T ∈ u.tabs, ∀ c ∈ bs, inT T (Y.ht c) = true → ∀ r, Y.Rel c r → pt (some (c, r)) = true → ∃ nm ∈ u.names T, Y.name c r nm = true ∧ Y.pass T nm (Y.tag T c r) = true
  ext : pt none = true → ∀ l, s.ext = some l → ∀ x ∈ ex, inT (lo, u.b) (Y.t x) = true → x ∈ l
/-- All that the cache may hold, against the final chain; headers are true below tr. less: items merged, narrowed or forgotten, paid debts dropped; heal: a Restore after lies;
    gc: below m no need is owed and no debt on an entry or mark is open. -/
inductive Kept : Prop → Nat → Fs I R V → Prop
  | nil : ∀ {B tr}, Kept B tr {}
  | heal : ∀ {B B' tr w}, Kept B' tr w → Kept B tr { met := w.met }
  | names : ∀ {B : Prop} {tr w w' s u lo pt}, Kept B tr w → Y.Paths bs ex s tr → (B → u.h ≤ tr → Y.Reads bs ex s u lo pt) → Y.StepN s w u lo pt w' → Kept B tr w'
  | words : ∀ {B : Prop} {tr w w' s h tabs xs}, Kept B tr w → (B → h ≤ tr → Y.Exact bs ex s ∧ Y.Parts h tabs) → Y.stepW s w h tabs xs = some w' → Kept B tr w'
  | gets : ∀ {B tr w s js}, Kept B tr w → Y.Paths bs ex s tr → Kept B tr (Y.stepG s w js)
  | cut : ∀ {B tr w h tr'}, Kept B tr w → h ≤ tr ∨ tr' ≤ tr → Kept B tr' (Y.cutF w h)
  | less : ∀ {B tr w r d n}, Kept B tr w → (∀ y ∈ r, ∀ i c, y.at i c = true → ∃ z ∈ w.read, z.1 ≤ y.1 ∧ z.at i c = true) → d ⊆ w.debts →
      (∀ y ∈ w.debts, y ∈ d ∨ Y.paid w y = true ∨ y.2.2.isRight = true) → (∀ y ∈ n, ∀ i, inT y.2.1 i = true → ∃ z ∈ w.none, z.1 ≤ y.1 ∧ z.2.2 = y.2.2 ∧ inT z.2.1 i = true) →
      Kept B tr ⟨r, w.met, d, n, w.floor⟩
  | gc : ∀ {B : Prop} {tr w t m bd}, Kept B tr w → m ≤ t → w.Covers t bd m → (B → t ≤ tr → Y.Born bs ex bd ∧
      ∀ d ∈ w.debts, d.2.2.isLeft = true → ∀ c, bs[d.2.1]? = some c → m ≤ Y.ht c) → Kept B tr (Y.gcF w t m)
def True' : Job I R V → Prop | .row i b u => bs[i]? = some b ∧ Y.fits b u = true | .ext x => Y.All bs ex x
def Got (w : Fs I R V) (t h : Nat) : Option (R × Nat) → Prop
  | none => ∀ x ∈ ex, Y.t x = h → .ext x ∈ w.met
  | some (b, r) => b ∈ bs → Y.ht b = h → Y.Rel b r → ∃ i, .row i b (.inl r) ∈ w.met ∨ bs[i]? = some b ∧ ∃ u ≤ t, (u, i, .inl r) ∈ w.debts
/-- rows of needs released are met or debts; debts name true rows; 'no hit' is true -/
structure Owed (tr : Nat) (w : Fs I R V) : Prop where
  read : ∀ y ∈ w.read, y.1 ≤ tr → ∀ h z, y.at h z = true → h < y.1 ∧ Y.Got bs ex w y.1 h z
  debt : ∀ d ∈ w.debts, d.1 ≤ tr → ∃ c, bs[d.2.1]? = some c ∧ Y.ht c < d.1 ∧ Y.fits c d.2.2 = true
  none : ∀ y ∈ w.none, y.1 ≤ tr → ∀ c, Y.Hit bs y.2.2 c → inT y.2.1 (Y.ht c) = false
variable {Y s w bs ex} {tr n b : Nat} {tabs : List Tab} {xs : List I} {x : I} {pend : List (Tab × N × Nat)} (L : Y.Law)
theorem inT_iff {T h} : inT T h = true ↔ T.1 ≤ h ∧ h < T.2 := by simp [inT]
theorem Got.mono {w' t t' h z} (g : Y.Got bs ex w t h z) (m : ∀ j ∈ w.met, Y.jh j = h → j ∈ w'.met)
    (d : ∀ u i r c, u ≤ t → bs[i]? = some c → (u, i, .inl r) ∈ w.debts → .row i c (.inl r) ∈ w'.met ∨ u ≤ t' ∧ (u, i, .inl r) ∈ w'.debts) : Y.Got bs ex w' t' h z := by
  obtain _ | ⟨c, r⟩ := z
  · exact fun x a e => m _ (g x a e) e
  · exact fun a e k => (g a e k).imp fun i => (·.elim (.inl <| m _ · e) fun ⟨p, u, l, q⟩ => (d u i r c l p q).imp_right (⟨p, u, ·⟩))
theorem Finds.of {k ws} (e : Y.find s tabs n k pend = some ws) : Y.Finds s tabs k pend ws := by
  induction n generalizing k pend ws with
  | zero => cases e
  | succ n ih =>
    unfold find at e; split at e
    · next z => cases e; cases List.isEmpty_iff.1 z; exact .done
    next z =>
    obtain ⟨rs, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ws', e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    exact .step (mt List.isEmpty_iff.2 z) e1 (ih e3)
theorem StepN.of (on : Y.off 8 = false) {u lo pt w'} (e : Y.stepN s w n u lo pt = some w') : Y.StepN s w u lo pt w' := by
  simp only [stepN, on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bool.false_eq_true, ite_false, Option.or_none] at e
  obtain ⟨ws, f, l, el, rfl⟩ := e
  exact ⟨ws, l, .of f, el, rfl⟩
/-- Pins the adversary of Kept: under false headers any server's name step is kept, and without the tie (B false) so is any that serves true paths. -/
theorem Kept.any {B : Prop} {w' u lo pt} (k : Y.Kept bs ex B tr w) (z : tr = 0 ∧ 0 < u.h ∨ ¬ B ∧ Y.Paths bs ex s tr) (e : Y.StepN s w u lo pt w') : Y.Kept bs ex B tr w' :=
  z.elim (fun z => k.names (z.1 ▸ ⟨nofun, nofun⟩) (fun _ l => by omega) e) fun z => k.names z.2 (fun b => (z.1 b).elim) e
/-- After a lookup that lied, the rows that were read may be kept into a Restore under a true one. -/
theorem Kept.healed (k : Y.Kept bs ex False tr w) : Y.Kept bs ex True tr { met := w.met } := k.heal
include L
theorem asks_spec (E : Y.Exact bs ex s) {l} : (∀ rs, Y.asks s n l = some rs → ∀ y, y ∈ rs ↔ ∃ r ∈ l, ∃ q ∈ r.2, y = (r.1, q, Y.cont bs r.1 q)) ∧
    (Live bs s → (Y.asks s n l).isSome = true) := by
  refine ⟨fun _ e0 y => ?_, fun v => Option.isSome_map.trans (mapM_all.2 fun r _ => Option.isSome_map.trans
    (again_some (v.1 _ _ _) (fun _ e => Nat.lt_of_lt_of_le (E.over _ _ _ _ e) countP_le_length) L.pos.2 (Nat.le_add_right ..)))⟩
  obtain ⟨rs, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  have ak {r c} (u : Y.ask s n r = some c) : c = r.2.map fun q => (r.1, q, Y.cont bs r.1 q) := by
    obtain ⟨f, u1, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨t, u2⟩ := again_out u1
    exact map_congr_left fun q m => by rw [E.out _ _ _ _ _ u2 q m]
  simp only [mem_flatten, (mapM_mem e).2]
  refine ⟨fun ⟨c, ⟨r, m, u⟩, v⟩ => ?_, fun ⟨r, m, q, v, w⟩ => ?_⟩
  · obtain ⟨q, v1, rfl⟩ := mem_map.1 (ak u ▸ v); exact ⟨r, m, q, v1, rfl⟩
  · obtain ⟨c, k⟩ := Option.isSome_iff_exists.1 (mapM_all.1 (Option.isSome_of_eq_some e) r m)
    exact ⟨c, ⟨r, m, k⟩, ak k ▸ mem_map.2 ⟨q, v, w.symm⟩⟩
theorem wants_true (E : Y.Exact bs ex s) {h l rs} (p : ∀ r ∈ l, r.1.2 ≤ h) (e : Y.asks s n l = some rs) :
    ∀ j ∈ rs.flatMap Y.wants, ∃ c, bs[j.1]? = some c ∧ Y.ht c < h ∧ Y.fits c j.2 = true := fun j m => by
  obtain ⟨_, d, m1⟩ := mem_flatMap.1 m
  obtain ⟨r, d1, q, _, rfl⟩ := ((asks_spec L E).1 _ e _).1 d
  obtain ⟨c, u, f, _⟩ := wants_row m1
  exact ⟨c, (mem_rowsT.1 u).1, Nat.lt_of_lt_of_le (mem_rowsT.1 u).2.2 (p r d1), f⟩
theorem find_spec (E : Y.Exact bs ex s) {h i ws} (e : Y.Finds s tabs i pend ws) (p : ∀ T ∈ tabs, T.2 ≤ h) :
    (∀ j ∈ ws, ∃ c, bs[j.1]? = some c ∧ Y.ht c < h ∧ Y.fits c j.2 = true) ∧
    ∀ T ∈ tabs, ∀ nm k, (T, nm, k) ∈ pend → ∀ j p, Y.pg * k ≤ j → (Y.plc bs T nm)[j]? = some p → Y.pass T nm p.2.2 = true → (p.1, .inl p.2.1) ∈ ws := by
  induction e with
  | done => exact ⟨nofun, nofun⟩
  | step _ e1 _ ih =>
    refine ⟨forall_mem_append.2 ⟨wants_true L E (forall_mem_map.2 p) e1, ih.1⟩, fun T mT nm k u j q v ej ps => mem_append.2 ?_⟩
    have nd := ((asks_spec L E).1 _ e1 _).2 ⟨_, mem_map_of_mem mT, .inl (nm, k), mem_map.2 ⟨_, mem_filter.2 ⟨u, beq_self_eq_true _⟩, rfl⟩, rfl⟩
    have lt := (List.getElem?_eq_some_iff.1 ej).1
    refine (Nat.lt_or_ge j (Y.pg * k + Y.pg)).imp (fun g => mem_flatMap.2 ⟨_, nd, mem_map_of_mem (mem_filter.2 ⟨mem_of_getElem? (i := j - Y.pg * k) ?_, ps⟩)⟩)
      fun (g : Y.pg * k + Y.pg ≤ j) => ih.2 T mT nm (k + 1) (mem_filterMap.2 ⟨_, nd, (more_some L).2 ⟨_, rfl, by simp only [cont, length_take, length_drop]; omega, rfl⟩⟩) j q g ej ps
    simp only [cont, getElem?_take, getElem?_drop]
    rw [ite_eq_left (by omega), show Y.pg * k + (j - Y.pg * k) = j by omega, ej]
theorem find_ends (E : Y.Exact bs ex s) (v : Live bs s) {k} (P : ∀ y ∈ pend, y.2.2 ≤ (Y.plc bs y.1 y.2.1).length ∧ (Y.plc bs y.1 y.2.1).length < y.2.2 + n) :
    (Y.find s tabs (n + 1) k pend).isSome = true := by
  induction n generalizing k pend with
  | zero => rw [show pend = [] from eq_nil_iff_forall_not_mem.2 fun y m => by have := P y m; omega]; rfl
  | succ n ih =>
    unfold find; split; rfl
    obtain ⟨rs, e⟩ := Option.isSome_iff_exists.1 ((asks_spec (n := k) (l := tabs.map fun T => (T, (pend.filter (·.1 == T)).map (.inl ·.2))) L E).2 v)
    rw [e, Option.bind_some, Option.isSome_map]
    refine ih fun y m => ?_
    obtain ⟨_, d, u⟩ := mem_filterMap.1 m
    obtain ⟨_, d1, _, d2, rfl⟩ := ((asks_spec L E).1 _ e _).1 d
    obtain ⟨T, _, rfl⟩ := mem_map.1 d1
    obtain ⟨z, d3, rfl⟩ := mem_map.1 d2
    obtain ⟨_, ⟨⟩, u1, rfl⟩ := (more_some L).1 u
    obtain ⟨u2, u3⟩ := mem_filter.1 d3
    cases beq_iff_eq.1 u3
    simp only [cont, length_take, length_drop] at u1
    have := Nat.le_mul_of_pos_left z.2.2 L.pos.1; have := L.pos.1; have := P _ u2
    dsimp only at *; omega
theorem paid_iff {d} : Y.paid w d = true ↔ ∃ c, .row d.2.1 c d.2.2 ∈ w.met ∧ Y.ht c < d.1 := by
  simp only [paid, has, Bool.false_or, any_eq_true]
  refine ⟨fun ⟨j, p, t⟩ => ?_, fun ⟨c, p, t⟩ => ⟨_, p, by simp [t]⟩⟩
  obtain ⟨i, c, u⟩ | _ := j; rotate_left; cases t
  simp only [L.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at t
  obtain ⟨⟨t, rfl⟩, rfl⟩ := t; exact ⟨c, p, t⟩
theorem close_all {met} (s : ∀ j ∈ met, Y.jh j < tr → Y.True' bs ex j) (h : x ∈ Y.close met n) (l : Y.t x < tr) : Y.All bs ex x := by
  induction n using Nat.strongRecOn generalizing x with | _ n ih =>
  obtain ⟨j, a, m, c⟩ := mem_close.1 h
  have e := gives_t L c
  have k {u} (p : u ∈ Y.close met (Y.jh j)) := And.intro (ih _ m p (Nat.lt_trans (close_lt L p) (e ▸ l))) (close_lt L p)
  have t := s j a (e ▸ l)
  obtain ⟨i, b, r | v⟩ | y := j
  · exact (mem_ent.1 c).elim (.seed (mem_of_getElem? t.1)) fun ⟨_, e⟩ => let ⟨_, p, _, w, z⟩ := mem_tried.1 e; .next (k p).1 trivial ⟨mem_of_getElem? t.1, (k p).2, w⟩ z
  · obtain ⟨u, p, _, w, z | ⟨_, e⟩⟩ := mem_wrd.1 c
    · exact .next (k p).1 trivial ⟨mem_of_getElem? t.1, (k p).2, w⟩ z
    · exact let ⟨_, p, _, w, z⟩ := mem_tried.1 e; .next (k p).1 trivial ⟨mem_of_getElem? t.1, (k p).2, w⟩ z
  · cases mem_singleton.1 c; exact t
/-- A LYING BOX: rows met under true headers are the chain's, facts kept are in the closure -/
theorem Kept.sound {B} (h : Y.Kept bs ex B tr w) : ∀ j ∈ w.met, Y.jh j < tr → Y.True' bs ex j := by
  induction h with
  | nil => nofun
  | heal _ ih | less _ _ _ _ _ ih => exact ih
  | names _ p _ e ih =>
    obtain ⟨_, l, _, e, rfl⟩ := e; exact forall_mem_append.2 ⟨ih, forall_mem_map.2 fun x m u => .ext (p.ext l e x m u)⟩
  | words _ _ e ih => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact ih
  | gets _ p ih =>
    refine forall_mem_append.2 ⟨ih, fun j m l => ?_⟩
    obtain ⟨_, _, e⟩ := mem_filterMap.1 m
    obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact let ⟨e, f⟩ := Option.filter_eq_some_iff.1 e1; ⟨p.get _ _ _ e l, f⟩
  | cut _ l ih => exact fun j m u => by simp only [cutF, L.on, mem_filter, Bool.false_or, decide_eq_true_eq] at m; exact ih j m.1 (by omega)
  | gc _ _ _ _ ih => exact forall_mem_append.2 ⟨forall_mem_map.2 fun _ => close_all L ih, fun j m => ih j (mem_filter.1 m).1⟩
/-- The invariant, after advice from any blocks -/
theorem Kept.owed {B} (h : Y.Kept bs ex B tr w) (bi : B) : Y.Owed bs ex tr w := by
  induction h with
  | nil | heal => exact ⟨nofun, nofun, nofun⟩
  | @names _ tr w _ s u lo pt _ _ k e ih =>
    obtain ⟨ws, l, e, el, rfl⟩ := e
    simp only [release, L.on, Bool.not_false, Bool.true_and]
    refine ⟨forall_mem_cons.2 ⟨fun t h z v0 => ?_, fun y m t h z v => ((ih bi).read y m t h z v).imp_right (·.mono (fun _ m _ => mem_append_left _ m)
      fun _ _ _ _ l _ m => .inr ⟨l, mem_append_left _ m⟩)⟩,
      forall_mem_append.2 ⟨(ih bi).debt, forall_mem_map.2 fun j m t => (find_spec L (k bi t).box e (k bi t).le).1 j (mem_filter.1 m).1⟩, (ih bi).none⟩
    obtain ⟨E, k2, k1, C, k3, k4⟩ := k bi t
    obtain ⟨v, pz⟩ := Bool.and_eq_true_iff.1 v0; clear v0
    obtain ⟨T, mT, v'⟩ := k1 _ v
    obtain ⟨l1, l2⟩ := inT_iff.1 v'
    refine ⟨Nat.lt_of_lt_of_le l2 (k2 T mT), ?_⟩
    obtain _ | ⟨c, r⟩ := z
    · exact fun x m c => mem_append_right _ (mem_map_of_mem (k4 pz l el x m (c ▸ v)))
    rintro m rfl g
    obtain ⟨nm, mn, e1, e2⟩ := k3 T mT c m v' r g pz
    obtain ⟨i, ei⟩ := getElem?_of_mem m
    obtain ⟨j, ej⟩ := getElem?_of_mem (show (i, r, Y.tag T c r) ∈ Y.plc bs T nm from mem_flatMap.2 ⟨(c, i), mem_rowsT.2 ⟨ei, l1, l2⟩, mem_map_of_mem (mem_filter.2 ⟨L.ents _ _ g, e1⟩)⟩)
    refine ⟨i, .inr ⟨ei, _, Nat.le_refl _, mem_append_right _ (mem_map_of_mem (mem_filter.2 ⟨(find_spec L E e k2).2 T mT nm 0
      (mem_flatMap.2 ⟨T, mT, mem_map.2 ⟨nm, mn, rfl⟩⟩) j _ (Nat.zero_le _) ej e2, ?_⟩))⟩⟩
    cases z : u.ra i; rfl
    rw [C i z c ei] at v; cases v
  | @words _ tr w _ s h tabs xs _ k e ih =>
    obtain ⟨rs, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨fun y m t h z v => ((ih bi).read y m t h z v).imp_right (·.mono (fun _ m _ => m) fun _ _ _ _ l _ m => .inr ⟨l, mem_append_left _ m⟩),
      forall_mem_append.2 ⟨(ih bi).debt, forall_mem_map.2 fun j m t => wants_true L (k bi t).1 (forall_mem_map.2 fun T m => ((k bi t).2 T m).1) e1 j m⟩,
      forall_mem_append.2 ⟨(ih bi).none, fun y m t c g => Bool.eq_false_iff.2 fun v => ?_⟩⟩
    obtain ⟨T, mT, m0⟩ := mem_flatMap.1 m
    obtain ⟨U, mU, m1⟩ := mem_flatMap.1 m0
    obtain ⟨x, m2, rfl⟩ := mem_map.1 m1
    obtain ⟨mx, a⟩ := mem_filter.1 m2
    obtain ⟨E, p⟩ := k bi t
    obtain ⟨v', ep⟩ := (p T mT).2 U mU _ v
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 g.2.2
    obtain ⟨i, ei⟩ := getElem?_of_mem g.1
    simp only [L.on, Bool.false_or, all_eq_true, decide_eq_true_eq] at a
    have := a _ (((asks_spec L E).1 _ e1 _).2 ⟨_, mem_map_of_mem mT, _, mem_flatMap.2 ⟨U, mU, mem_map_of_mem (mem_filter.2 ⟨mx, Bool.and_eq_true_iff.2
      ⟨decide_eq_true (by have := g.2.1; have := inT_iff.1 v; dsimp only at *; omega), ep ▸ h1⟩⟩)⟩, rfl⟩) ⟨rfl, rfl⟩
    simp only [cont, Option.toList_eq_nil_iff, Option.map_eq_none_iff, find?_eq_none] at this
    exact this (c, i) (mem_reverse.2 (mem_rowsT.2 ⟨ei, inT_iff.1 v'⟩)) (by rw [wd, ← ep, ← L.files]; exact h2)
  | gets _ _ ih => exact ⟨fun y m t h z v => ((ih bi).read y m t h z v).imp_right (·.mono (fun _ m _ => mem_append_left _ m) fun _ _ _ _ l _ m => .inr ⟨l, m⟩),
      (ih bi).debt, (ih bi).none⟩
  | cut _ l ih =>
    refine ⟨fun y m t i z v => ?_, fun y m t => ?_, fun y m t => ?_⟩ <;> simp only [cutF, L.on, mem_filter, Bool.false_or, decide_eq_true_eq] at m ⊢
    · obtain ⟨a, g⟩ := (ih bi).read y m.1 (by omega) i z v
      exact ⟨a, g.mono (fun _ p q => mem_filter.2 ⟨p, decide_eq_true (by omega)⟩) fun _ _ _ _ l _ p => .inr ⟨l, mem_filter.2 ⟨p, decide_eq_true (by dsimp only; omega)⟩⟩⟩
    · exact (ih bi).debt y m.1 (by omega)
    · exact (ih bi).none y m.1 (by omega)
  | gc _ _ _ _ ih =>
    refine ⟨forall_mem_map.2 fun y m t i z v => ?_, (ih bi).debt, (ih bi).none⟩
    simp only [Rl.at, Bool.and_eq_true, inT_iff] at v
    exact ((ih bi).read y m t i z (Bool.and_eq_true_iff.2 ⟨inT_iff.2 (by omega), v.2⟩)).imp_right (·.mono
      (fun _ a e => mem_append_right _ (mem_filter.2 ⟨a, decide_eq_true (by omega)⟩)) fun _ _ _ _ l _ m => .inr ⟨l, m⟩)
  | less h k1 k2 k3 k4 ih =>
    refine ⟨fun y m t i p v => ?_, fun y m => (ih bi).debt y (k2 m), fun y m t c g => Bool.eq_false_iff.2 fun v => ?_⟩
    · obtain ⟨z, mz, l, v⟩ := k1 y m i p v
      obtain ⟨a, g⟩ := (ih bi).read z mz (by omega) i p v
      refine ⟨by omega, g.mono (fun _ m _ => m) fun u i r c l e v => ?_⟩
      obtain v | v | v := k3 _ v
      · exact .inr ⟨by omega, v⟩
      · obtain ⟨c', v1, v2⟩ := (paid_iff L).1 v
        cases e.symm.trans (h.sound L _ v1 (show Y.ht c' < _ by dsimp only at v2; omega)).1; exact .inl v1
      · cases v
    · obtain ⟨z, mz, l, e, v⟩ := k4 y m _ v
      rw [(ih bi).none z mz (by omega) c (e ▸ g)] at v; cases v
theorem held {B : Prop} {bd t} (h : Y.Kept bs ex B tr w) (bi : B) (l : t ≤ tr) (Fl : ∀ f ∈ w.floor, f.1 ≤ tr → ∀ x, Y.Rc bs ex x → Y.t x < f.2 → .ext x ∈ w.met)
    (Bn : Y.Born bs ex bd) (Z : ∀ x c, Y.lazy x = false → Y.hit x c = false) (v : w.Covers t bd b)
    (f : ∀ d ∈ w.debts, d.1 ≤ t → d.2.2.isLeft = true → Y.paid w d = true ∨ ∀ c, bs[d.2.1]? = some c → b ≤ Y.ht c) (r : Y.Rc bs ex x) (u : Y.t x < b) : x ∈ Y.close w.met b := by
  have k {x c r} (q : Y.Rc bs ex x) (e : Y.t x = Y.ht c) (u : Y.t x < b) (m : c ∈ bs) (g : Y.Rel c r) : x ∈ Y.close w.met b ∨ ∃ i, .row i c (.inl r) ∈ w.met := by
    refine (v _ (Nat.le_of_not_lt (Bn.1 c m · r g)) (e ▸ u)).imp (fun ⟨f, a, p, z⟩ => mem_close.2 ⟨_, Fl f a (Nat.le_trans p l) x q (e ▸ z), u, .head _⟩) fun v => ?_
    obtain ⟨y, my, p, v⟩ := v (some (c, r))
    refine (((h.owed L bi).read y my (Nat.le_trans p l) _ _ v).2 m rfl g).imp fun i => (·.elim id fun ⟨a, _, z, d⟩ => ?_)
    obtain ⟨c', v1, v2⟩ := (paid_iff L).1 ((f _ d (Nat.le_trans z p) rfl).resolve_right fun n => Nat.not_le.2 u (e ▸ n c a))
    cases a.symm.trans (h.sound L _ v1 (show Y.ht c' < tr by dsimp only at v2; omega)).1; exact v1
  induction r with
  | seed m e => exact (k (.seed m e) (L.sown _ _ _ e) u m (.inl (ne_nil_of_mem e))).elim id fun ⟨_, j⟩ => mem_close.2 ⟨_, j, show Y.ht _ < _ from L.sown _ _ _ e ▸ u, mem_ent.2 (.inl e)⟩
  | ext m => exact mem_close.2 ⟨_, (v _ (Bn.2 _ m) u).elim (fun ⟨f, a, p, z⟩ => Fl f a (Nat.le_trans p l) _ (.ext m) z) fun v => let ⟨y, my, p, v⟩ := v .none
      ((h.owed L bi).read y my (Nat.le_trans p l) _ _ v).2 _ m rfl, u, .head _⟩
  | next _ a g | lzH _ _ _ _ a _ g => have := g.2.2; rw [Z _ _ a] at this; cases this
  | lzM r a g m e ih =>
    have z := L.born _ _ _ e
    exact (k (.lzM r a g m e) z u g.1 (.inr m)).elim id fun ⟨_, j⟩ => mem_close.2 ⟨_, j, show Y.ht _ < _ from z ▸ u,
      mem_ent.2 (.inr ⟨m, mem_tried.2 ⟨_, close_at L (ih (Nat.lt_trans g.2.1 (z ▸ u))) g.2.1, a, g.2.2, e⟩⟩)⟩
/-- below a floor that stands, the closure is kept as facts -/
theorem Kept.floor {B} (Z : ∀ x c, Y.lazy x = false → Y.hit x c = false) (h : Y.Kept bs ex B tr w) (bi : B) :
    ∀ f ∈ w.floor, f.1 ≤ tr → f.2 ≤ f.1 ∧ ∀ x, Y.Rc bs ex x → Y.t x < f.2 → .ext x ∈ w.met := by
  induction h with
  | nil | heal => nofun
  | names _ _ _ e ih =>
    obtain ⟨_, l, _, e, rfl⟩ := e; exact fun f m l => (ih bi f m l).imp_right fun g x r u => mem_append_left _ (g x r u)
  | words _ _ e ih => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact ih bi
  | gets _ _ ih => exact fun f m l => (ih bi f m l).imp_right fun g x r u => mem_append_left _ (g x r u)
  | less _ _ _ _ _ ih => exact ih bi
  | cut _ l ih =>
    intro f m u; simp only [cutF, L.on, mem_filter, Bool.false_or, decide_eq_true_eq] at m ⊢
    exact let ⟨a, g⟩ := ih bi f m.1 (by omega); ⟨a, fun x r v => ⟨g x r v, show Y.t x < _ by omega⟩⟩
  | @gc _ _ w t m _ h l v k ih =>
    exact forall_mem_cons.2 ⟨fun u => ⟨l, fun x r z => mem_append_left _ (mem_map_of_mem (held L h bi u (fun f a c => (ih bi f a c).2) (k bi u).1 Z v
      (fun d a _ c => .inr ((k bi u).2 d a c)) r z))⟩, fun f a u => (ih bi f a u).imp_right fun g x r z => mem_append.2 ((Nat.lt_or_ge (Y.t x) m).imp
        (fun c => mem_map_of_mem (mem_close.2 ⟨.ext x, g x r z, c, .head _⟩)) fun c => mem_filter.2 ⟨g x r z, decide_eq_true c⟩)⟩
/-- With no need owed from the birthday to b and no debt on an entry or mark below b, the cache holds the closure below b -/
theorem whole {bd} (h : Y.Kept bs ex True tr w) (B : Y.Born bs ex bd) (Z : ∀ x c, Y.lazy x = false → Y.hit x c = false) (v : w.Covers tr bd b)
    (f : ∀ d ∈ w.debts, d.2.2.isLeft = true → Y.paid w d = true ∨ ∀ c, bs[d.2.1]? = some c → b ≤ Y.ht c) : Y.Rc bs ex x → Y.t x < b → x ∈ Y.close w.met b :=
  held L h trivial (Nat.le_refl _) (fun f a c => (h.floor L Z trivial f a c).2) B Z v fun d a _ c => f d a c
variable (h : Y.Kept bs ex True tr w) (t : (∀ y ∈ w.read, y.1 ≤ tr) ∧ (∀ y ∈ w.debts, y.1 ≤ tr) ∧ ∀ y ∈ w.none, y.1 ≤ tr)
include h t
/-- Send: no row below b spends a clean note, marked or not -/
theorem clean_spec (p : Y.clean w b x = true) {c} (g : Y.Hit bs x c) : b ≤ Y.ht c := Nat.le_of_not_lt fun l => by
  have := all_eq_true.1 p _ (mem_range.2 l)
  simp only [L.on, Bool.false_and, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨y, my, e, v⟩ := this.resolve_left (Nat.not_le.2 g.2.1)
  rw [(h.owed L trivial).none y my (t.2.2 y my) c (e ▸ g)] at v; cases v
/-- A hit on a word (a member of F) is a spend, and once its debt is paid the cache shows it -/
theorem member (O : Y.Words bs n x) {d f} (m : d ∈ w.debts) (l : f < n) (e : d.2.2 = .inr (Y.wd x f)) :
    ∃ c, Y.Hit bs x c ∧ Y.ht c < d.1 ∧ (Y.paid w d = true → x ∈ Y.close w.met b → Y.next x c ⊆ Y.close w.met d.1) := by
  obtain ⟨c, a, u, v⟩ := (h.owed L trivial).debt d m (t.2.1 d m)
  simp only [e, fits, L.on, Bool.false_or] at v
  obtain ⟨g, k⟩ := O c (mem_of_getElem? a) f l v
  refine ⟨c, g, u, fun p q y z => ?_⟩
  obtain ⟨c', v1, v2⟩ := (paid_iff L).1 p
  cases a.symm.trans (h.sound L _ v1 (Nat.lt_of_lt_of_le v2 (t.2.1 _ m))).1
  exact mem_close.2 ⟨_, v1, u, e ▸ mem_wrd.2 ⟨x, close_at L q g.2.1, k, g.2.2, .inl z⟩⟩
omit h t in
/-- a note asked on parts that cover what was not yet asked is clean, or has a debt on one of its words -/
theorem asked {h tp w'} (e : Y.stepW s w h tp xs = some w') (m : x ∈ xs) (v : ∀ i, Y.t x < i → i < b → (∃ y ∈ w.none, y.2.2 = x ∧ inT y.2.1 i = true) ∨ ∃ T ∈ tp, ∃ U ∈ T.2, inT U i = true) :
    Y.clean w' b x = true ∨ ∃ d ∈ w'.debts, ∃ f < b, d.2.2 = .inr (Y.wd x f) := Classical.or_iff_not_imp_right.2 fun n => by
  obtain ⟨rs, _, rfl⟩ := Option.map_eq_some_iff.1 e
  simp only [clean, all_eq_true, mem_range, Bool.or_eq_true, decide_eq_true_eq, any_eq_true, Bool.and_eq_true, beq_iff_eq, mem_append]
  refine fun i l => .inl ((Nat.lt_or_ge _ _).symm.imp_right fun u => (v i u l).elim (fun ⟨y, a, c⟩ => ⟨y, .inl a, c⟩) fun ⟨T, a, U, c, g⟩ => ⟨(h, U, x), .inr (mem_flatMap.2
    ⟨T, a, mem_flatMap.2 ⟨U, c, mem_map_of_mem (mem_filter.2 ⟨m, Bool.or_eq_true_iff.2 (.inr (all_eq_true.2 fun y my => decide_eq_true fun k => ?_))⟩)⟩⟩), rfl, g⟩)
  refine eq_nil_iff_forall_not_mem.2 fun p mp => n ⟨(h, p.1, .inr (Y.wd x U.1)), mem_append_right _ (mem_map_of_mem (mem_flatMap.2 ⟨y, my, ?_⟩)), _,
    Nat.lt_of_le_of_lt (inT_iff.1 g).1 l, rfl⟩
  simp only [wants, k.2]; exact mem_map_of_mem mp
/-- Floods: true servers pay every debt asked, and a Get adds none -/
theorem pays (E : Y.Exact bs ex s) (v : Live bs s) {js} : (Y.stepG s w js).debts = w.debts ∧ ∀ d ∈ w.debts, d.2 ∈ js ∨ Y.paid w d = true → Y.paid (Y.stepG s w js) d = true := by
  refine ⟨rfl, fun d m u => (paid_iff L).2 (u.elim (fun u => ?_) fun u => ((paid_iff L).1 u).imp fun _ => (·.imp_left (mem_append_left _)))⟩
  obtain ⟨c, e, l, f⟩ := (h.owed L trivial).debt d m (t.2.1 d m)
  obtain ⟨c', k⟩ := Option.isSome_iff_exists.1 (v.2.1 0 d.2 (List.getElem?_eq_some_iff.1 e).1)
  cases (E.get _ _ _ k).symm.trans e
  exact ⟨c, mem_append_right _ (mem_filterMap.2 ⟨_, u, by rw [k, Option.filter_some, ite_eq_left f]; rfl⟩), l⟩
omit h t in
/-- with no void, names and words end -/
theorem steps_end (E : Y.Exact bs ex s) (v : Live bs s) : (∀ u lo pt, ∃ w', Y.StepN s w u lo pt w') ∧
    ∀ h tp, (Y.stepW s w h tp xs).isSome = true := by
  refine ⟨fun u lo pt => ?_, fun _ _ => Option.isSome_map.trans ((asks_spec L E).2 v)⟩
  obtain ⟨ws, e⟩ := Option.isSome_iff_exists.1 (find_ends (tabs := u.tabs) (n := (bs.zipIdx.flatMap (Y.ents ·.1)).length + 1) (k := 0) (pend := u.tabs.flatMap fun T => (u.names T).map (T, ·, 0)) L E v fun y m => by
    obtain ⟨T, _, m1⟩ := mem_flatMap.1 m; obtain ⟨nm, _, rfl⟩ := mem_map.1 m1
    have := plc_le (Y := Y) (bs := bs) (T := T) (nm := nm); dsimp only; omega)
  obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 v.2.2
  exact ⟨_, ws, l, .of e, el, rfl⟩
end LedgerRules.LookupSessions.Sy
#print axioms LedgerRules.LookupSessions.Sy.Kept.owed
#print axioms LedgerRules.LookupSessions.Sy.Kept.any
#print axioms LedgerRules.LookupSessions.Sy.whole
#print axioms LedgerRules.LookupSessions.Sy.clean_spec
#print axioms LedgerRules.LookupSessions.Sy.member
#print axioms LedgerRules.LookupSessions.Sy.asked
#print axioms LedgerRules.LookupSessions.Sy.pays
#print axioms LedgerRules.LookupSessions.Sy.steps_end
