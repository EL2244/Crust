import WalletProgram.HeldNotesCoins
/-! Coins: made and not spent = the lane's unspent set. -/
variable [WalletNet.Prims]
namespace Lane
open List WalletNet.PlanLaws
variable {E : Type} {P : Lane.Par Nat E}
theorem file_perm {mu cb} : ∀ {l j s s'}, file P mu cb j l s = some s' → s'.U ~ ents s.ht cb (idsOf P mu j l) ++ s.U
  | [], _, _, _, h => by cases h; exact .refl _
  | o :: l, j, s, s', h => by
    unfold file at h; split at h; · cases h
    split at h <;> rename_i k
    · obtain ⟨i, a, h⟩ := Option.bind_eq_some_iff.1 h; split at h; · cases h
      have := file_perm h; simp only [idsOf, a, ents, Option.toList_some, map_cons, map_nil, filter_cons, k, BEq.rfl, ite_true, cons_append] at this ⊢
      exact this.trans perm_middle
    · have := file_perm h; simp only [idsOf, ents, filter_append] at this ⊢
      rwa [filter_eq_nil_iff.2 fun x m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; simp [k]]
def mk (P : Lane.Par Nat E) (y : Nat) (i : Item Nat E) := ents y (i matches .cb ..) (itemIds P y i)
def Moves (U new : List (Lane.Ent Nat)) (sp : List Nat) (U' : List (Lane.Ent Nat)) : Prop := ∃ tk, tk ++ U' ~ new ++ U ∧ tk.map (·.id) ~ sp
theorem Moves.trans {U a p V b q X} (x : Moves U a p V) (y : Moves V b q X) : Moves U (b ++ a) (q ++ p) X := by
  obtain ⟨s, e, f⟩ := x; obtain ⟨t, g, h⟩ := y; refine ⟨t ++ s, ?_, map_append ▸ h.append f⟩
  rw [append_assoc, append_assoc]; exact (perm_append_comm_assoc ..).trans (((g.append_left s).trans (perm_append_comm_assoc ..)).trans (e.append_left b))
theorem Moves.perm {U a p V b q} (x : Moves U a p V) (e : a ~ b) (f : p ~ q) : Moves U b q V := let ⟨s, g, h⟩ := x; ⟨s, g.trans (e.append_right _), h.trans f⟩
theorem step_moves {s s' i} (h : step P s i = some s') : Moves s.U (mk P s.ht i) (i.eff s.ht).ids s'.U := by
  cases i with
  | tx x =>
    simp only [step, apply, Option.bind_eq_some_iff] at h; obtain ⟨mu, hm, u, ha, _, -, h⟩ := h; split at h; rotate_left; · cases h
    have f := file_perm h; have a := spend_spec ha
    refine ⟨u.1, ?_, .of_eq a.2.1⟩
    simp only [mk, itemIds, Item.eff, hm, Option.toList_some, flatMap_singleton, Item.outs]
    exact ((f.append_left _).trans (perm_append_comm_assoc ..)).trans (.append_left _ a.1)
  | cb o c =>
    simp only [step, close, Option.bind_eq_some_iff] at h; obtain ⟨mu, hm, h⟩ := h; split at h; rotate_left; · cases h
    obtain ⟨t, h', e⟩ := Option.bind_eq_some_iff.1 h; cases e
    exact ⟨[], by simpa only [mk, itemIds, Item.eff, hm, Option.toList_some, flatMap_singleton, Item.outs, nil_append] using file_perm h', .refl _⟩
theorem block_moves {o c} : ∀ {l s s'}, run P s (blockItems l o c) = some s' → Moves s.U ((blockItems l o c).flatMap (mk P s.ht)) ((blockItems l o c).flatMap (·.eff s.ht |>.ids)) s'.U
  | [], s, s', h => by obtain ⟨t, a, b⟩ := Option.bind_eq_some_iff.1 h; cases b; simpa [blockItems] using step_moves a
  | x :: l, s, s', h => by
    obtain ⟨t, a, b⟩ := Option.bind_eq_some_iff.1 h; have i := block_moves (l := l) b; rw [(apply_total P a).2] at i
    exact ((step_moves a).trans i).perm perm_append_comm perm_append_comm
end Lane
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
open _root_.Lane (Moves blockItems block_moves itemIds idsOf mk)
theorem acc_moves {o} {c : TransparentLane.Cf W Bytes} {s n y t b} (A : TransparentLane.Acc o c s n y t b) :
    Moves s.U (((TransparentLane.reads c).secs y).flatMap fun x => ents x.1.1 x.1.2.1 (TransparentLane.idsX c x)) ((TransparentLane.reads c).ins y) t.U := by
  obtain ⟨ord, p, r⟩ := A.run; have p : blockItems ord b.cb b.extra ~ blockItems (TransparentLane.txs c b y.2.1) b.cb b.extra := (p.map _).append_right _
  have g {α} (f : _root_.Lane.Item Nat Bytes → List α) (z : ∀ m v e, f (.tx (TransparentLane.nil.tx c b.y m v e)) = []) (u : ∀ (x : TransparentLane.Sec Bytes) m v e, f (.tx (x.tx c b.y m v e)) = f (.tx (x.tx c b.y m v 0))) :
      (blockItems (TransparentLane.txs c b y.2.1) b.cb b.extra).flatMap f = (TransparentLane.secsOf c b y.2.1).flatMap fun x => f (TransparentLane.item c x.1 x.2.1 x.2.2) := by
    simp only [blockItems, TransparentLane.txs, TransparentLane.secsOf, map_append, flatMap_append, flatMap_map, append_assoc, flatMap_singleton]
    congr 1; induction y.2.1.zip b.tied with
    | nil => rfl
    | cons a l i => obtain ⟨h, _ | x⟩ := a <;> simp only [flatMap_cons, filterMap_cons, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, i, z, nil_append, u _ _ _ h.fee]; rfl
  refine (block_moves r).perm ((p.flatMap_right _).trans (.of_eq ?_)) ((p.flatMap_right _).trans (.of_eq ?_))
  · rw [g _ (fun _ _ _ => by simp [mk, itemIds, _root_.Lane.Item.outs, TransparentLane.Sec.tx, TransparentLane.nil, idsOf, ents]) (fun _ _ _ _ => rfl), TransparentLane.secs_eq A.dec]
    refine flatMap_congr fun x m => ?_; have := (TransparentLane.sec_tx m).1; obtain ⟨⟨_, _ | _, _⟩, _⟩ := x <;> cases this <;> rw [← A.ht.1] <;> rfl
  · rw [g _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl), Reads.ins, TransparentLane.secs_eq A.dec]
    refine flatMap_congr fun x m => ?_; have := (TransparentLane.sec_tx m).2; obtain ⟨⟨_, _ | _, x⟩, _⟩ := x
    · rfl
    · have : x.ins = [] := (this.resolve_right (by simp)).2.2.1; show [] = x.ins.map _; rw [this]; rfl
variable (cf : Conf)
/-- the lane's own run (the model's block rule) over the mined records -/
inductive LaneRun : List Rec → Lane.St Nat → Prop
  | nil {s} : s.U = [] → LaneRun [] s
  | cons {r M s t ms} : LaneRun M s → TransparentLane.block cf.d.o FixedLane.cz s M.length (TransparentLane.cutG (cutB r.x).2.toList).1 ((netK cf.d).heads r.b) ms = .ok t → LaneRun (r :: M) t
variable {cf} {st : Bool} {Mi : List Rec → Prop} {op} (m : Mined cf.d Mi op) (hasLane : cf.d.builtLane.isSome = true) (ok : ∀ c, (cf.d.sel c).P.Ok) (b0 : st = false ∨ cf.birth = 0)
include m hasLane ok b0
theorem lane_moves {M s} (h : LaneRun cf M s) (a : Mi M) : Moves [] ((chOf cf st M).flatMap (·.2.made)) ((chOf cf st M).flatMap (·.2.spent)) s.U := by
  induction h with
  | nil e => exact ⟨[], .of_eq e, .refl _⟩
  | @cons r M s t ms _ b i =>
    obtain ⟨w, A⟩ := TransparentLane.block_ok (y := (_, _, ms)) rfl b; have z := (i (m.down a).1).trans (acc_moves A); obtain ⟨e, f, -⟩ := blk_lane m hasLane ok b0 a
    simp only [chOf, flatMap_cons, e, f, keep]; exact z
/-- COINS: made and not spent is unspent on the lane; the converse, and Late for coins, if ids are apart -/
theorem coins_lane {r M s} (h : LaneRun cf (r :: M) s) (a : Mi (r :: M)) (c) : let L := chOf cf st (r :: M)
    ((∃ z ∈ L, c ∈ z.2.made) ∧ (∀ z ∈ L, c.id ∉ z.2.spent) → c ∈ s.U) ∧ (((L.flatMap (·.2.made)).map (·.id)).Nodup → c ∈ s.U → (∃ z ∈ L, c ∈ z.2.made) ∧ ∀ z ∈ L, c.id ∉ z.2.spent) ∧
    ∀ z ∈ L, ∀ i ∈ z.2.spent, ∃ y ∈ L, ∃ e ∈ y.2.made, e.id = i := by
  obtain ⟨tk, p, q⟩ := lane_moves m hasLane ok b0 h a; rw [append_nil] at p
  refine ⟨fun ⟨u, v⟩ => (mem_append.1 (p.symm.subset (mem_flatMap.2 u))).resolve_left fun w => ?_, fun nd u => ⟨mem_flatMap.1 (p.subset (mem_append_right _ u)), fun z v w => ?_⟩, fun z v i w => ?_⟩
  · obtain ⟨z, x, y⟩ := mem_flatMap.1 (q.subset (mem_map_of_mem w)); exact v z x y
  · have := (p.map (·.id)).nodup_iff.2 nd; rw [map_append] at this
    exact (nodup_append.1 this).2.2 _ (q.symm.subset (mem_flatMap.2 ⟨z, v, w⟩)) _ (mem_map_of_mem u) rfl
  · obtain ⟨e, x, rfl⟩ := mem_map.1 (q.symm.subset (mem_flatMap.2 ⟨z, v, w⟩)); obtain ⟨y, g, j⟩ := mem_flatMap.1 (p.subset (mem_append_left _ x)); exact ⟨y, g, e, j, rfl⟩
omit m hasLane ok b0 in
variable (cf st) in
/-- no block shows the word of an own note that is first found above it (its owners never signed for a note that they had not found) -/
def Seen (ks : Ks) : Ch (env cf st).sys → Prop | [] => True | y :: L => Seen ks L ∧ ∀ x ∈ notes cf ks y.2.blk,
  (∃ e ∈ (viewOf (S := (env cf st).sys) ks L).box, Nt.id cf.d e.x = Nt.id cf.d x) ∨ ∀ z ∈ L, hit cf ks z.2 x = false
theorem late {ks M s} (h : LaneRun cf M s) (a : Mi M) (nd : (((chOf cf st M).flatMap (·.2.made)).map (·.id)).Nodup) (sn : Seen cf st ks (chOf cf st M)) : Late (S := (env cf st).sys) ks (chOf cf st M) := by
  induction h with
  | nil => trivial
  | @cons r M s t ms h _ i =>
    rw [chOf, flatMap_cons, map_append, nodup_append] at nd; refine ⟨i (m.down a).1 nd.2.1 sn.1, fun x u => ?_⟩
    have u : x ∈ scan cf ks _ := u; simp only [scan, (blk_bodies m hasLane ok b0 a).2] at u
    refine (mem_append.1 u).elim (sn.2 x) fun u => .inr fun z v => ?_; obtain ⟨_, _, e, rfl, -, u, -⟩ := mem_coins.1 u
    cases M; cases v
    refine Bool.eq_false_iff.2 fun w => ?_; obtain ⟨y, g, e', j, q⟩ := (coins_lane m hasLane ok b0 h (m.down a).1 e).2.2 z v _ (contains_iff_mem.1 w)
    exact nd.2.2 _ (mem_map_of_mem u) _ (mem_map_of_mem (mem_flatMap.2 ⟨y, g, j⟩)) q.symm
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.late
#print axioms WalletNet.PlanLaws.coins_lane
