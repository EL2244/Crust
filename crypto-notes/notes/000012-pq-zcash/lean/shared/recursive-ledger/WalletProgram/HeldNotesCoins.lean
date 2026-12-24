import WalletProgram.BlockPartChains
/-! What is held = the stateless credit of every account, less notes of value 0; coins made and not spent. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
variable {cf : Conf} {st : Bool} {Mi : List Rec → Prop} {op} (m : Mined cf.d Mi op) (hasLane : cf.d.builtLane.isSome = true) (ok : ∀ c, (cf.d.sel c).P.Ok) (b0 : st = false ∨ cf.birth = 0) {ks : Ks}
theorem rd_leaf {k b x} (on : ∀ c, cf.d.P.off c = false) (mt : b.n = 0 → mintCm cf.d.o (mintRow b).2 ∈ b.leaves) (h : x ∈ rd cf k b) : x.2.cm cf.d.o ∈ b.leaves := by
  obtain ⟨g, m, rfl⟩ := mem_map.1 h; unfold got at m; dsimp only at m; split at m <;> rename_i z
  · obtain ⟨rfl, e⟩ := (PS.minted_iff on).1 (Option.mem_toList.1 m)
    have := mt (beq_iff_eq.1 z); rw [mintCm, ← e] at this; exact this
  · obtain ⟨V, -, v⟩ := mem_flatMap.1 (mem_eraseDups.1 m); cases V
    · exact (PS.scan_sound (P := (cf.d.sel (cf.d.nb b.branch)).P) on v).2
    · exact (PD.scan_sound (P := (cf.d.sel (cf.d.nb b.branch)).P) on v).2
theorem addM_b {o} {b b' : Blk W} {ms lb} (e : bodies b = bodies b') : bodies (addM o b ms lb) = bodies (addM o b' ms lb) := by
  unfold addM; split; exact e; simp only [bodies, flatten_append, map_append] at e ⊢; rw [e]
theorem hit_b {k x} {b b' : Blk W} (e : bodies b = bodies b') : hitK cf.d.o cf.d.P cf.d.hs k b x = hitK cf.d.o cf.d.P cf.d.hs k b' x := by
  have f (p : Body W → Bool) (b : Blk W) : b.flatten.any (p ·.1) = (bodies b).any p := by rw [bodies, any_map]; rfl
  let p (y : Body W) := !y.pairs.isEmpty && y.pairs.any (·.1 == cf.d.hs.Nf (val cf.d.o) (k.mkk cf.d.o cf.d.P x) y.x)
  exact (f p b).trans (e ▸ (f p b').symm)
theorem scan_b {k g} {b b' : Blk W} (e : bodies b = bodies b') : scanK cf.d.o cf.d.P k g b = scanK cf.d.o cf.d.P k g b' := by
  have f {α} (p : Body W → List α) (b : Blk W) : b.flatten.flatMap (p ·.1) = (bodies b).flatMap p := by rw [bodies, flatMap_map]
  let p (y : Body W) := (g y).filter fun x => (k x.1).any (x.2.pk == ·.pk cf.d.o cf.d.P) && y.leaves.contains (x.2.cm cf.d.o)
  exact (f p b).trans (e ▸ (f p b').symm)
include m hasLane ok b0
/-- both readers keep the node's bodies, mints and heads -/
theorem blk_form {r M} (a : Mi (r :: M)) : ∃ B, blkOf cf st r M.length = keep cf r.hd B (cutB r.x).2 M.length ∧ bodies B = bodies r.b ∧ bodies (unm B).1 = bodies (unm r.b).1 := by
  cases st; exact ⟨_, rfl, rfl, rfl⟩
  have z := b0.resolve_left nofun; have cx (z) : cutX cf.d z = cutB z := by simp only [cutX, hasLane, ite_true, cutB]
  obtain ⟨_, _, ⟨_, b, ms⟩, c, eb, nz, -⟩ := (WalletNet.good m ok a).2 r M rfl; rw [cx] at c eb
  have s := PS.node_str ((checkBlock_ok ..).1 c).1; obtain ⟨y, p, -⟩ := Option.map_eq_some_iff.1 (LedgerRules.Safe.block_root c)
  simp only [PS.strOf, p, Option.map_some, Option.getD_some] at s
  have e : bodies ((HeaderBytes.unw y.1).map (·.1)) = bodies b := Eq.trans (by simp only [bodies, HeaderBytes.txs, flatMap_def, map_flatten, map_map, Function.comp_def]) s.1
  have nz' : ∀ u ∈ ((HeaderBytes.unw y.1).map (·.1)).flatten, u.1.n ≠ 0 := fun u v => by obtain ⟨w, g, j⟩ := mem_map.1 (e ▸ mem_map_of_mem v : u.1 ∈ bodies b); exact j ▸ nz w g
  refine ⟨addM cf.d.o ((HeaderBytes.unw y.1).map (·.1)) ms (cutB r.x).2, ?_, eb ▸ addM_b e, ?_⟩
  · simp only [blkOf, z, Nat.not_lt_zero, Bool.not_true, Bool.false_eq_true, ite_false, p, Option.getD_some, s.2]
  · rw [eb, (Prod.mk.inj (addM_kept nz).1).1, (Prod.mk.inj (addM_kept nz').1).1, e]
theorem blk_bodies {r M} (a : Mi (r :: M)) : bodies (blkOf cf st r M.length).blk = bodies r.b ∧ (blkOf cf st r M.length).found = none := by
  obtain ⟨B, e, f, -⟩ := blk_form m hasLane ok b0 a; rw [e]; exact ⟨f, rfl⟩
theorem blk_lane {r M} (a : Mi (r :: M)) : let z := keep cf r.hd r.b (cutB r.x).2 M.length; let b := blkOf cf st r M.length; b.made = z.made ∧ b.spent = z.spent ∧ b.txs = z.txs := by
  obtain ⟨B, e, -, f⟩ := blk_form m hasLane ok b0 a
  have h (B : Blk W) : (netK cf.d).heads B = (bodies (unm B).1).map fun y => ⟨y.m cf.d.o cf.d.P, y.lane, y.coin, toInt y.vbal, y.fee.toNat⟩ := by rw [bodies, map_map]; rfl
  simp only [e, keep, h, f, and_self]
theorem chOf_mem : ∀ {M}, Mi M → (∀ z ∈ chOf cf st M, z.2.found = none ∧ ∃ r ∈ M, bodies z.2.blk = bodies r.b) ∧ ∀ r ∈ M, (∃ z ∈ chOf cf st M, bodies z.2.blk = bodies r.b) ∧
    HostCore.Kept r.b (mb cf.d r.b) ∧ ∀ y ∈ r.b.flatten, y.1.n = 0 → mintCm cf.d.o (mintRow y.1).2 ∈ y.1.leaves
  | [], _ => ⟨nofun, nofun⟩
  | r :: M, a => by
    have i := chOf_mem (m.down a).1; have b := blk_bodies m hasLane ok b0 a; obtain ⟨_, _, y, -, eb, nz, -⟩ := (WalletNet.good m ok a).2 r M rfl
    exact ⟨forall_mem_cons.2 ⟨⟨b.2, r, mem_cons_self, b.1⟩, fun z u => (i.1 z u).imp_right fun ⟨r, v, e⟩ => ⟨r, mem_cons_of_mem _ v, e⟩⟩,
      forall_mem_cons.2 ⟨⟨⟨_, mem_cons_self, b.1⟩, eb ▸ (addM_kept nz).2⟩, fun r u => (i.2 r u).imp_left fun ⟨z, v, e⟩ => ⟨z, mem_cons_of_mem _ v, e⟩⟩⟩
omit m hasLane ok b0 in
variable (cf) in
def credit (k : AK) (M : List Rec) : List (Note W) := creditF cf.d.o cf.d.P cf.d.hs (k.pk cf.d) (rd cf k) (archM cf.d (M.map (·.b))) (M.map (·.b))
/-- found and never hit, on the program's chain = credited by the model's accept on the archive -/
theorem unspent_iff {M} (a : Mi M) {i k x} (h : ks[i]? = some k) : let L := chOf cf st M
    (∃ j, (∃ z ∈ L, .note i j x ∈ scan cf ks z.2) ∧ ∀ z ∈ L, hit cf ks z.2 (.note i j x) = false) ↔ x.v ≠ 0 ∧ x ∈ credit cf k M := by
  obtain ⟨p, q⟩ := chOf_mem m hasLane ok b0 a; have on : ∀ c, cf.d.P.off c = false := (ok false).on
  have ac {k x} := accept_kept (k := k) (m := x) (bs := M.map (·.b)) (fun t => ok _) (WalletNet.good m ok a).1
    (by simp only [KeptL, map_map, forall_mem_map, Function.comp_def]; exact ⟨fun r u => ⟨_, mem_map_of_mem u, (q r u).2.1⟩, fun r u => ⟨_, mem_map_of_mem u, (q r u).2.1⟩⟩)
  have sc {z j} (u : z ∈ chOf cf st M) : .note i j x ∈ scan cf ks z.2 ↔ x.v ≠ 0 ∧ (j, x) ∈ scanK cf.d.o cf.d.P (some <| k.pk cf.d ·) (rd cf k) z.2.blk := by
    simp only [scan, (p z u).1, mem_append, mem_notes, mem_coins, reduceCtorEq, false_and, exists_false, or_false, Nt.note.injEq]
    exact ⟨fun ⟨_, _, _, _, ⟨e1, e2, e3⟩, g, w⟩ => by subst e1 e2 e3; cases h.symm.trans g; exact w, fun w => ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, h, w⟩⟩
  have ht (z : Bk) (j) : hit cf ks z (.note i j x) = hitK cf.d.o cf.d.P cf.d.hs (k.pk cf.d j) z.blk x := by simp only [hit, hitN, h, Option.any_some]
  simp only [credit, creditF, mem_eraseDups, mem_map, mem_filter, mem_flatMap, archM_eq, ac, ht]
  constructor
  · rintro ⟨j, ⟨z, u, s⟩, nh⟩; obtain ⟨v, s⟩ := (sc u).1 s; obtain ⟨r, w, e⟩ := (p z u).2; obtain ⟨y, my, g, pk, l⟩ := mem_scanK.1 (scan_b e ▸ s)
    refine ⟨v, (j, x), ⟨⟨_, ⟨r, w, rfl⟩, y, my, g⟩, pk, ⟨_, ⟨r, w, rfl⟩, mem_flatMap.2 ⟨y, my, l⟩⟩, ?_⟩, rfl⟩
    rintro _ ⟨r, w, rfl⟩; obtain ⟨z, u, e⟩ := (q r w).1; exact hit_b e ▸ nh z u
  · rintro ⟨v, ⟨j, _⟩, ⟨⟨_, ⟨r, w, rfl⟩, y, my, g⟩, pk, -, nh⟩, rfl⟩; obtain ⟨z, u, e⟩ := (q r w).1
    refine ⟨j, ⟨z, u, (sc u).2 ⟨v, scan_b e ▸ mem_scanK.2 ⟨y, my, g, pk, rd_leaf on ((q r w).2.2 y my) g⟩⟩⟩, fun z u => ?_⟩
    obtain ⟨r, w, e⟩ := (p z u).2; exact hit_b e ▸ nh _ ⟨r, w, rfl⟩
omit m hasLane ok b0 in
variable (cf st) in
/-- one name, one finding (else seals, keys or coin names collide) -/
def One (ks : Ks) (L : Ch (env cf st).sys) : Prop := ∀ z ∈ L, ∀ z' ∈ L, ∀ x ∈ scan cf ks z.2, ∀ y ∈ scan cf ks z'.2, Nt.id cf.d x = Nt.id cf.d y → x = y
/-- HELD, notes: no phantom; and, given One, nothing missed, in any account -/
theorem held_notes {M} (a : Mi M) {i k x} (h : ks[i]? = some k) : let v := viewOf (S := (env cf st).sys) ks (chOf cf st M)
    ((∃ j, ∃ e ∈ v.held, e.x = .note i j x) → x.v ≠ 0 ∧ x ∈ credit cf k M) ∧ (One cf st ks (chOf cf st M) → x.v ≠ 0 ∧ x ∈ credit cf k M → ∃ j, ∃ e ∈ v.held, e.x = .note i j x) := by
  obtain ⟨p, q⟩ := held_spec (S := (env cf st).sys) ks (chOf cf st M)
  refine ⟨fun ⟨j, e, u, g⟩ => (unspent_iff m hasLane ok b0 a h).1 ⟨j, g ▸ p e u⟩, fun o c => ?_⟩
  obtain ⟨j, ⟨z, u, s⟩, nh⟩ := (unspent_iff m hasLane ok b0 a h).2 c; obtain ⟨e, me, n, g⟩ := q z u _ s
  obtain ⟨-, _, mb, w⟩ := (box_spec (S := (env cf st).sys) (k := ks) ((chOf cf st M).map (·.2))).1 e (by rwa [viewOf_eq] at me); obtain ⟨t, mt, rfl⟩ := mem_map.1 mb
  have := o t mt z u _ w _ s n; exact ⟨j, e, g (this ▸ nh), this⟩
/-- HELD, coins: own rows made and never spent -/
theorem held_coins {M} (a : Mi M) {i k c} (h : ks[i]? = some k) : let L := chOf cf st M; let v := viewOf (S := (env cf st).sys) ks L
    let U := ownC (k.lane cf.d) c = true ∧ (∃ z ∈ L, c ∈ z.2.made) ∧ ∀ z ∈ L, c.id ∉ z.2.spent
    ((∃ e ∈ v.held, e.x = .coin i c) → U) ∧ (One cf st ks L → U → ∃ e ∈ v.held, e.x = .coin i c) := by
  obtain ⟨p, q⟩ := held_spec (S := (env cf st).sys) ks (chOf cf st M); have f := (chOf_mem m hasLane ok b0 a).1
  have sc {z} (u : z ∈ chOf cf st M) : .coin i c ∈ scan cf ks z.2 ↔ c ∈ z.2.made ∧ ownC (k.lane cf.d) c = true := by
    simp only [scan, (f z u).1, mem_append, mem_notes, mem_coins, reduceCtorEq, false_and, exists_false, false_or, Nt.coin.injEq]
    exact ⟨fun ⟨_, _, _, ⟨e1, e2⟩, g, w⟩ => by subst e1 e2; cases h.symm.trans g; exact w, fun w => ⟨_, _, _, ⟨rfl, rfl⟩, h, w⟩⟩
  have ht (z : Bk) : hit cf ks z (.coin i c) = false ↔ c.id ∉ z.spent := by simp [hit]
  refine ⟨fun ⟨e, u, g⟩ => ?_, fun o ⟨w, ⟨z, u, s⟩, nh⟩ => ?_⟩
  · obtain ⟨⟨z, v, s⟩, nh⟩ := p e u; rw [g] at s nh; exact ⟨((sc v).1 s).2, ⟨z, v, ((sc v).1 s).1⟩, fun z v => (ht _).1 (nh z v)⟩
  · have s := (sc u).2 ⟨s, w⟩; obtain ⟨e, me, n, g⟩ := q z u _ s
    obtain ⟨-, _, mb, w⟩ := (box_spec (S := (env cf st).sys) (k := ks) ((chOf cf st M).map (·.2))).1 e (by rwa [viewOf_eq] at me); obtain ⟨t, mt, rfl⟩ := mem_map.1 mb
    have := o t mt z u _ w _ s n; exact ⟨e, g fun y v => this ▸ (ht _).2 (nh y v), this⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.held_notes
#print axioms WalletNet.PlanLaws.held_coins
