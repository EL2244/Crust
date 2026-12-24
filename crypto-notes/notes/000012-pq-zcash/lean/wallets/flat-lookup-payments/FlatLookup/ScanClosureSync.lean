import FlatLookup.ApprovedPagesFound
import FlatLookup.LookupInstance
import FeeChannel.FeeChangeKey
/-! The closure is the scan's; sessions; Send; on THE node on bytes; the join with final. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe Safe.Fam PS LookupSessions
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : FL W} {pg t0 kd : Nat} {au vr : W} {bs : List (Rwb W)} {m : PS W} {ms : List (Nat × Nat × Nat × W × U)}
  {b : Rwb W} {g : Got W} {x : Fl W} {t : Nat}
local notation "Y" => FL.sy o P Hs F pg t0 kd au vr
local notation "Ex" => FL.mintI o P au vr m ms
theorem ents_raw {h e} (u : e ∈ F.ents o P kd h) : (F.raw o h)[e.2]? = some e.1 := mem_zipIdx_iff_getElem?.1 (mem_filter.1 u).1
theorem ents_find {h e} (u : e ∈ F.ents o P 1 h) : (F.ents o P kd h).find? (·.2 == e.2) = some e ∧ ∃ z, (z, 0) ∈ F.ents o P 1 h := by
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨e, (Nat.eq_zero_or_pos kd).elim (fun z => ents_sub (z ▸ Nat.zero_le _) u) fun z => by rwa [ents_pos (Nat.ne_of_gt z)],
    beq_self_eq_true _⟩ : ((F.ents o P kd h).find? (·.2 == e.2)).isSome = true)
  have z := beq_iff_eq.1 (find?_some (p := fun y : List W × Nat => y.2 == e.2) f)
  refine ⟨f.trans (congrArg some (Prod.ext (Option.some.inj ((z ▸ ents_raw (mem_of_find?_eq_some f)).symm.trans (ents_raw u))) z)),
    _, mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.1 (ents_raw u)).1)), ?_⟩⟩
  have := (mem_filter.1 u).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact this.imp_right (·.imp_left (·.imp_right Nat.zero_lt_of_lt))
theorem mem_seed {r} : x ∈ F.seed o P kd au vr b r ↔ r = 0 ∧ F.marked o P au vr b.2 = true ∧ ((∃ g ∈ F.own o P kd au vr b.2, .hld b.1 g = x) ∨ ∃ g ∈ F.sent o P kd vr b.2, .snt b g = x) ∨
    ∃ e ∈ F.ents o P kd b.2.toHd, r = e.2 + 1 ∧ ∃ g ∈ F.reads o P kd (F.ik o vr) (pkJ o P au vr) b.2 e, x = .rcv b g ∨ x = .hld b.1 g := by
  cases r
  · simp [seed, -Prod.exists]
  · simp only [seed, mem_flatMap, mem_filter, beq_iff_eq, mem_cons, not_mem_nil, or_false, Nat.succ_ne_zero, false_and, false_or, Nat.add_right_cancel_iff, and_assoc]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => eq_comm
theorem rel_iff {r} (u : (Y).Rel b r) : r = 0 ∧ F.marked o P au vr b.2 = true ∨
    ∃ e ∈ F.ents o P kd b.2.toHd, r = e.2 + 1 ∧ ∃ g, g ∈ F.reads o P kd (F.ik o vr) (pkJ o P au vr) b.2 e :=
  u.elim (fun u => let ⟨_, u⟩ := exists_mem_of_ne_nil _ u; (mem_seed.1 u).imp (fun u => ⟨u.1, u.2.1⟩) fun ⟨e, a, b, g, c, _⟩ => ⟨e, a, b, g, c⟩)
    fun u => .inl ((Bool.and_eq_true_iff.1 u).imp_left beq_iff_eq.1)
variable (on : ∀ c, P.off c = false)
include on
theorem law (p : 0 < pg ∧ 0 < t0) : (Y).Law := by
  refine ⟨fun _ => on _, fun x b z u => ?_, fun b r z u => ?_, fun _ _ => rfl, fun b r u => mem_range.2 ?_, p⟩
  · cases x <;> cases u; rfl; contradiction
  · obtain ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, _, _, rfl | rfl⟩ := mem_seed.1 u <;> rfl
  · obtain ⟨rfl, _⟩ | ⟨e, a, rfl, _⟩ := rel_iff u
    exacts [Nat.succ_pos _, Nat.succ_lt_succ (List.getElem?_eq_some_iff.1 (ents_raw a)).1]
variable (k0 : kd ≠ 0)
include k0
/-- EVERY ROW UNDER OWN KEYS PASSES the filter and N, for any nonce, tag, salt and part -/
theorem named {pre pi mu T} (c) (mc : c ∈ bs) (v : inT T c.1 = true) (r) (u : (Y).Rel c r) (p : F.part o pi mu (some (c, r)) = true) :
    ∃ nm ∈ F.names o kd vr pre T ((F.occ o P pre bs T).filter (pi ·.1)), (Y).name c r nm = true ∧ (Y).pass T nm ((Y).tag T c r) = true := by
  have k {k} (f : F.fld o P c.2.toHd r = some (F.tg o (r == 0) k c.2.toHd (r - 1))) (w : k ∈ if (r == 0) = true then [F.k0 o vr] else
      (range (F.q kd)).map fun i => F.tk o (F.X.ek (F.X.dk o (F.ik o vr) i))) :
      ∃ nm ∈ F.names o kd vr pre T ((F.occ o P pre bs T).filter (pi ·.1)), (Y).name c r nm = true ∧ (Y).pass T nm ((Y).tag T c r) = true :=
    ⟨(_, k), mem_flatMap.2 ⟨((r == 0, F.nuA o c.2.toHd (r - 1)), _), mem_filter.2 ⟨mem_flatMap.2 ⟨c, mem_filter.2 ⟨mc, v⟩, mem_filterMap.2 ⟨r, (law (Hs := Hs) on ⟨Nat.one_pos, Nat.one_pos⟩).ents c r u,
      by rw [f]; rfl⟩⟩, p⟩, mem_map_of_mem (mem_filter.2 ⟨w, beq_self_eq_true _⟩)⟩, by simp [sy, f], by simp only [sy, f]; exact beq_self_eq_true _⟩
  obtain ⟨rfl, z⟩ | ⟨e, a, rfl, g, z⟩ := rel_iff u
  · simp only [marked, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff, beq_iff_eq] at z
    obtain ⟨e, a⟩ := exists_mem_of_ne_nil _ z.1.1
    obtain ⟨_, a⟩ := (ents_find (kd := 0) a).2
    exact k ((congrArg _ (ents_find a).1).trans (congrArg some z.1.2)) (.head _)
  · obtain ⟨i, mi, z⟩ := mem_filterMap.1 z
    exact k ((congrArg _ (ents_find (by rwa [ents_pos k0] at a)).1).trans (congrArg some ((recv_some on z).1 k0))) (mem_map_of_mem mi)
/-- ALL READERS AGREE: notes, receipts and Sent of the closure are those of the scan of blocks; a spend is a row that files the note's word -/
theorem closure {A} : ((Y).Cl bs Ex A (.hld t g) ↔ (∃ b ∈ bs, b.1 = t ∧ g ∈ F.scan o P kd au vr b.2) ∨ .hld t g ∈ Ex) ∧
    ((Y).Cl bs Ex A (.rcv b g) ↔ b ∈ bs ∧ g ∈ F.incoming o P kd (F.ik o vr) (pkJ o P au vr) b.2) ∧
    ((Y).Cl bs Ex A (.snt b g) ↔ b ∈ bs ∧ F.marked o P au vr b.2 = true ∧ g ∈ F.sent o P kd vr b.2) ∧
    ((Y).Cl bs Ex A (.spt t g) → ∃ s c, (Y).Cl bs Ex A (.hld s g) ∧ (Y).Hit bs (.hld s g) c ∧ c.1 = t) := by
  have inv {x} (r : (Y).Cl bs Ex A x) : (∃ b ∈ bs, ∃ i, x ∈ F.seed o P kd au vr b i) ∨ (x ∈ Ex ∧ ∃ t g, x = .hld t g) ∨
      ∃ s g c, (Y).Cl bs Ex A (.hld s g) ∧ (Y).Hit bs (.hld s g) c ∧ x = .spt c.1 g := by
    cases r with
    | seed a u => exact .inl ⟨_, a, _, u⟩
    | ext u => exact .inr (.inl ⟨u, let ⟨_, _, e⟩ := mem_filterMap.1 u; let ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; ⟨_, _, e.symm⟩⟩)
    | @next y _ _ r _ h u | @lzM y _ _ _ r _ h _ u | @lzH y _ _ _ r _ h _ _ _ _ u => cases y <;> cases u; exact .inr (.inr ⟨_, _, _, r, h, rfl⟩); contradiction
  refine ⟨⟨fun r => ?_, ?_⟩, ⟨fun r => ?_, fun ⟨a, u⟩ => let ⟨e, c, u⟩ := mem_flatMap.1 u; .seed a (mem_seed.2 (.inr ⟨e, c, rfl, g, u, .inl rfl⟩))⟩,
    ⟨fun r => ?_, fun ⟨a, c, u⟩ => .seed a (mem_seed.2 (.inl ⟨rfl, c, .inr ⟨g, u, rfl⟩⟩))⟩, fun r => ?_⟩
  rotate_left
  · rintro (⟨b, a, rfl, u⟩ | u); rotate_left; exact .ext u
    exact ((mem_scan on).1 u).elim (fun u => let ⟨e, c, u⟩ := mem_flatMap.1 u; .seed a (mem_seed.2 (.inr ⟨e, c, rfl, g, u, .inr rfl⟩)))
      fun u => .seed a (mem_seed.2 (.inl ⟨rfl, u.1 k0, .inl ⟨g, u.2, rfl⟩⟩))
  all_goals obtain ⟨b, a, _, u⟩ | ⟨u, _, _, ⟨⟩⟩ | ⟨_, _, _, u, v, ⟨⟩⟩ := inv r
  any_goals obtain ⟨_, c, ⟨_, d, ⟨⟩⟩ | ⟨_, d, ⟨⟩⟩⟩ | ⟨e, c, _, _, d, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩ := mem_seed.1 u
  exacts [⟨a, mem_flatMap.2 ⟨e, c, d⟩⟩, ⟨a, c, d⟩, ⟨_, _, u, v, rfl⟩, .inl ⟨b, a, rfl, (mem_scan on).2 (.inr ⟨fun _ => c, d⟩)⟩,
    .inl ⟨b, a, rfl, (mem_scan on).2 (.inl (mem_flatMap.2 ⟨e, c, d⟩))⟩, .inr u]
omit on k0
theorem rows_lt {ch : List (Blk W)} (u : b ∈ rows ch) : b.1 < ch.length := by
  induction ch with
  | nil => cases u
  | cons _ r ih => exact (mem_append.1 u).elim (fun m => Nat.lt_succ_of_lt (ih m)) fun m => let ⟨_, _, e⟩ := mem_map.1 m; e ▸ Nat.lt_succ_self _
variable {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {a : Arch W (Hs.S W)}
theorem rows_eq {ch : List (Blk W × List (Mt W))} (H : Fm.Ok Sg D lv (viewsM o P (ch.map (mb o))) Z M) (e : Z.map (·.b) = Safe.bodies (ch.map (·.1))) :
    Z.map (fun y => (y.t, y.b)) = rows (ch.map (·.1)) := by
  have k : ∀ {l l' : List (Nat × Body W)}, l.map (·.2) = l'.map (·.2) → (∀ x ∈ l, x.2.pairs ≠ []) →
      l.flatMap (fun x => x.2.pairs.map (x.1, x.2.x.toNat, ·)) = l'.flatMap (fun x => x.2.pairs.map (x.1, x.2.x.toNat, ·)) → l = l' := fun {l} => by
    induction l with
    | nil => intro l' a _ _; simpa using a.symm
    | cons x l ih =>
      rintro (_ | ⟨y, l'⟩) a n f; cases a
      obtain ⟨a1, a2⟩ := cons.inj a
      obtain ⟨f1, f2⟩ := append_inj f (by simp [show x.2 = y.2 from a1])
      obtain ⟨u, r, eu⟩ := exists_cons_of_ne_nil (n x (.head _))
      dsimp only at f1; rw [← show x.2 = y.2 from a1, eu] at f1
      rw [ih a2 (fun x m => n x (.tail _ m)) f2, show x = y from Prod.ext (congrArg Prod.fst (cons.inj f1).1 :) a1]
  refine k (by rw [rows_snd, ← e, map_map]; rfl) (forall_mem_map.2 fun z m => ne_nil_of_length_pos (by have := (H.body z m).1.count; dsimp only; omega)) ?_
  rw [flatMap_map, ← H.actsT]; clear H e
  induction ch with
  | nil => rfl
  | cons l r ih =>
    rw [map_cons, map_cons, rows, flatMap_append, ← ih]
    simp [viewsM, actsT_snoc, -map_reverse, -map_flatten, mb, Blk.view, map_flatMap, flatMap_map, Function.comp_def]
/-- mints with their heights -/
def mintsT : List (Blk W × List (Mt W)) → List (Nat × Mt W)
  | [] => [] | l :: r => mintsT r ++ l.2.map (r.length, ·)
theorem mem_mintsT {ch : List (Blk W × List (Mt W))} {y} (h : y ∈ mintsT ch) : ∃ n, (y.1, n) ∈ mkM o P ch ∧ n.psi = mintPsi o y.2.1 := by
  induction ch with
  | nil => cases h
  | cons l r ih =>
    obtain u | u := mem_append.1 h
    · exact let ⟨n, b, e⟩ := ih u; ⟨n, mem_append_left _ b, e⟩
    · obtain ⟨y, my, rfl⟩ := mem_map.1 u; exact ⟨_, mem_append_right _ (mem_map_of_mem my), rfl⟩
variable (o P F kd au vr m ms) in
/-- calls of a reader: openings and nullifiers of what the scan finds -/
def readC (N : W → U → List (Safe.Call W)) (ch : List (Blk W)) : List (Safe.Call W) := (F.found o P kd au vr m (rows ch) (ms.map (·.2))).flatMap fun g =>
  openC o (pakV o au vr g.j) g.nt ++ (range (ch.length / P.E + 1)).flatMap fun f => N (nk o P au vr g) (.ofNat f)
variable (o P Hs F pg t0 kd au vr m ms a) in
/-- each note of the closure is found by the scan; its words are filed by its spend alone, which exists iff the chain shows its nullifier -/
def Lit (ch : List (Blk W)) : Prop := ∀ t g, (Y).All (rows ch) Ex (.hld t g) → g ∈ F.found o P kd au vr m (rows ch) (ms.map (·.2)) ∧
  (Y).Words (rows ch) ch.length (.hld t g) ∧ ((∃ c, (Y).Hit (rows ch) (.hld t g) c) ↔ a.live o P Hs (nk o P au vr g) = false)
variable {ch : List (Blk W)}
theorem lit_any (k0 : kd ≠ 0) (c : Cx o P D) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch) (av : a.views = vs)
    (k : readC o P F kd au vr m ms (Fm.N 0).nfC ch ⊆ D) (hm : ∀ y ∈ ms, ∃ n, (y.1, n) ∈ M ∧ n.psi = mintPsi o y.2.2.1) : Lit o P Hs F pg t0 kd au vr m ms a ch := fun t g r => by
  have on := c.ok.on
  obtain ⟨f, n, md, ps⟩ : g ∈ F.found o P kd au vr m (rows ch) (ms.map (·.2)) ∧ ∃ n, Fm.Made Z M t n ∧ n.psi = g.nt.psi := by
    obtain ⟨b, mb, rfl, u⟩ | u := (closure (b := (0, ⟨⟨0, [], 0, 0, 0, 0, au, []⟩, 0, [], 0, au⟩)) on k0).1.1 r
    · have f : g ∈ F.found o P kd au vr m (rows ch) (ms.map (·.2)) := mem_append_left _ (mem_flatMap.2 ⟨b, mb, u⟩)
      obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mb)
      have v := k (mem_flatMap.2 ⟨g, f, .head _⟩)
      obtain ⟨n, mn, e⟩ := (H.body z mz).1.leaf (cx c _) (scan_sound on u).2 ⟨_, v, rfl⟩
      exact ⟨f, n, .inl ⟨z, mz, rfl, mn⟩, (c.cm ((H.body z mz).1.made (cx c _) mn).1 v e).2.1⟩
    · obtain ⟨y, my, u⟩ := mem_filterMap.1 u
      obtain ⟨_, e, ⟨⟩⟩ := Option.map_eq_some_iff.1 u
      obtain ⟨n, u, v⟩ := hm y my
      exact ⟨mem_append_right _ (mem_filterMap.2 ⟨_, mem_map_of_mem my, e⟩), n, .inr u, ((minted_iff on).1 e).1 ▸ v⟩
  have kc := append_subset.1 fun _ u => k (mem_flatMap.2 ⟨g, f, u⟩)
  have e : nk o P au vr g = o.H DomainTagNumber.mk [(pakV o au vr g.j).nk, (pakV o au vr g.j).hd o, g.nt.rcm, g.nt.psi] := by simp only [nk, PK.mkk, mkOf, Safe.u_on on]; rfl
  have km := kc.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have sp {z y i} (mz : z ∈ Z) (my : y ∈ z.b.pairs) (l : i ≤ ch.length / P.E) (u : Hs.Nf (val o) (nk o P au vr g) (.ofNat i) = y.1 ∨ Hs.Nf (val o) (nk o P au vr g) (.ofNat i) = y.2) :
      (Y).Hit (rows ch) (.hld t g) (z.t, z.b) ∧ (if z.b.x.toNat = z.t / P.E then y.1 else y.2) = Hs.Nf (val o) (nk o P au vr g) (.ofNat (z.t / P.E)) ∧
        Hs.Nf (val o) (nk o P au vr g) (.ofNat z.b.x.toNat) = y.1 ∧ z.b.x.toNat ≤ P.x vs.length := by
    have q : (Fm.N 0).nfC (nk o P au vr g) (.ofNat i) ⊆ D := fun _ v => kc.2 (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le l), v⟩)
    obtain ⟨h, an⟩ := H.body z mz
    obtain ⟨w, mw, rfl⟩ := h.pair (cx c _) my
    rcases h.word (cx c _) mw u with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
    rotate_left
    · exact absurd (nf_t c q rfl t) (by decide)
    · exact absurd (nf_t c q rfl t) (by decide)
    · exact (nf_v c ⟨_, km, e⟩ q rfl w).elim
    have s2 := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap mw
    have mk := nf_eq c q q' e'
    have xs := (c.nc.args km (p.pos (by simp [Safe.posC, s2])) (e.symm.trans (mk.trans (sp_eq on s2 w.rho).2.2.2))).2
    simp only [cons.injEq, and_true] at xs
    obtain ⟨i, li, n', md', _, _, _, f', _⟩ := H.birth c h an s
    obtain ⟨s0, s1⟩ := p.shows (cx c _) s2
    obtain ⟨_, _, l, ex, _⟩ := an _ p.lt
    have ep := H.epoch mz
    have wd : (if z.b.x.toNat = z.t / P.E then w.g.1 else w.g.2) = Hs.Nf (val o) (nk o P au vr g) (.ofNat (z.t / P.E)) := by
      rw [mk]; split
      · next e => exact e ▸ s0
      · rw [show z.t / P.E = z.b.x.toNat + 1 by omega, UInt64.ofNat_add]; exact s1
    exact ⟨⟨er ▸ mem_map_of_mem mz, show t < _ from H.madeT c md' md (f'.trans (xs.2.2.2.symm.trans ps.symm)) ▸ li, contains_iff_mem.2 (mem_map.2 ⟨_, my, wd⟩)⟩, wd,
      mk ▸ s0.symm, ex ▸ Nat.div_le_div_right (by omega)⟩
  have wo {c i} (mc : c ∈ rows ch) (l : i < ch.length) (u : ((Y).filed c).contains ((Y).wd (.hld t g) i) = true) : ((Y).Hit (rows ch) (.hld t g) c ∧
      (Y).wd (.hld t g) c.1 = (Y).wd (.hld t g) i) ∧ ∃ y ∈ ChainCircuits.acts vs, y.1 ≤ P.x vs.length ∧ Hs.Nf (val o) (nk o P au vr g) (.ofNat y.1) = y.2.1 := by
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mc)
    obtain ⟨y, my, u⟩ := mem_map.1 (contains_iff_mem.1 u)
    obtain ⟨p, q, v, w⟩ := sp mz my (Nat.div_le_div_right (Nat.le_of_lt l)) (by split at u; exact .inl u.symm; exact .inr u.symm)
    exact ⟨⟨p, q.symm.trans u⟩, _, H.acts ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem my⟩, w, v⟩
  refine ⟨f, fun c mc i l u => (wo mc l u).1, ?_⟩
  have lv : a.live o P Hs (nk o P au vr g) = false ↔ ∃ y ∈ ChainCircuits.acts vs, y.1 ≤ P.x vs.length ∧ Hs.Nf (val o) (nk o P au vr g) (.ofNat y.1) = y.2.1 := by
    simp only [Arch.live, av, all_eq_false, Bool.not_eq_true, bne_eq_false_iff_eq, ChainCircuits.acts, mem_flatMap, getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, length_range, getElem_range]
    exact ⟨fun ⟨v, a, g, b, _, ⟨l, rfl⟩, e⟩ => ⟨g, ⟨v, a, b⟩, Nat.le_of_lt_succ l, e⟩, fun ⟨g, ⟨v, a, b⟩, l, e⟩ => ⟨v, a, g, b, _, ⟨Nat.lt_succ_of_le l, rfl⟩, e⟩⟩
  rw [lv]; refine ⟨fun ⟨c, h⟩ => (wo h.1 (rows_lt h.1) h.2.2).2, fun ⟨y, my, _, u⟩ => ?_⟩
  obtain ⟨z, mz, m1⟩ := mem_flatMap.1 (H.acts ▸ my); obtain ⟨y, m2, rfl⟩ := mem_map.1 m1
  exact ⟨_, (sp mz m2 (Nat.le_trans (H.epoch mz).1 (Nat.div_le_div_right (Nat.le_of_lt (rows_lt (b := (z.t, z.b)) (er ▸ mem_map_of_mem mz))))) (.inl u)).1⟩
theorem Lit.live (lt : Lit o P Hs F pg t0 kd au vr m ms a ch) (on : ∀ c, P.off c = false) (k0 : kd ≠ 0) (mb : b ∈ rows ch) (u : g ∈ F.scan o P kd au vr b.2) :
    a.live o P Hs (nk o P au vr g) = false ↔ ∃ c ∈ rows ch, files o P Hs (nk o P au vr g) c = true :=
  let ⟨_, k2, k3⟩ := lt b.1 g ((closure (b := b) on k0).1.2 (.inl ⟨b, mb, rfl, u⟩)); ⟨fun e => let ⟨c, v⟩ := k3.2 e; ⟨c, v.1, v.2.2⟩, fun ⟨c, v, e⟩ => k3.1 ⟨c, (k2 c v _ (rows_lt v) e).1⟩⟩
theorem lit_wit {ch : List (Blk W × List (Mt W))} {D2 s} (k0 : kd ≠ 0) (mm : ∀ y ∈ ms, (y.1, y.2.2) ∈ mintsT ch) (h : ChainS o P Hs Fm.sch (ch.map (mb o)) s)
    (k : readC o P F kd au vr m ms (Fm.N 0).nfC (ch.map (·.1)) ⊆ D) (w : WitClean Fm Sg ch D D2) : Lit o P Hs F pg t0 kd au vr m ms (archS o P Hs Fm.sch (ch.map (mb o))) (ch.map (·.1)) :=
  let ⟨_, c, _, zb, H, _⟩ := w; lit_any k0 c H (rows_eq H zb) h.arch.2.1 k fun y u => mem_mintsT (mm y u)
theorem readC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) : Tg (readC o P F kd au vr m ms (Fm.N 0).nfC ch) :=
  Tg_flat fun _ => Tg_app.2 ⟨by unfold openC cmC; tg, Tg_flat fun _ => (t 0).nf _ _⟩
variable (on : ∀ c, P.off c = false) (k0 : kd ≠ 0) (p0 : 0 < pg ∧ 0 < t0) {tr n bd e : Nat} {w : Fs (Fl W) (Rwb W) W}
include on k0 p0
/-- A BOX THAT LIES on tags and words but serves whole true bodies (Sy.Paths, in Kept), on any blocks: under true headers receipts and notes are the scan's, and 'spent' is true -/
theorem sync_lied (lt : Lit o P Hs F pg t0 kd au vr m ms a ch) {B} (h : (Y).Kept (rows ch) Ex B tr w) :
    (.rcv b g ∈ (Y).close w.met n → b.1 < tr → b ∈ rows ch ∧ g ∈ F.incoming o P kd (F.ik o vr) (pkJ o P au vr) b.2) ∧
    (.hld t g ∈ (Y).close w.met n → t < tr → g ∈ F.found o P kd au vr m (rows ch) (ms.map (·.2))) ∧ (.spt t g ∈ (Y).close w.met n → t < tr → a.live o P Hs (nk o P au vr g) = false) :=
  have k {x} := Sy.close_all (x := x) (n := n) (law on p0) (h.sound (law on p0))
  ⟨fun u l => (closure (t := t) on k0).2.1.1 (k u l), fun u l => (lt t g (k u l)).1, fun u l => let ⟨s, c, r, v, _⟩ := (closure (b := b) on k0).2.2.2 (k u l); (lt s g r).2.2.1 ⟨c, v⟩⟩
variable (o P Hs F pg t0 kd au vr bs m ms bd tr e w) in
/-- the cache passed the header test; from a true birthday to e no need is owed, and no debt on an entry or mark below e is open -/
structure Ended : Prop where
  kept : (Y).Kept bs Ex True tr w
  hdr : (∀ y ∈ w.read, y.1 ≤ tr) ∧ (∀ y ∈ w.debts, y.1 ≤ tr) ∧ ∀ y ∈ w.none, y.1 ≤ tr
  le : e ≤ tr
  born : (Y).Born bs Ex bd
  read : w.Covers tr bd e
  paid : ∀ d ∈ w.debts, d.2.2.isLeft = true → (Y).paid w d = true ∨ ∀ c, bs[d.2.1]? = some c → e ≤ c.1
/-- Then the cache holds exactly the scan's notes, receipts and Sent below e, and every marked spend. -/
theorem sync_exact (h : Ended o P Hs F pg t0 kd au vr bs m ms tr bd e w) : let S := (Y).close w.met e
    (.hld t g ∈ S ↔ t < e ∧ ((∃ b ∈ bs, b.1 = t ∧ g ∈ F.scan o P kd au vr b.2) ∨ .hld t g ∈ Ex)) ∧
    (.rcv b g ∈ S ↔ b.1 < e ∧ b ∈ bs ∧ g ∈ F.incoming o P kd (F.ik o vr) (pkJ o P au vr) b.2) ∧
    (.snt b g ∈ S ↔ b.1 < e ∧ b ∈ bs ∧ F.marked o P au vr b.2 = true ∧ g ∈ F.sent o P kd vr b.2) ∧
    (.hld t g ∈ S → (Y).Hit bs (.hld t g) b → b.1 < e → F.marked o P au vr b.2 = true → .spt b.1 g ∈ S) := by
  have L := law (o := o) (Hs := Hs) (F := F) (kd := kd) (au := au) (vr := vr) on p0
  have a {x} (u : x ∈ (Y).close w.met e) := And.intro (Sy.close_lt L u) (Sy.close_all L (h.kept.sound L) u (Nat.lt_of_lt_of_le (Sy.close_lt L u) h.le))
  have c {x} := Sy.whole (x := x) L h.kept h.born (fun x _ z => by cases x <;> first | rfl | cases z) h.read h.paid
  have k {A} := closure (o := o) (Hs := Hs) (F := F) (pg := pg) (t0 := t0) (au := au) (vr := vr) (bs := bs) (m := m) (ms := ms) (b := b) (g := g) (t := t) (A := A) on k0
  exact ⟨⟨fun u => (a u).imp_right k.1.1, fun u => c (k.1.2 u.2) u.1⟩, ⟨fun u => (a u).imp_right k.2.1.1, fun u => c (k.2.1.2 u.2) u.1⟩,
    ⟨fun u => (a u).imp_right k.2.2.1.1, fun u => c (k.2.2.1.2 u.2) u.1⟩, fun u v l z => c (.lzM (r := 0) (k.1.2 (k.1.1 (a u).2)) rfl v z (.head _)) l⟩
/-- RESTORE FROM THE SEED ALONE, NO WALK: with no void the name step ends, and one round of Gets leaves no backlog -/
theorem restore {s u pt} (B : (Y).Born bs Ex bd) (R : (Y).Reads bs Ex s u bd pt) (v : Sy.Live bs s) (al : ∀ z, pt z = true) (l : u.b ≤ u.h) :
    (∃ w, (Y).StepN s {} u bd pt w) ∧ ∀ w, (Y).StepN s {} u bd pt w → Ended o P Hs F pg t0 kd au vr bs m ms u.h bd u.b ((Y).stepG s w (w.debts.map (·.2))) := by
  have L := law (o := o) (Hs := Hs) (F := F) (kd := kd) (au := au) (vr := vr) on p0
  refine ⟨(Sy.steps_end (w := {}) (xs := []) L R.box v).1 u bd pt, fun w e => ?_⟩
  have k : (Y).Kept bs Ex True u.h w := .names .nil R.box.paths (fun _ _ => R) e
  obtain ⟨ws, _, _, _, e'⟩ := e
  have t : (∀ y ∈ w.read, y.1 ≤ u.h) ∧ (∀ y ∈ w.debts, y.1 ≤ u.h) ∧ ∀ y ∈ w.none, y.1 ≤ u.h :=
    e' ▸ ⟨forall_mem_singleton.2 (Nat.le_refl _), forall_mem_map.2 fun _ _ => Nat.le_refl _, nofun⟩
  exact ⟨.gets k R.box.paths, t, l, B, fun i a c => .inr fun z => e' ▸ ⟨_, .head _, Nat.le_refl _, Bool.and_eq_true_iff.2 ⟨Sy.inT_iff.2 ⟨a, c⟩, al z⟩⟩,
    fun d md _ => .inl ((Sy.pays L k t R.box v).2 d md (.inl (mem_map_of_mem md)))⟩
/-- THE JOIN: what final says of a body mined below e holds of the cache -/
theorem join {kd' au' vr' dp ps M} {Q : Nat → W → W → Note W → Prop} (h : Ended o P Hs F pg t0 kd au vr bs m ms tr bd e w) (mb : b ∈ bs) (l : b.1 < e)
    (f : Paid o P F (fun k a v n => Gets o P F b.2 k a v n ∧ Q k a v n) kd' au' vr' b.2 dp ps M) :
    Paid o P F (fun k a v n => (k, a, v) = (kd, au, vr) → ∃ g, g.nt = n ∧ .hld b.1 g ∈ (Y).close w.met e) kd' au' vr' b.2 dp ps M :=
  f.imp fun _ _ _ _ ⟨⟨g, u, v⟩, _⟩ z => by cases z; exact ⟨g, v, (sync_exact (b := b) on k0 p0 h).1.2 ⟨l, .inl ⟨b, mb, rfl, u⟩⟩⟩
/-- SEND AND SPENDS, marked or not, whatever is owed: a note that Send may take is the scan's and is not spent below e (at the tip: it is live); a hit on a word is a spend, shown once its debt is paid. -/
theorem spends (lt : Lit o P Hs F pg t0 kd au vr m ms a ch) (h : (Y).Kept (rows ch) Ex True tr w)
    (hd : (∀ y ∈ w.read, y.1 ≤ tr) ∧ (∀ y ∈ w.debts, y.1 ≤ tr) ∧ ∀ y ∈ w.none, y.1 ≤ tr) (le : e ≤ tr) (u : .hld t g ∈ (Y).close w.met e) :
    g ∈ F.found o P kd au vr m (rows ch) (ms.map (·.2)) ∧
    ((Y).clean w e (.hld t g) = true → (∀ c ∈ rows ch, files o P Hs (nk o P au vr g) c = true → e ≤ c.1) ∧ (ch.length ≤ e → a.live o P Hs (nk o P au vr g) = true)) ∧
    ∀ d ∈ w.debts, ∀ f < ch.length, d.2.2 = .inr ((Y).wd (.hld t g) f) → a.live o P Hs (nk o P au vr g) = false ∧ ((Y).paid w d = true → ∃ s, .spt s g ∈ (Y).close w.met d.1) := by
  have L := law (o := o) (Hs := Hs) (F := F) (kd := kd) (au := au) (vr := vr) on p0
  obtain ⟨k1, k2, k3⟩ := lt t g (Sy.close_all L (h.sound L) u (Nat.lt_of_lt_of_le (Sy.close_lt L u) le))
  refine ⟨k1, fun p => ⟨fun c mc v => Sy.clean_spec L h hd p (k2 c mc _ (rows_lt mc) v).1, fun l => Bool.of_not_eq_false fun z => ?_⟩, fun d md f l z =>
    let ⟨c, v, _, s⟩ := Sy.member L h hd k2 md l z; ⟨k3.1 ⟨c, v⟩, fun p => ⟨_, s p u (.head _)⟩⟩⟩
  obtain ⟨c, v⟩ := k3.2 z
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (rows_lt v.1) (Nat.le_trans l (Sy.clean_spec L h hd p v)))
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES, for any keys, payers and finder: Lit -/
theorem bytes_sync {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (F : FL W4) (pg t0 : Nat) {kd} (k0 : kd ≠ 0) (au vr : W4) (m : PS W4) {ms : List (Nat × Nat × Nat × W4 × U)}
    (mm : ∀ y ∈ ms, (y.1, y.2.2) ∈ mintsT ch) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ readC oK P F kd au vr m ms ((FF).N 0).nfC (ch.map (·.1))))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (Lit oK P H0 F pg t0 kd au vr m ms (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, readC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (lit_wit k0 mm h.split.1.toNode.split.1
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.named
#print axioms LedgerRules.ChainCircuits.FL.closure
#print axioms LedgerRules.ChainCircuits.FL.sync_lied
#print axioms LedgerRules.ChainCircuits.FL.sync_exact
#print axioms LedgerRules.ChainCircuits.FL.restore
#print axioms LedgerRules.ChainCircuits.FL.join
#print axioms LedgerRules.ChainCircuits.FL.spends
#print axioms LedgerRules.ChainCircuits.FL.bytes_sync
