import SeedRecovery.RootBindsBodies
import LedgerRules.HeaderBinding
/-! Completeness: on a valid chain the true climb passes and names the block, on both ledgers; honest base words open; the floor rule's rows exist on the txid tree. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
theorem tree_climb (t) {x : W} {l} (m : x ∈ l) : ∃ p, (val o).climb t x p = tree o t l :=
  let ⟨_, e⟩ := getElem?_of_mem m; ⟨_, (HeaderBytes.tree_path o t e).2.2⟩
theorem chunk_mem {α} {C n} {l : List α} (h : l.length ≤ n * C) {a} (m : a ∈ l) : ∃ x ∈ chunks C n l, a ∈ x :=
  mem_flatten.1 (by rwa [chunks_flat, take_of_length_le h])
/-- the unit of block t has ended below h -/
theorem IX.live {lv vs ZB M u ix ln bk} (I : IX F Sg D lv vs ZB M u ix ln bk) (c : Cx o P D) (off) {t i b x y h} (a : At (chOf ZB) t i b) (mx : x ∈ fsts b) (my : y ∈ fsts b)
    (l1 : (t / u + 1) * u ≤ h) (l2 : (t / u + 1) * u ≤ lv.length) : ∃ g, showsX o P off u g (rtOf o P lv h) x y = some t := by
  obtain ⟨z, az, rfl, rfl⟩ := I.lay.at a; have hz := (I.ok.body z az.mem).1
  have cov : z.b.pairs.length ≤ z.b.As.length * (F.at' z.t).C := hz.count.2.2.1 ▸ (hz.cells (cx c _)).2.1
  have cell : ∀ {x}, x ∈ fsts z.b → ∃ k : List (W × W) × Path W Bool, x ∈ k.1.map (·.1) ∧ Cl.rt o k = tree o DomainTagNumber.wt (z.b.cellW o (F.at' z.t)) := fun m => by
    obtain ⟨g, mg, rfl⟩ := mem_map.1 m; obtain ⟨k, mk, q⟩ := chunk_mem cov mg
    obtain ⟨p, e⟩ := tree_climb (o := o) DomainTagNumber.wt (show cellW o k ∈ z.b.cellW o (F.at' z.t) from mem_map_of_mem mk)
    exact ⟨(k, p), mem_map_of_mem q, e⟩
  obtain ⟨c1, x1, r1⟩ := cell mx; obtain ⟨c2, x2, r2⟩ := cell my
  obtain ⟨l, el, ei⟩ := a
  rw [← I.bs, getElem?_map, Option.map_eq_some_iff] at el; obtain ⟨B, eB, rfl⟩ := el
  rw [getElem?_map, Option.map_eq_some_iff] at ei; obtain ⟨w, ew, wb⟩ := ei
  have u0 := I.u0; have dm := Nat.div_add_mod z.t u; have ml := Nat.mod_lt z.t u0
  obtain ⟨e, ee⟩ : ∃ e, (z.t / u + 1) * u = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) u0)).symm⟩
  have em : (e + 1) % u = 0 := ee ▸ Nat.mul_mod_left ..
  have et : e + 1 - u + z.t % u = z.t := by rw [Nat.add_mul, Nat.mul_comm] at ee; omega
  have ue : u ≤ e + 1 := by rw [Nat.add_mul] at ee; omega
  have le : e < lv.length := by omega
  obtain ⟨j, lj, ej⟩ := getElem_of_mem (I.ok.hasX e _ (getElem?_eq_getElem le) (show lxOf o (ix e) (ln e) (unitHs o F.at' u bk e) ∈ _ by simp [exX, em]))
  have gd : (lv.take h).getD e [] = lv[e] := by simp [getD_eq_getElem?_getD, show e < h by omega, le]
  have cH : e < 2 ^ P.dH := Nat.lt_trans le I.ok.room.1
  have cI : j < 2 ^ P.dI := Nat.lt_of_lt_of_le lj (I.ok.room.2 _ (getElem_mem le))
  have cl := AppendTrees.climb_path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take h) e j (by simp; omega) (gd ▸ lj) cH cI
  rw [gd, getD_eq_getElem?_getD, getElem?_eq_getElem lj, ej, Option.getD_some] at cl
  obtain ⟨s1, s2, s3⟩ := I.size B (mem_of_getElem? eB)
  have bh := HeaderBytes.blkHas_path (o := o) (ms := B.ms) (nl := B.nl) (show (B.ws o (F.at' z.t))[i]? = some _ by rw [Bk.ws, getElem?_map, ew]; rfl)
  have hk : (unitHs o F.at' u bk e)[z.t % u]? = some (B.head o (F.at' z.t)) := by
    simp only [unitHs, heads, getElem?_drop, getElem?_take, getElem?_map, getElem?_zipIdx, et, eB, show z.t < e + 1 by omega]; simp
  refine ⟨⟨c1, c2, [(val o).n2 z.b.x z.b.fee, z.b.cmF, w.2, z.b.m o (F.at' z.t)], .ofNat B.bs.length, .ofNat B.ms.length, .ofNat B.nl,
    blkPath o (B.ws o (F.at' z.t)) B.ms i, ix e, ln e, unitHs o F.at' u bk e, z.t % u, AppendTrees.path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take h) e j⟩, ?_⟩
  dsimp only at bh; rw [wb, show (B.ws o (F.at' z.t)).length = B.bs.length from length_map ..] at bh
  simp only [showsX, hk, r1, r2, climb_val, cl, ofBits_idx, UInt64.toNat_ofNat', Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt s3, Option.any_some]
  rw [ite_eq_left]
  · rw [AppendTrees.path2, drop_left' (AppendTrees.path_length ..), AppendTrees.idx_path _ _ _ _ _ cH]; congr 1; omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem, beq_iff_eq]
    exact ⟨⟨⟨⟨.inr x1, .inr x2⟩, .inr trivial⟩, .inr bh⟩, .inr ⟨by simp [AppendTrees.path2], rfl⟩⟩
/-- on the txid tree: any block below h -/
theorem liveT' {dB} {bs : List (List (TxidNoteTree.Mem W))} {t h m l b x y} (e : bs[t]? = some m) (lt : t < h) (cH : t < 2 ^ P.dH) (cap : m.length ≤ 2 ^ dB) (ms : .stamp l ∈ m) (mb : b ∈ l)
    (mx : x ∈ fsts b) (my : y ∈ fsts b) (nx : x ≠ zero o) (ny : y ≠ zero o) : ∃ g, showsT o P dB g (rtT o P dB bs h) x y = some t := by
  have cell : ∀ {x}, x ∈ fsts b → ∃ k : List W × Path W Bool, x ∈ k.1 ∧ ClT.rt o k = TxidNoteTree.side o (fsts b) := fun m => by
    obtain ⟨k, mk, q⟩ := chunk_mem (C := 4) (n := ((fsts b).length + 3) / 4) (by omega) m
    obtain ⟨p, e⟩ := tree_climb (o := o) DomainTagNumber.wt (show o.H DomainTagNumber.wc (TxidNoteTree.padSplit o k) ∈ (TxidNoteTree.quads o (fsts b)).map (o.H DomainTagNumber.wc) from mem_map_of_mem (mem_map_of_mem mk))
    exact ⟨(_, p), mem_append_left _ q, e⟩
  obtain ⟨c1, x1, r1⟩ := cell mx; obtain ⟨c2, x2, r2⟩ := cell my
  obtain ⟨p2, e2⟩ := tree_climb (o := o) DomainTagNumber.wb (show TxidNoteTree.wid o P b ∈ (TxidNoteTree.Mem.stamp l).ids o P from mem_map_of_mem mb)
  obtain ⟨j, ej⟩ := getElem?_of_mem ms
  obtain ⟨a1, _, a3⟩ := HeaderBytes.root_path o DomainTagNumber.nd dB (m.map (TxidNoteTree.Mem.word o P)) j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 ej).1 cap) (by rw [getElem?_map, ej]; rfl)
  obtain ⟨b1, b2, b3⟩ := HeaderBytes.root_path o DomainTagNumber.nd P.dH ((bs.take h).map (TxidNoteTree.blkR o P dB)) t cH (by rw [getElem?_map, getElem?_take_of_lt lt, e]; rfl)
  refine ⟨⟨c1, c2, (val o).n2 b.x b.fee, b.cmF, zero o, b.m o P, TxidNoteTree.side o (b.pairs.map (·.2)), p2, _ ++ _⟩, (ite_eq_left ?_).trans (by rw [drop_left' a1, b2])⟩
  simp only [Bool.and_eq_true, contains_iff_mem, beq_iff_eq, bne_iff_ne, ClT.mem, ClT.wIn, r1, r2, length_append, a1, b1, climb_app]
  exact ⟨⟨⟨⟨⟨⟨nx, ny⟩, x1⟩, x2⟩, trivial⟩, trivial⟩, (congrArg ((val o).climb DomainTagNumber.nd · _) ((congrArg ((val o).climb DomainTagNumber.nd · _) e2).trans a3)).trans b3⟩
/-- the premise full of thin_live: leaf chain, h on the grid -/
theorem IX.full {lv vs ZB M u ix ln bk} (I : IX F Sg D lv vs ZB M u ix ln bk) (c : Cx o P D) (off) {h} (g : h % u = 0) (l : h ≤ lv.length) :
    ∀ t < h, ∀ i b x y, At (chOf ZB) t i b → x ∈ fsts b → y ∈ fsts b → ∃ g, showsX o P off u g (rtOf o P lv h) x y = some t := fun t lt _ _ _ _ a x y => by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero g
  have : (t / u + 1) * u ≤ u * k := Nat.mul_comm u k ▸ Nat.mul_le_mul_right u (Nat.div_lt_of_lt_mul lt)
  exact I.live c off a x y this (by omega)
/-- on the txid tree, any h -/
theorem TX.full {dB vs ZB M j2 ch as s} (I : TX F Sg D dB (bsOf o ch) vs ZB M) (e : chOf ZB = blocks ch) (c : Cx o P D) (n : ChainF F dB j2 ch as s) (h) :
    ∀ t < h, ∀ i b x y, At (blocks ch) t i b → x ∈ fsts b → y ∈ fsts b → ∃ g, showsT o P dB g (rtT o P dB (bsOf o ch) h) x y = some t := fun t lt _ b _ _ a x y => by
  have nz : ∀ {x}, x ∈ fsts b → x ≠ zero o := fun m => by
    obtain ⟨z, az, rfl, _⟩ := I.lay.at (e ▸ a); obtain ⟨R, G, H⟩ := I.ok.shadow c.nc
    have h := (H.body _ (mem_map_of_mem az.mem)).1
    obtain ⟨g, mg, rfl⟩ := mem_map.1 m; obtain ⟨w, mw, rfl⟩ := h.pair (cx c _) mg; exact h.word_nz (cx c _) mw (.inl rfl)
  obtain ⟨l, el, ei⟩ := a
  rw [← blocks_T (o := o), getElem?_map, Option.map_eq_some_iff] at el; obtain ⟨m, em, rfl⟩ := el
  obtain ⟨w, mw, mb⟩ := mem_flatMap.1 (mem_of_getElem? ei)
  cases w with
  | mints => cases mb
  | stamp => exact liveT' em lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 em).1 I.ok.len) (caps_F n _ (mem_of_getElem? em)) mw mb x y (nz x) (nz y)
/-- the premises of bal_accept, on the node's archive, which is ArchOk (so the theorems on ArchOk apply with lx in the tree) -/
theorem arch_X {ex ch s} (h : ChainS o P Hs F.sch (mbX o ex ch) s) : let a := archS o P Hs F.sch (mbX o ex ch)
    (∀ t i b, At (blocks ch) t i b → ∃ l ∈ a.leaves, b.leaves ⊆ l) ∧ (∀ v ∈ a.views, ∀ g ∈ v.pairs, ∃ t i b, At (blocks ch) t i b ∧ g.1 = b.x.toNat ∧ g.2 ∈ b.pairs) ∧
    ∀ Q G, ArchOk o (P.re Q) (Hs.re G) a := by
  have e : (mbX o ex ch).map (·.1) = ch.map (·.1) := by clear h; induction ch <;> simp_all [mbX]
  simp only [h.arch.2.1, h.arch.2.2]
  refine ⟨fun t i b ⟨l, a, k⟩ => ?_, fun v m g k => ?_, archS_ok F.sch_ok _⟩
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 (mem_of_getElem? a); obtain ⟨y, my, rfl⟩ := mem_map.1 (mem_of_getElem? k)
    obtain ⟨w, mw, q⟩ := mem_map.1 (show x.1 ∈ (mbX o ex ch).map (·.1) by rw [e]; exact mem_map_of_mem (mem_reverse.1 mx))
    exact ⟨_, mem_map_of_mem (mem_reverse.2 mw), fun _ z => mem_append_left _ (mem_flatMap.2 ⟨y, q ▸ my, z⟩)⟩
  · obtain ⟨w, mw, rfl⟩ := mem_map.1 m; obtain ⟨y, my, k⟩ := mem_flatMap.1 k; obtain ⟨p, mp, rfl⟩ := mem_map.1 k
    obtain ⟨x, mx, q⟩ := mem_map.1 (show w.1 ∈ ch.map (·.1) by rw [← e]; exact mem_map_of_mem (mem_reverse.1 mw))
    obtain ⟨t, a⟩ := getElem?_of_mem (show x.1.flatten.map (·.1) ∈ blocks ch from mem_map_of_mem (mem_reverse.2 mx))
    obtain ⟨i, b⟩ := getElem?_of_mem (show y.1 ∈ x.1.flatten.map (·.1) from mem_map_of_mem (q ▸ my))
    exact ⟨t, i, _, ⟨_, a, b⟩, rfl, mp⟩
/-- the root of a nonempty prefix is not 0 -/
theorem root_nz (c : Cx o P D) {xs : List W} (k : treeC o (zero o) DomainTagNumber.nd P.dH xs ⊆ D) (ne : xs ≠ []) : AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dH xs ≠ zero o := fun e => by
  have := c.ok.d; have := c.ok.lg
  have := (c.nc.grid (p := []) (xs := []) (nil_subset _) (nil_subset _) P.dH (by simp [treeC, ndC, tcalls_nil]) (by simpa using k) (AppendTrees.root_nil ..).symm
    (by rw [length_nil, Nat.zero_add]; exact e.symm) 0 (Nat.two_pow_pos _) (length_pos_iff.2 ne)).2 (by simp; omega)
  cases this
theorem IX.rt_nz {lv vs ZB M u ix ln bk} (I : IX F Sg D lv vs ZB M u ix ln bk) (c : Cx o P D) {h} (h0 : 0 < h) (ne : lv ≠ []) : rtOf o P lv h ≠ zero o :=
  root_nz c (append_subset.1 (I.ok.tree h)).2 (by simp [ne]; omega)
theorem opnF_live {q : SReq W} {R s g} (nz : R ≠ zero o) (e : ∀ x ∈ q.cells, x.rho = o.H DomainTagNumber.r [o.H DomainTagNumber.fl [s, R], g]) : opnF o (q.cells.map fun _ => (s, g)) q R = true := by
  simp only [opnF, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, all_eq_true, length_map]
  exact ⟨⟨nz, trivial⟩, fun y m => by obtain ⟨_, _, a⟩ := mem_map.1 (of_mem_zip m).2; rw [← a]; exact e _ (of_mem_zip m).1⟩
/-- floor rows over ANY block roots xs (so on the txid tree too; on the leaf chain this is floor_complete) -/
theorem rows_live (on : ∀ c, P.off c = false) {g k} (gd : g ≤ P.dH) {xs : List W} (k0 : 0 < k) (a : k * 2 ^ g ≤ xs.length) (b : k ≤ 2 ^ (P.dH - g)) {x w s}
    (rt : w.rt = root o DomainTagNumber.nd P.dH xs) (e : w.tr = o.H DomainTagNumber.fl [s, root o DomainTagNumber.nd P.dH (xs.take (k * 2 ^ g))]) :
    ∃ r : FRow W Bool, r.p.length + g = P.dH ∧ P.ok (flr (val o) x w r) = true := by
  simp only [Par.ok, flr, FRow.X, on, all_cons, all_nil, Chk.ok, vand, vsel, climb_val, rt, e, root_eq]
  obtain ⟨y, p, l, u, v⟩ := flr_path (o := o) (t := DomainTagNumber.nd) g _ k k0 b xs a
  rw [Nat.sub_add_cancel gd] at u v
  exact ⟨⟨s, y, true, p⟩, by simp; omega, by erw [← u, ← v]; simp; exact .inr rfl⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.arch_X
#print axioms LedgerRules.Safe.SeedWalletLaws.IX.full
#print axioms LedgerRules.Safe.SeedWalletLaws.TX.full
#print axioms LedgerRules.Safe.SeedWalletLaws.rows_live
