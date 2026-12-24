import LedgerRules.SafeBody
/-! One witnessed body: its words, made notes, leaves. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop}
  {D : List (Call W)} {z : WB W}

theorem nf_tag (N : Slot o P Hs) {mk j} (h : N.nfC mk j ⊆ D) : ∃ t, (t = DomainTagNumber.nf ∨ 64 ≤ t ∧ t < 128) ∧ Tag o D t (Hs.Nf (val o) mk j) :=
  let ⟨t, xs, m, e, k⟩ := N.nf_tag mk j; ⟨t, k, xs, h m, e⟩
theorem APk.cmT {k a} (h : APk N D z k a) : Tag o D DomainTagNumber.cm (a.cm o P) := ⟨_, h.pos (.head _), rfl⟩
theorem fst_sub (l : List (W × W)) : l.map (·.1) <+ l.flatMap (fun g => [g.1, g.2]) ∧ l.map (·.2) <+ l.flatMap fun g => [g.1, g.2] := by
  induction l with
  | nil => exact ⟨.slnil, .slnil⟩
  | cons g l ih => exact ⟨(ih.1.cons _).cons_cons _, (ih.2.cons_cons _).cons _⟩
theorem birth_eq (hP : P.Ok) {p : Po W} (l : p.path.length = P.dI + P.dH) :
    (p.b (val o) P).toNat = AppendTrees.idx (p.path.drop P.dI) / P.E := by
  have b := AppendTrees.idx_lt (p.path.drop (P.dI + P.lgE))
  have : 2 ^ (p.path.drop (P.dI + P.lgE)).length ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := hP.d; simp [l]; omega)
  show (UInt64.ofNat (ofBits _)).toNat = _
  rw [ofBits_idx, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ← drop_drop, idx_drop]; rfl
theorem born_of {τ α β : Type} {g : Sig τ α β W} (t : τ → Nat) {L : List τ} (s : L.Pairwise fun y z => t z ≤ t y)
    (h : ∀ y ∈ L, ∀ p ∈ g.sps y, ∃ z ∈ L, t z < t y ∧ ∃ n ∈ g.mks z, g.mcm n = g.scm p ∧ g.mb n = g.sb p ∧ g.mv n = g.sv p) :
    g.Born L := by
  induction L with
  | nil => trivial
  | cons y L ih =>
    refine ⟨fun p hp => ?_, ih s.tail fun x hx p hp => ?_⟩
    · obtain ⟨z, hz, l, n, hn, e⟩ := h y (.head _) p hp
      exact ⟨n, Sig.mem_M.2 ⟨z, (mem_cons.1 hz).resolve_left fun q => by subst q; omega, hn⟩, e⟩
    · obtain ⟨z, hz, l, e⟩ := h x (.tail _ hx) p hp
      have := (pairwise_cons.1 s).1 x hx
      exact ⟨z, (mem_cons.1 hz).resolve_left fun q => by subst q; omega, l, e⟩

variable (o P) in
/-- y is a word of a virtual action or of the bare pair of z -/
def WB.virt (z : WB W) (y : W) : Prop := (∃ a ∈ z.aps o P, a.isV o P = true ∧ (y = a.g.1 ∨ y = a.g.2)) ∨ ∃ g, z.isB o g ∧ (y = g.1 ∨ y = g.2)
theorem isV_on {a : AP W} (v : a.isV o P = true) : P.vt.on = true := by
  cases e : P.vt.on <;> simp_all [AP.isV, Pos.isV]
theorem APk.real {k a} (p : APk N D z k a) (s : a.p.sp = true) : a.isV o P = false := by
  cases v : a.isV o P; rfl; simp [(p.ok.kind v).1] at s
theorem APk.keyed {k a} (p : APk N D z k a) (s : (a.nk o P z.b.x).1 = true) : Shows o Hs (a.nk o P z.b.x).2.1 (z.b.x.toNat, a.g) := by
  simp only [AP.nk] at s; simp [Shows, p.ok.g0, p.ok.g1, Pos.g0, Pos.g1, p.e, s, AP.nk]
theorem BOk.hist0 (h : BOk Au N Sg D z) {k sn} (lt : k < z.c) (hr : (z.vw k).hr = Hs.root o sn) :
    ((z.vw k).keys (val o) P (z.x o P k)).length = P.C ∧ (hin o P (z.x o P k) (z.vw k)).length = P.C ∧
    N.chkC (Hs.root o sn) (.ofNat z.b.x.toNat) (hin o P (z.x o P k) (z.vw k)) (z.vw k).hist ⊆ D ∧
    HistOk o P Hs sn z.b.x.toNat (hin o P (z.x o P k) (z.vw k)) (z.vw k).hist := by
  obtain ⟨v, sh, cs, ee⟩ := h.v k lt
  simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at sh
  simp only [callsV, append_subset] at cs
  exact ⟨by simp [VWit.keys, VPub.on, WB.glen, sh.1.1], by simp [hin, lend_len, VWit.keys, VPub.on, WB.glen, sh.1.1],
    by simpa [← hr, ← ee] using cs.2, sh.2, by simpa [← hr, ← ee] using v.hist⟩
theorem BOk.hist (h : BOk Au N Sg D z) (on : ∀ c, P.off c = false) {k a sn} (p : APk N D z k a) (s : (a.nk o P z.b.x).1 = true) (hr : (z.vw k).hr = Hs.root o sn) :
    a.nk o P z.b.x ∈ hin o P (z.x o P k) (z.vw k) ∧ (hin o P (z.x o P k) (z.vw k)).length = P.C ∧
    N.chkC (Hs.root o sn) (.ofNat z.b.x.toNat) (hin o P (z.x o P k) (z.vw k)) (z.vw k).hist ⊆ D ∧
    HistOk o P Hs sn z.b.x.toNat (hin o P (z.x o P k) (z.vw k)) (z.vw k).hist :=
  ⟨lend_mem on (mem_map.2 ⟨_, p.mem, by simp [AP.nk, p.e]⟩) s fun b => ((h.v k p.lt).1.bd b).2.2.2, (h.hist0 p.lt hr).2⟩
theorem note_cm {a : AP W} (s : a.p.sp = true) : (a.note o P).cm o = a.cm o P := by
  simp [AP.note, Note.cm, AP.cm, Pos.cm, Pos.k, Pos.psi, s]

variable (c : Cx o P D)
include c
theorem APk.spk {k a} (p : APk N D z k a) (s : a.p.sp = true) : a.nk o P z.b.x = (true, a.mkk o P, a.p.b (val o) P) :=
  s ▸ (real_eq c.ok.on (p.real s) a.rho _).2.1
theorem APk.mkT {k a} (p : APk N D z k a) (s : a.p.sp = true) : Tag o D DomainTagNumber.mk (a.mkk o P) :=
  ⟨_, p.pos (by simp [posC, s]), (sp_eq c.ok.on s a.rho).2.2.2⟩
theorem APk.shows {k a} (p : APk N D z k a) (s : a.p.sp = true) : Shows o Hs (a.mkk o P) (z.b.x.toNat, a.g) := by
  have := p.keyed (by rw [p.spk c s]); rwa [p.spk c s] at this
theorem APk.path {k a} (p : APk N D z k a) (s : a.p.sp = true) :
    climbC o DomainTagNumber.nd (a.cm o P) a.p.path ⊆ D ∧ AppendTrees.climb (nd o DomainTagNumber.nd) (a.cm o P) a.p.path = (z.vw k).rt := by
  have e := (real_eq c.ok.on (p.real s) a.rho z.b.x).2.2
  have a1 := p.climb; have a2 := p.ok.path
  rw [← p.rho, p.e, e] at a2; rw [e] at a1; exact ⟨a1, a2 s⟩
theorem APk.out {k a} (p : APk N D z k a) (s : a.out o P = true) : a.g.1 = a.cm o P ∧ a.g.2 = (z.omk o P a).psi ∧
    (DomainTagNumber.pad, [(z.vw k).rho, a.p.x]) ∈ D ∧ a.g.2 = o.H DomainTagNumber.pad [(z.vw k).rho, a.p.x] := by
  simp only [AP.out, AP.isV, Bool.and_eq_true, Bool.not_eq_true'] at s
  obtain ⟨y, _, e⟩ := out_eq (o := o) c.ok.on s.1 (z.vw k).rho
  have m := p.pos (show (DomainTagNumber.pad, [a.rho, a.p.x]) ∈ _ by simp [posC, s.1])
  rw [p.rho] at m
  simp [p.ok.g0, p.ok.g1, Pos.g0, Pos.g1, Pos.key, s.1, s.2, WB.omk, AP.cm, p.rho, e, y, m]
variable (h : BOk Au N Sg D z)
include h
theorem BOk.pair {g} (m : g ∈ z.b.pairs) : (∃ a ∈ z.aps o P, a.g = g) ∨ z.isB o g := by
  rw [← take_append_drop z.b.n.toNat z.b.pairs] at m
  refine (mem_append.1 m).imp (fun m => mem_map.1 (h.aps_pairs c ▸ m)) fun m => ?_
  obtain ⟨i, l, e⟩ := mem_drop_iff_getElem.1 m
  have := h.count.2.2.1; have := z.b.ex_le P
  obtain rfl : i = 0 := by omega
  exact ⟨by omega, by rw [← e, Body.dp, getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl⟩
omit c h in
theorem WB.isB.mem {g} (b : z.isB o g) : g ∈ z.b.pairs.drop z.b.n.toNat := by
  obtain ⟨l, rfl⟩ := b
  refine mem_drop_iff_getElem.2 ⟨0, by omega, ?_⟩
  rw [Body.dp, getD_eq_getElem?_getD, getElem?_eq_getElem l]; rfl
theorem BOk.dkT : (DomainTagNumber.dk, dkIn o P (z.vw (z.c - 1))) ∈ D ∧ z.dk o P = o.H DomainTagNumber.dk (dkIn o P (z.vw (z.c - 1))) ∧
    N.nfC (z.dk o P) z.b.x ⊆ D ∧ N.nfC (z.dk o P) (z.b.x + 1) ⊆ D := by
  obtain ⟨_, _, cs, ee⟩ := h.v (z.c - 1) (by have := (h.cells c).1; omega)
  simp only [callsV, append_subset] at cs
  have := cs.1.1.1.1.2; simp only [dkC, cons_subset, append_subset, ee] at this
  exact ⟨this.1, dk_eq c.ok.on _, this.2⟩
/-- the extra pair shows the bare key -/
theorem BOk.bare {g} (b : z.isB o g) : Shows o Hs (z.dk o P) (z.b.x.toNat, g) := by
  obtain ⟨v, _, _, ee⟩ := h.v (z.c - 1) (by have := (h.cells c).1; omega)
  have e : z.c - 1 + 1 = z.b.As.length := by have := (h.cells c).1; unfold WB.c at *; omega
  have := v.d (by simp [WB.x, Body.vpub, e, b.1])
  simp only [WB.x, Body.vpub, e, beq_self_eq_true, ite_true, ee] at this
  simpa [Shows, b.2, WB.dk] using this
theorem BOk.wordB {g} (b : z.isB o g) {y} (e : y = g.1 ∨ y = g.2) : ∃ j, N.nfC (z.dk o P) j ⊆ D ∧ y = Hs.Nf (val o) (z.dk o P) j :=
  e.elim (fun e => ⟨_, (h.dkT c).2.2.1, by simpa [e] using (h.bare c b).1⟩) fun e => ⟨_, (h.dkT c).2.2.2, by simpa [e] using (h.bare c b).2⟩
theorem BOk.dkV : VT o D (z.dk o P) := ⟨_, by decide, _, (h.dkT c).1, (h.dkT c).2.1⟩
/-- a bare ground is shown, is dated at or before the index, and has a history place -/
theorem BOk.ds {u} (m : u ∈ z.ds o P) : u = z.dk o P ∧ z.isB o (z.b.dp o) ∧ (z.vw (z.c - 1)).db ≤ z.b.x ∧ (z.vw (z.c - 1)).bd = true := by
  unfold WB.ds at m; split at m
  · next b =>
    obtain ⟨v, _, _, ee⟩ := h.v (z.c - 1) (by have := (h.cells c).1; omega)
    obtain ⟨d, l, _⟩ := v.bd b
    simp only [WB.x, Body.vpub, Bool.and_eq_true, decide_eq_true_eq] at d
    exact ⟨mem_singleton.1 m, ⟨d.2, rfl⟩, ee ▸ l, b⟩
  · cases m
theorem BOk.AT {k} (hk : k < z.c) : Tag o D DomainTagNumber.A (z.A o k) := ⟨_, (h.lkC hk).2.1 (.tail _ (.head _)), (h.lkC hk).2.2⟩
theorem BOk.made {n} (m : n ∈ z.mks o P) : cmC o n.k n.psi n.v ∈ D ∧ n.b = z.t / P.E ∧ n.v ≤ P.MAX ∧ n.cm o ∈ z.b.leaves ∧
    ∃ k < z.c, n.psi = z.A o k ∨ ∃ s, (DomainTagNumber.pad, [(z.vw k).rho, s]) ∈ D ∧ n.psi = o.H DomainTagNumber.pad [(z.vw k).rho, s] := by
  rcases mem_append.1 m with m | m
  · obtain ⟨a, ma, rfl⟩ := mem_map.1 m
    obtain ⟨m, s⟩ := mem_filter.1 ma
    obtain ⟨k, _, p⟩ := h.ap m
    obtain ⟨e0, e1, e2, e3⟩ := p.out c s
    exact ⟨p.pos (.head _), rfl, p.ok.rng, mem_append_left _ (mem_map.2 ⟨a.g, h.memP c m, e0⟩),
      k, p.lt, .inr ⟨_, e2, e1 ▸ e3⟩⟩
  · cases mem_singleton.1 m
    obtain ⟨e, m, f1, f2, f3⟩ := h.chg c
    refine ⟨m, rfl, ?_, by simp [Body.leaves, e], z.c - 1, by have := (h.cells c).1; omega, .inl rfl⟩
    have := z.b.fee.toNat_lt; have := P.MAX.toNat_lt
    simp only [WB.chg, UInt64.le_iff_toNat_le, UInt64.toNat_sub] at *; omega
/-- each word of an action is a nullifier of its note, its commitment, its pad, or a word of the virtual slot -/
theorem BOk.word {a} (m : a ∈ z.aps o P) {y} (e : y = a.g.1 ∨ y = a.g.2) :
    (a ∈ z.sps o P ∧ Tag o D DomainTagNumber.mk (a.mkk o P) ∧ ∃ j, N.nfC (a.mkk o P) j ⊆ D ∧ y = Hs.Nf (val o) (a.mkk o P) j) ∨
    (z.omk o P a ∈ z.mks o P ∧ (y = (z.omk o P a).cm o ∧ Tag o D DomainTagNumber.cm y ∨ y = (z.omk o P a).psi ∧ Tag o D DomainTagNumber.pad y)) ∨
    (z.virt o P y ∧ (VT o D y ∨ ∃ k j, VT o D k ∧ N.nfC k j ⊆ D ∧ y = Hs.Nf (val o) k j)) := by
  obtain ⟨k, _, p⟩ := h.ap m
  have ky : (a.nk o P z.b.x).1 = true → ∃ j, N.nfC (a.nk o P z.b.x).2.1 j ⊆ D ∧ y = Hs.Nf (val o) (a.nk o P z.b.x).2.1 j := fun s =>
    e.elim (fun e => ⟨_, p.nf.1, by simpa [e] using (p.keyed s).1⟩) fun e => ⟨_, p.nf.2, by simpa [e] using (p.keyed s).2⟩
  cases s : a.p.sp with
  | true => rw [p.spk c s] at ky; exact .inl ⟨mem_filter.2 ⟨m, s⟩, p.mkT c s, ky rfl⟩
  | false => cases v : a.isV o P with
    | false =>
      have u : a.out o P = true := by simp [AP.out, s, v]
      obtain ⟨e0, e1, e2, e3⟩ := p.out c u
      exact .inr (.inl ⟨mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨m, u⟩)),
        e.imp (fun (e : y = _) => ⟨e.trans e0, by rw [e, e0]; exact p.cmT⟩) fun e => ⟨e.trans e1, _, e2, e.trans e3⟩⟩)
    | true =>
      refine .inr (.inr ⟨.inl ⟨a, m, v, e⟩, ?_⟩)
      have g := N.vg (isV_on v) a.p.o z.b.x a.p.row
      have g0 := p.ok.g0; have g1 := p.ok.g1
      simp only [AP.isV] at v
      simp only [AP.nk, Pos.g0, Pos.g1, Pos.key, p.e, s, v, vsel, vor, vand, Bool.false_or, Bool.true_and, ite_true] at ky g0 g1
      split at g
      · next q => obtain ⟨j, ky⟩ := ky q; exact .inr ⟨_, j, g.mono (p.virt v).2, ky⟩
      · next q =>
        simp only [q, Bool.false_eq_true, ite_false] at g0 g1
        exact .inl (e.elim (fun e => by rw [e, g0]; exact g.1.mono (p.virt v).2) fun e => by rw [e, g1]; exact g.2.mono (p.virt v).2)
/-- the same for every shown pair -/
theorem BOk.wordP {g} (m : g ∈ z.b.pairs) {y} (e : y = g.1 ∨ y = g.2) :
    (∃ a, a.g = g ∧ a ∈ z.sps o P ∧ Tag o D DomainTagNumber.mk (a.mkk o P) ∧ ∃ j, N.nfC (a.mkk o P) j ⊆ D ∧ y = Hs.Nf (val o) (a.mkk o P) j) ∨
    (∃ n, n ∈ z.mks o P ∧ (y = n.cm o ∧ Tag o D DomainTagNumber.cm y ∨ y = n.psi ∧ Tag o D DomainTagNumber.pad y)) ∨
    (z.virt o P y ∧ (VT o D y ∨ ∃ k j, VT o D k ∧ N.nfC k j ⊆ D ∧ y = Hs.Nf (val o) k j)) := by
  rcases h.pair c m with ⟨a, ma, rfl⟩ | b
  · exact (h.word c ma e).imp (fun w => ⟨a, rfl, w⟩) (Or.imp_left fun w => ⟨_, w⟩)
  · obtain ⟨j, w⟩ := h.wordB c b e; exact .inr (.inr ⟨.inr ⟨g, b, e⟩, .inr ⟨_, j, h.dkV c, w⟩⟩)
theorem BOk.word_nz {g} (m : g ∈ z.b.pairs) {y} (e : y = g.1 ∨ y = g.2) : y ≠ zero o := by
  rcases h.wordP c m e with ⟨_, _, _, _, j, q, e⟩ | ⟨_, _, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, ⟨_, _, t⟩ | ⟨_, j, _, q, e⟩⟩
  all_goals first | exact c.nz t | (obtain ⟨_, _, t⟩ := nf_tag N q; exact e ▸ c.nz t)
/-- a leaf that is a commitment is a made note -/
theorem BOk.leaf {y} (m : y ∈ z.b.leaves) (t : Tag o D DomainTagNumber.cm y) : ∃ n ∈ z.mks o P, n.cm o = y := by
  simp only [Body.leaves, mem_append, mem_map, mem_cons, not_mem_nil, or_false] at m
  rcases m with ⟨g, mg, rfl⟩ | rfl
  · rcases h.wordP c mg (.inl rfl) with ⟨_, _, _, _, j, q, e⟩ | ⟨_, s, ⟨e, _⟩ | ⟨_, u⟩⟩ | ⟨_, u | ⟨_, j, _, q, e⟩⟩
    · obtain ⟨_, r, u⟩ := nf_tag N q; cases c.tag t (e ▸ u); exact absurd r (by decide)
    · exact ⟨_, s, e.symm⟩
    · cases c.tag t u
    · exact absurd (c.vt t u) (by decide)
    · obtain ⟨_, r, u⟩ := nf_tag N q; cases c.tag t (e ▸ u); exact absurd r (by decide)
  · exact ⟨_, by simp [WB.mks], (h.chg c).1.symm⟩
theorem BOk.words : (z.mks o P).map (·.cm o) = (z.outs o P).map (·.g.1) ++ [z.b.cmF] ∧
    (z.mks o P).map (·.psi) = (z.outs o P).map (·.g.2) ++ [z.A o (z.c - 1)] := by
  have : ∀ a ∈ z.outs o P, (z.omk o P a).cm o = a.g.1 ∧ (z.omk o P a).psi = a.g.2 := fun a m =>
    let ⟨m, s⟩ := mem_filter.1 m; let ⟨_, _, p⟩ := h.ap m; let e := p.out c s; ⟨e.1.symm, e.2.1.symm⟩
  simp only [WB.mks, map_append, map_map, map_cons, map_nil, (h.chg c).1]
  exact ⟨congrArg (· ++ _) (map_congr_left fun a m => (this a m).1), congrArg (· ++ _) (map_congr_left fun a m => (this a m).2)⟩
theorem BOk.loc : ((z.mks o P).map (·.cm o)).Nodup ∧ ((z.mks o P).map (·.psi)).Nodup := by
  obtain ⟨n0, n1⟩ := nodup_cons.1 h.nodup
  have s : ∀ f : W × W → W, (z.outs o P).map (fun a => f a.g) <+ z.b.pairs.map f := fun f => by
    refine .trans ?_ ((h.aps_sub c).map f); rw [map_map]; exact filter_sublist.map _
  have s1 := (s _).trans (fst_sub z.b.pairs).1
  rw [(h.words c).1, (h.words c).2]
  refine ⟨nodup_append.2 ⟨n1.sublist s1, by simp, fun a m b q e => n0 (mem_singleton.1 q ▸ e ▸ s1.subset m)⟩,
    nodup_append.2 ⟨n1.sublist ((s _).trans (fst_sub z.b.pairs).2), by simp, fun y m b q e => ?_⟩⟩
  obtain ⟨a, ma, rfl⟩ := mem_map.1 m
  obtain ⟨mb, s⟩ := mem_filter.1 ma
  obtain ⟨k, _, p⟩ := h.ap mb
  obtain ⟨_, _, e2, e3⟩ := p.out c s
  cases c.tag ⟨_, e2, e3⟩ (e ▸ mem_singleton.1 q ▸ h.AT c (by have := (h.cells c).1; omega))
theorem BOk.us {u} (m : u ∈ z.us o) : z.b.coin ≠ 0 ∧ (DomainTagNumber.u, [o.num z.b.coin]) ∈ D ∧ u = o.H DomainTagNumber.u [o.num z.b.coin] := by
  unfold WB.us at m; split at m
  · cases m
  · next e => exact ⟨e, h.hd (by simp [hdC, e]), by simpa [Hd.u, e] using m⟩
theorem BOk.ug {u} (m : u ∈ z.ug o P) : ∃ t, Tag o D t u ∧ (t = DomainTagNumber.u ∧ u ∈ z.us o ∨ t = DomainTagNumber.dk ∧ u ∈ z.ds o P) :=
  (mem_append.1 m).elim (fun m => ⟨_, ⟨_, (h.us c m).2⟩, .inl ⟨rfl, m⟩⟩)
    fun m => ⟨_, ⟨_, (h.dkT c).1, (h.ds c m).1.trans (h.dkT c).2.1⟩, .inr ⟨rfl, m⟩⟩
end LedgerRules.Safe
