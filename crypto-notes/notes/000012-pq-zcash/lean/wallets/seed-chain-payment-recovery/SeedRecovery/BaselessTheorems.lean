import SeedRecovery.SpendableBalance
import SeedRecovery.BaselessWallet
/-! The finding theorems for the wallet without the ledger property Base, on Facts alone; the obeyed host rule is a predicate Ob with the duty Under. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {D : List (Call W)}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)}
  {au vr au' vr' z : W} {q : SReq W} {ys : List (Option (Pay0 W))} {ls : List (Line W)} {t i j : Nat} {b : Body W} {a : Line W} {x : Cr W}
abbrev st (ch : List (List (Body W))) := ch.map (·.map strip)
theorem At.st (h : At ch t i b) : At (st ch) t i (strip b) := let ⟨l, a, e⟩ := h; ⟨l.map strip, by simp [a], by simp [e]⟩
theorem At.un (h : At (ch.map (·.map strip)) t i b) : ∃ y, At ch t i y ∧ b = strip y := by
  obtain ⟨l, a, e⟩ := h; simp only [getElem?_map, Option.map_eq_some_iff] at a; obtain ⟨l, a, rfl⟩ := a
  simp only [getElem?_map, Option.map_eq_some_iff] at e; obtain ⟨y, e, rfl⟩ := e; exact ⟨y, ⟨l, a, e⟩, rfl⟩
theorem Rec0_take {h} : X.Rec0 o P Hs au vr (ch.take h) = X.Rec o P Hs au vr ((st ch).take h) := by rw [Rec0, map_take]
theorem Rec0_mono {a b} (h : a <+: b) : X.Rec0 o P Hs au vr a <+: X.Rec0 o P Hs au vr b := Rec_mono (h.map _)
variable (o P Hs D nfC ch ins) in
structure FZ : Prop where
  len : ∀ {t i b}, At ch t i b → b.pairs.length = b.n.toNat ∧ b.leaves.Nodup
  burn : ∀ {t i b t' i' b' k n e}, At ch t i b → At ch t' i' b' → openC o k n ⊆ D → n.pk = k.pk o P → n.cm o ∈ b'.leaves →
    nfC (k.mkk o P n) e ⊆ D → Hs.Nf (val o) (k.mkk o P n) e ∈ fsts b → n ∈ ins t i
  once : ∀ {t i b t' i' b' n}, At ch t i b → At ch t' i' b' → noteC o n ⊆ D → n.cm o ∈ b.leaves → n.cm o ∈ b'.leaves → t = t' ∧ i = i'
theorem Facts.fz (F : Facts o P Hs D Sg nfC ch ins) : FZ o P Hs D nfC (st ch) ins :=
  ⟨fun a => by obtain ⟨_, u, rfl⟩ := a.un; exact (F.len u :), fun a b => by obtain ⟨_, u, rfl⟩ := a.un; obtain ⟨_, v, rfl⟩ := b.un; exact fun a b c d e => F.burn u v a b c d e,
   fun a b => by obtain ⟨_, u, rfl⟩ := a.un; obtain ⟨_, v, rfl⟩ := b.un; exact fun a b c => F.once u v a b c⟩
variable (o X) in
def payC0 (vr : W) (n : Note W) (y : Pay0 W) : List (Call W) := (tfp, [X.par, y.s.pk, X.hr o y.s]) :: (thr, X.hrIn y.s) ::
  lnkC o X y.s.pk (X.fp o y.s.pk (X.hr o y.s)) (X.ch0 o vr y.s y.sg) n.psi n.v (X.ht o y.text)
variable (o P X D) in
structure Press0 (au vr : W) (q : SReq W) (z : W) (ys : List (Option (Pay0 W))) (ls : List (Line W)) : Prop where
  run : DRun o D au q
  chk : X.check0 o P au vr q z ys = some ls
  calls : ((q.cells.zip ys).flatMap fun a => a.2.toList.flatMap fun y => (outsOfCell a.1).flatMap (payC0 o X vr · y)) ⊆ D
variable (o P X D Sg) in
def HPress (au vr : W) : Prop := ∀ m, Sg (au, m) → ∃ q z ys ls, Press0 o P X D au vr q z ys ls ∧ q.tau = none ∧ q.msg o P = m
variable (o P X D ch) in
structure Mn0 (au vr : W) (q : SReq W) (z : W) (ys : List (Option (Pay0 W))) (ls : List (Line W)) (t i : Nat) (b : Body W) : Prop where
  pr : Press0 o P X D au vr q z ys ls
  at' : At ch t i b
  id : q.hd.m o P = b.m o P
variable (o X D) in
structure Ln0 (vr : W) (ρ : Rw W) (sw : W) (a : Line W) (y : Pay0 W) : Prop where
  face : y.s.pk = a.nt.pk ∧ X.hr o y.s = a.hr ∧ X.ch0 o vr y.s y.sg = a.ch ∧ y.text = a.text ∧ y.lab.isSome = a.fat
  nt : a.nt = X.note o a.nt.pk (lfp o X a) a.ch a.nt.psi a.nt.v (X.ht o a.text) ∧ a.nt.pk ≠ zero o
  len : y.s.es.length = X.V ∧ y.s.ts.length = X.V ∧ ∀ k, y.lab = some k → k < X.V
  e : ρ.e = X.payE0 o vr (X.w o ρ) ρ.A a.nt y
  sw : sw = X.xor y.sg (X.sgP o vr ρ.A)
  calls : (tfp, [X.par, a.nt.pk, a.hr]) ∈ D ∧ (thr, X.hrIn y.s) ∈ D ∧ lnkC o X a.nt.pk (lfp o X a) a.ch a.nt.psi a.nt.v (X.ht o a.text) ⊆ D
  opn : (a.nt, a.text) ∈ ρ.prs.filterMap (X.opn o a.nt.pk (lfp o X a) a.ch ρ.e.box)
variable (o P X D) in
/-- what a mined press gives -/
structure Got0 (au vr : W) (q : SReq W) (z : W) (ls : List (Line W)) (t i : Nat) (b : Body W) : Prop where
  hd : q.hd = b.toHd
  lo : q.lo = 0
  len : q.cells.length = b.As.length
  shp : Shp o X (strip b)
  fee : ∃ n, q.chg o P = some n ∧ n = X.feeN o P au vr z n.psi n.v ∧ X.seg o b.As.length (strip b).memo 4 = X.rcd o (X.chg o vr) n.psi [putV o n.v, z]
  oOk : ∀ r < b.As.length, X.oOk o vr (X.row o t i (strip b) r) = true
  line : ∀ a ∈ ls, a.r < b.As.length ∧ ∃ y, Ln0 o X D vr (X.row o t i (strip b) a.r) (sgW o b.toHd a.r) a y
  lined : ∀ n ∈ q.acts false, isVoid o n = false → ∃ a ∈ ls, a.nt = n
variable (o P X D ch) in
/-- Decaps errs on the ciphertext of a pressed fat line, mined at or below t, that opened a's link -/
def ErrsOpen0 (au vr vr' : W) (j : Nat) (a : Line W) (t : Nat) : Prop := ∃ t' ≤ t, ∃ q z ys ls i b, Mn0 o P X D ch au vr q z ys ls t' i b ∧ ∃ a' ∈ ls, a'.fat = true ∧
  lfp o X a' = lfp o X a ∧ a'.ch = a.ch ∧ ∃ y, Ln0 o X D vr (X.row o t' i (strip b) a'.r) (sgW o b.toHd a'.r) a' y ∧ ErrsAt o X vr vr' j a' y.sg
variable (c : Cx o P D) (L : Law o P X)
include L
section
variable (F : FZ o P Hs D nfC ch ins)
include F
theorem spentZ {n} (h : .sp t i n ∈ X.Rec o P Hs au vr ch) : ∃ b x, At ch t i b ∧ .cr x ∈ X.Rec o P Hs au vr ch ∧ x.nt = n ∧
    Hs.Nf (val o) ((pakV o au vr x.j).mkk o P n) b.x ∈ fsts b ∧ (crC o X au vr x ⊆ D → nfC ((pakV o au vr x.j).mkk o P n) b.x ⊆ D → n ∈ ins t i) := by
  obtain ⟨_, m, u, su, e⟩ := (run_src h).resolve_left nofun
  obtain ⟨_, _, b, r, a, _, _, rfl⟩ := mem_rows.1 m; obtain ⟨_, x, mx, rfl, rfl, rfl⟩ := sp_evs.1 e
  obtain ⟨m1, m2⟩ := mem_filter.1 mx; have m1 := su (mem_append_left _ (mem_crs.1 m1))
  have m2 : _ ∈ fsts b := (((take_sublist ..).trans (drop_sublist ..)).map _).subset (contains_iff_mem.1 (Bool.and_eq_true_iff.1 m2).2)
  obtain ⟨p, _, _, _, a', f⟩ := Rec_sound L m1
  exact ⟨b, x, a, m1, rfl, m2, fun k k' => F.burn a a' (crC_open k).1 p.pk f.leaf.2 k' m2⟩
include c
theorem distinctZ (k : ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D) : ((crs (X.Rec o P Hs au vr ch)).map (·.nt.cm o)).Nodup := by
  have nd : ∀ {t i b}, At ch t i b → b.pairs.Nodup ∧ b.cmF ∉ fsts b := fun a =>
    let ⟨u, _, v⟩ := nodup_append.1 (F.len a).2; ⟨.of_map _ u, fun m => v _ m _ (.head _) rfl⟩
  refine Nodup.map_on (fun x a y b e => ?_) ?_
  · replace a := mem_crs.1 a; replace b := mem_crs.1 b
    obtain ⟨a1, _, _, _, a2, a3⟩ := Rec_sound L a; obtain ⟨b1, _, _, _, b2, b3⟩ := Rec_sound L b
    obtain ⟨et, rfl⟩ := F.once a2 b2 (crC_note (k x a)) a3.leaf.2 (e ▸ b3.leaf.2)
    cases a2.uniq (et ▸ b2)
    have r := fun k1 k2 => one_reading (k := k1) (k' := k2) c L a1 b1 (k x a) (k y b) e
    have u := a3.leaf.1; have v := b3.leaf.1; have f := a1.fee; have g := b1.fee
    obtain ⟨_, _, _, _, _ | k1, _⟩ := x <;> obtain ⟨_, _, _, _, _ | k2, _⟩ := y <;> simp only [Option.isSome_none, Option.isSome_some, ite_true, ite_false, Bool.false_eq_true] at *
    · have := r au au; simp_all
    · exact ((nd a2).2 (u ▸ e ▸ v)).elim
    · exact ((nd a2).2 (v ▸ e ▸ u)).elim
    · have := r k1 k2; simp_all
  refine (run_ind (Q := fun a s => s = X.run o P Hs au vr [] a ∧ (crs s).Nodup) ⟨rfl, .nil⟩ fun a ρ s p ⟨e, n⟩ => ⟨e ▸ run_snoc.symm, ?_⟩).2
  obtain ⟨t, i, b, r, a1, _, _, rfl⟩ := mem_rows.1 (p.subset (mem_append_right _ (.head _)))
  rw [crs, filterMap_append]
  refine nodup_append.2 ⟨n, evs_nodup (ρ := X.row o t i b r) L ((nd a1).1.sublist ((take_sublist ..).trans (drop_sublist ..))), fun x u _ v e' => ?_⟩
  subst e' e
  obtain ⟨ρ, m, _, _, w⟩ := (run_src (mem_crs.1 u)).resolve_left nofun
  obtain ⟨t', i', b', r', a2, _, _, rfl⟩ := mem_rows.1 (p.subset (mem_append_left _ m))
  have f1 := (evs_sound L v).2; have f2 := (evs_sound L (mem_crs.2 w)).2
  obtain ⟨rfl, rfl⟩ := F.once a1 a2 (crC_note (k x ((run_mono ((prefix_append ..).trans p)).subset (mem_crs.1 u)))) f1.leaf.2 f2.leaf.2
  cases a1.uniq a2
  refine (nodup_append.1 (rows_nodup.sublist p.sublist)).2.2 _ m _ (.head _) (congrArg _ ?_)
  replace f1 := f1.2; replace f2 := f2.2
  split at f1 <;> simp only [*, ite_true, ite_false, Bool.false_eq_true, row] at f1 f2
  swap; · omega
  obtain ⟨k1, l1, e1⟩ := getElem_of_mem f1; obtain ⟨k2, l2, e2⟩ := getElem_of_mem f2
  simp only [getElem_take, getElem_drop, length_take] at l1 l2 e1 e2
  have := (nd a1).1.getElem_inj_iff.1 (e1.trans e2.symm)
  rcases Nat.lt_trichotomy r r' with g | g | g
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
  · exact g.symm
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
end
/-- whatever is handed over opens only a note on the payee's pk_j that the cell files -/
theorem take0_sound {w r y} (h : y ∈ X.take0 o P au vr w b r) : y.2.1.pk = pkJ o P au vr y.1 ∧ y.2.1.cm o ∈ fsts b ∧ X.v0 ≤ y.2.1.v := by
  obtain ⟨n, m, rfl⟩ := mem_map.1 h; obtain ⟨g, mg, e⟩ := mem_filterMap.1 m
  unfold opnK at e; split at e; swap; cases e
  simp only [L.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨u, v⟩, rfl⟩ := e
  exact ⟨rfl, v ▸ mem_map_of_mem (f := Prod.fst) (mem_of_mem_drop (mem_of_mem_take mg)), u⟩
theorem cellE0_ok {x y r e} (h : X.cellE0 o vr q ((x, y), r) = some e) : let A := q.hd.As.getD r (zero o); let w := X.nonce o q.hd.branch q.hd.till q.hd.As.length A e.1.d.isSome
    WF X e.1 ∧ e.1.o = X.oT o vr e.1.n w ∧ ((outsOfCell x).filter (!isVoid o ·) = [] ∧ e.2.2 = [] ∨ ∃ p n, y = some p ∧ (outsOfCell x).filter (!isVoid o ·) = [n] ∧
      X.payOk0 o vr n p = true ∧ e.1 = X.payE0 o vr w A n p ∧ e.2.1 = X.xor p.sg (X.sgP o vr A) ∧ e.2.2 = [⟨r, n, X.hr o p.s, X.ch0 o vr p.s p.sg, p.text, p.lab.isSome⟩]) := by
  unfold cellE0 at h; dsimp only at h; split at h
  · next e1 => cases h; exact ⟨⟨by simp [blank], by simp⟩, rfl, .inl ⟨e1, rfl⟩⟩
  · next p n e1 =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨a, rfl⟩ := h; have g := a
    simp only [payOk0, Bool.and_eq_true, beq_iff_eq] at g
    obtain ⟨s, sg, _ | k, tx⟩ := p <;> refine ⟨⟨by simp [payE0, Ver.box, show tx.length = _ from g.1.1.1.1.2, Nat.add_comm], ?_⟩, rfl, .inr ⟨_, n, rfl, e1, a, rfl, rfl, rfl⟩⟩
    · simp [payE0]
    · simp [payE0, enc0, L.len _ _ (show X.ok s.ek = true from g.1.1.1.2)]; omega
  · cases h
variable (F : Facts o P Hs D Sg nfC ch ins)
include c F
theorem Mn0.got (m : Mn0 o P X D ch au vr q z ys ls t i b) : Got0 o P X D au vr q z ls t i b := by
  have hd := F.hd m.at' m.pr.run m.id; have h := m.pr.chk
  simp only [check0, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, all_eq_true, bne_iff_ne] at h
  obtain ⟨n, en, es, ee, _, ⟨⟨⟨⟨⟨⟨⟨⟨a, l⟩, _⟩, d⟩, tl⟩, f⟩, g⟩, u⟩, j⟩, rfl⟩ := h
  obtain ⟨l1, l2⟩ := mapM_get ee
  have ln : es.length = q.cells.length := by simp [l1, d]
  have k : ∀ r (lt : r < q.cells.length), ∃ y, (q.cells[r], y) ∈ q.cells.zip ys ∧ X.cellE0 o vr q ((q.cells[r], y), r) = some es[r] := fun r lt => by
    have z : (q.cells.zip ys)[r]? = some (q.cells[r], ys[r]) := getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem _, getElem?_eq_getElem _⟩
    obtain ⟨u, p, s⟩ := l2 r ((q.cells[r], ys[r]), r) (by simp [getElem?_zipIdx, z])
    exact ⟨_, mem_of_getElem? z, (List.getElem?_eq_some_iff.1 p).2 ▸ s⟩
  obtain ⟨p1, p2, p3⟩ := put_get (X := X) c.num (rc := X.rcd o (X.chg o vr) n.psi [putV o n.v, z]) (es := es.map (·.1)) (by simp [rcd]) fun e m => by
    obtain ⟨u, mu, rfl⟩ := mem_map.1 m; obtain ⟨r, lt, rfl⟩ := getElem_of_mem mu; obtain ⟨_, _, w⟩ := k r (ln ▸ lt); exact (cellE0_ok L w).1
  rw [hd] at j l tl f
  have s1 : (strip b).memo = X.put o (X.rcd o (X.chg o vr) n.psi [putV o n.v, z]) (es.map (·.1)) := by simp only [strip, j]; exact take_left' (by simp [ln, l])
  have s2 : ∀ r (lt : r < q.cells.length), sgW o b.toHd r = es[r].2.1 := fun r lt => by rw [sgW, j, drop_left' (by simp [ln, l])]; simp [ln, lt]
  rw [← s1, length_map, ln, l] at p1 p2 p3
  have p3 : ∀ r (lt : r < q.cells.length), (X.row o t i (strip b) r).e = es[r].1 := fun r lt => p3 r _ (by simp [ln, lt])
  have cell : ∀ r (lt : r < q.cells.length), X.oOk o vr (X.row o t i (strip b) r) = true ∧ ((outsOfCell q.cells[r]).filter (!isVoid o ·) = [] ∧ es[r].2.2 = [] ∨
      ∃ a y, es[r].2.2 = [a] ∧ a.r = r ∧ (outsOfCell q.cells[r]).filter (!isVoid o ·) = [a.nt] ∧ Ln0 o X D vr (X.row o t i (strip b) r) (sgW o b.toHd r) a y) := fun r lt => by
    obtain ⟨y, my, w⟩ := k r lt; obtain ⟨_, w1, w2⟩ := cellE0_ok L w; rw [hd, ← p3 r lt] at w1 w2
    refine ⟨beq_iff_eq.2 w1, w2.imp_right fun ⟨p, x, e0, e1, e2, e3, e4, e5⟩ => ?_⟩
    subst e0
    simp only [payOk0, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Option.all_eq_true] at e2
    obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, _⟩, _⟩, g4⟩, g5⟩, g6⟩ := e2
    have pk : x.pk = p.s.pk := congrArg Note.pk g1
    have mn : x ∈ outsOfCell q.cells[r] := (mem_filter.1 (e1 ▸ mem_singleton.2 rfl)).1
    obtain ⟨h1, h2, _⟩ := F.out m.at' m.pr.run hd a (getElem?_eq_getElem lt) mn
    rw [g _ (getElem_mem lt)] at h1
    have cs : payC0 o X vr x p ⊆ D := fun _ s => m.pr.calls (mem_flatMap.2 ⟨_, my, mem_flatMap.2 ⟨p, .head _, mem_flatMap.2 ⟨x, mn, s⟩⟩⟩)
    simp only [payC0, cons_subset, ← pk] at cs g1
    refine ⟨_, p, e5, rfl, e1, ⟨pk.symm, rfl, rfl, rfl, rfl⟩, ⟨g1, g2⟩, ⟨g4, g5, g6⟩, e3, (s2 r lt).trans e4, cs, mem_filterMap.2 ⟨_, h1, ?_⟩⟩
    have : (X.row o t i (strip b) r).e.box = X.box o (X.ch0 o vr p.s p.sg) x p.text := (congrArg (·.box) e3).trans (by unfold payE0; dsimp only; split <;> rfl)
    rw [this]; exact opn_box L g1 g3 h2
  refine ⟨hd, a, l, ⟨⟨(F.len m.at').1.trans (l ▸ f), tl⟩, p1⟩, ⟨n, en, u, p2⟩, fun r lt => (cell r (l ▸ lt)).1, fun x mx => ?_, fun x mx nv => ?_⟩
  · obtain ⟨e, me, mx⟩ := mem_flatMap.1 mx; obtain ⟨r, lt, rfl⟩ := getElem_of_mem me
    obtain ⟨_, e⟩ | ⟨_, y, e, rfl, _, w⟩ := (cell r (ln ▸ lt)).2 <;> rw [e] at mx
    · cases mx
    · cases mem_singleton.1 mx; exact ⟨l ▸ ln ▸ lt, y, w⟩
  · obtain ⟨y, my, h⟩ := acts_cell.1 mx; obtain ⟨r, lt, rfl⟩ := getElem_of_mem my
    have h : x ∈ (outsOfCell q.cells[r]).filter (!isVoid o ·) := mem_filter.2 ⟨h, by simp [nv]⟩
    obtain ⟨e, _⟩ | ⟨w, _, e1, _, e, _⟩ := (cell r lt).2 <;> rw [e] at h
    · cases h
    · exact ⟨w, mem_flatMap.2 ⟨_, getElem_mem (ln ▸ lt), e1 ▸ .head _⟩, (mem_singleton.1 h).symm⟩
omit F
theorem Ln0.adr {ρ sw y} (h : Ln0 o X D vr ρ sw a y) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) : j < 2 ^ 56 ∧ y.s = X.adr o P au' vr' j := by
  simp only [shw, Option.ite_none_right_eq_some, Option.some.injEq] at sh
  obtain ⟨e1, e2⟩ := fp_inj c (sc (.head _)) h.calls.1 sh.2
  have := (c.nc.args h.calls.2.1 (sc (.tail _ (.head _))) (h.face.2.1.trans e2.symm)).2
  simp only [hrIn, cons.injEq, true_and] at this
  obtain ⟨u, v⟩ := append_inj this.2.2 (by simp [h.len.1, Ver.adr, strOf, labs])
  obtain ⟨v, w⟩ := append_inj v (by simp [h.len.2.1, Ver.adr, strOf, labs])
  have p : y.s.pk = (X.adr o P au' vr' j).pk := h.face.1.trans e1.symm
  refine ⟨sh.1, ?_⟩; clear h e2 sc sh
  generalize X.adr o P au' vr' j = s' at *; generalize y.s = s at *; cases s; cases s'; simp_all
theorem Ln0.recv {ρ sw y k} (h : Ln0 o X D vr ρ sw a y) (lb : y.lab = some k) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) :
    lcr o X a j ρ.t ∈ X.fat o P au' vr' ρ ∨ ErrsAt o X vr vr' j a y.sg := by
  obtain ⟨lt, es⟩ := h.adr c L sh sc; obtain ⟨f1, f2, f3, f4, _⟩ := h.face; have g4 := h.len.2.2 k lb; have e := h.e
  have sa : y.s.sa = X.sa o (X.ik o vr') j := by rw [es]; rfl
  have ek : y.s.ek = X.ek (X.dk o (X.ik o vr') j) := by rw [es]; rfl
  have e1 : pkJ o P au' vr' j = a.nt.pk := by rw [← f1, es]; rfl
  have e2 : X.hr o (X.strOf o (X.ik o vr') j a.nt.pk) = a.hr := by rw [← f2, es, ← e1]; rfl
  obtain ⟨x, ex⟩ := length_eq_one_iff.1 (mask_len (o := o) (X := X) (r := 19) (ks := [X.ovk o vr, ρ.A]) (l := [a.ch]))
  obtain ⟨u, z, ey⟩ := length_eq_two.1 (mask_len (o := o) (X := X) (r := 20) (ks := [a.ch, ρ.A]) (l := [a.nt.pk, a.hr]))
  have l1 : y.s.es.getD k (zero o) = X.eK o (X.ik o vr') (X.lab o y.s.sa k) := by rw [es]; simp [Ver.adr, strOf, labs, g4]
  have l2 : y.s.ts.getD k (zero o) = X.xor (o.num j) (X.tP o (X.ik o vr') (X.lab o y.s.sa k)) := by rw [es]; simp [Ver.adr, strOf, labs, g4]
  simp only [payE0, lb, f3, enc0, f1, f2, ex, ey, l1, l2, sa, ek, cons_append, nil_append] at e
  rw [ch0, enc0, f1, f2, ek] at f3
  refine (Decidable.em _).imp (fun g => ?_) fun g => ⟨f3.symm, g⟩
  have en := congrArg (·.n) e; have ed := congrArg (·.d) e; have ep := congrArg (·.part) e
  have lb : X.lab o (X.sa o (X.ik o vr') j) k ∈ X.labs o (X.sa o (X.ik o vr') j) := mem_map_of_mem (mem_range.2 g4)
  have g1 := g.1; have g2 := g.2; simp only [lfp] at g1 g2
  simp only [Ver.fat, ep, en, dOk, ed, L.xor, L.un j (by omega), Nat.mod_eq_of_lt lt, mask_mask L, g1, g2, f3, ← ey, getD_cons_zero, getD_cons_succ,
    e1, e2, beq_self_eq_true, Bool.or_true, contains_iff_mem.2 lb, Bool.and_self, ite_true]
  exact mem_map.2 ⟨_, h.opn, rfl⟩
include F
section
variable (m : Mn0 o P X D ch au vr q z ys ls t i b)
include m
/-- fat lines, any host -/
theorem found0_fat (h : a ∈ ls) (f : a.fat = true) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) :
    .cr (lcr o X a j t) ∈ X.Rec0 o P Hs au' vr' (ch.take (t + 1)) ∨ ErrsOpen0 o P X D ch au vr vr' j a t := by
  obtain ⟨l, p, k⟩ := (m.got c L F).line a h; obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at'.st (m.got c L F).shp
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.face.2.2.2.2.trans f)
  exact (k.recv c L e sh sc).imp (fun g => Rec0_take (o := o) (P := P) (Hs := Hs) (X := X) (ch := ch) ▸ s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ g)))))
    fun g => ⟨t, Nat.le_refl _, _, _, _, _, _, _, m, a, h, f, rfl, rfl, p, k, g⟩
/-- hand-over, any host, no Decaps: the payer rebuilds (k, t_i, u_i) from vr, the body and the string; the payee opens the note on pk_j -/
theorem handed (h : a ∈ ls) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) {k} (lk : k < X.V) :
    a.nt.pk = pkJ o P au' vr' j ∧ ∃ w ∈ X.hand o vr (X.adr o P au' vr' j) k b a.r, (j, a.nt, a.text) ∈ X.take0 o P au' vr' w b a.r := by
  obtain ⟨_, y, g⟩ := (m.got c L F).line a h; obtain ⟨lt, es⟩ := g.adr c L sh sc; obtain ⟨f1, f2, f3, _⟩ := g.face
  have e1 : pkJ o P au' vr' j = a.nt.pk := by rw [← f1, es]; rfl
  have l2 : y.s.ts.getD k (zero o) = X.xor (o.num j) (X.tP o (X.ik o vr') (X.lab o y.s.sa k)) := by rw [es]; simp [Ver.adr, strOf, labs, lk]
  refine ⟨e1.symm, (X.kk o a.ch a.nt.psi, y.s.ts.getD k (zero o), X.lab o y.s.sa k), ?_, ?_⟩
  · simp only [hand, ← es, g.sw]; erw [L.xor]; rw [f1, f2, f3]; exact mem_map.2 ⟨_, g.opn, rfl⟩
  · simp only [take0, l2, L.xor, L.un j (by omega), Nat.mod_eq_of_lt lt, ← es, e1, f2]
    obtain ⟨p, mp, ep⟩ := mem_filterMap.1 g.opn; cases (opn_some L ep).2.1
    exact mem_map.2 ⟨_, mem_filterMap.2 ⟨_, mp, ep⟩, rfl⟩
/-- own: fee note and coin -/
theorem found0_fee : ∃ n, q.chg o P = some n ∧ .cr ⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) z, zero o, [], none, t⟩ ∈ X.Rec0 o P Hs au vr (ch.take (t + 1)) ∧
    .sec t i b.coin b.lane ∈ X.Rec0 o P Hs au vr (ch.take (t + 1)) := by
  have g := m.got c L F; obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at'.st g.shp
  obtain ⟨n, e1, e2, e3⟩ := g.fee; have ln := g.len
  obtain ⟨f1, f2⟩ := F.fee m.at' m.pr.run g.hd e1
  obtain ⟨f, ef, en⟩ := Option.map_eq_some_iff.1 e1
  have ne : 0 < q.cells.length := length_pos_iff.2 fun z => by simp [SReq.fee, z] at ef
  have ps : b.As.getD (b.As.length - 1) (zero o) = n.psi := by rw [← en]; simp only [u_on c.ok.on, SReq.hi, g.lo, ln, g.hd, Nat.zero_add]
  have e : X.feeCr o P au vr (X.row o t i (strip b) (b.As.length - 1)) = [⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) z, zero o, [], none, t⟩] := by
    simp only [feeCr, row, show (strip b).As = b.As from rfl, show (strip b).fee = b.fee from rfl, show (strip b).cmF = b.cmF from rfl, ps, e3, rcd, mask_mask L, get_put L f2, ← e2, f1,
      show b.As.length - 1 + 1 = b.As.length by omega, beq_self_eq_true, Bool.or_true, Bool.and_self, ite_true]
  rw [Rec0_take]
  refine ⟨n, e1, ?_, ?_⟩ <;> refine s.hi (b.As.length - 1 + 1) (by show _ ≤ b.As.length; omega) (s.ev _ ?_) <;> simp [Ver.evs, g.oOk _ (show b.As.length - 1 < _ by omega), Ver.own, e]
  simp [row, strip]
theorem found0_spent (h : .cr x ∈ X.Rec0 o P Hs au vr ch) (k : crC o X au vr x ⊆ D) (n : x.nt ∈ ins t i) : .sp t i x.nt ∈ X.Rec0 o P Hs au vr (ch.take (t + 1)) := by
  have g := m.got c L F; obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at'.st g.shp
  obtain ⟨p, _, _, _, a, f⟩ := Rec_sound L h; obtain ⟨_, a', rfl⟩ := a.un
  obtain ⟨y, my, e⟩ := mem_map.1 (F.shows m.at' n (crC_open k).1 p.pk).1
  rw [← take_length (l := b.pairs), show b.pairs.length = X.C * b.As.length from g.shp.1.1, Nat.mul_comm, ← slices] at my
  obtain ⟨r, l, my⟩ := mem_flatMap.1 my; replace l := mem_range.1 l
  exact Rec0_take (o := o) (P := P) (Hs := Hs) (X := X) (ch := ch) ▸ s.hi _ l (s.ev _ (sp_evs.2 ⟨g.oOk r l, x, mem_filter.2 ⟨mem_crs.2 (s.lo _ (Rec_low L h (F.born m.at' n a' f.leaf.2))),
    Bool.and_eq_true_iff.2 ⟨decide_eq_true (F.born m.at' n a' f.leaf.2), contains_iff_mem.2 (mem_map.2 ⟨y, my, e⟩)⟩⟩, rfl, rfl, rfl⟩))
end
omit c F in
theorem Rec0_sound (h : .cr x ∈ X.Rec0 o P Hs au vr ch) : Mine o P X au vr x ∧ ∃ i b, At ch x.t i b ∧ x.nt.cm o ∈ b.leaves := by
  obtain ⟨p, i, _, _, a, f⟩ := Rec_sound L h; obtain ⟨b, a', rfl⟩ := a.un; exact ⟨p, i, b, a', f.leaf.2⟩
theorem Rec0_distinct (k : ∀ x, .cr x ∈ X.Rec0 o P Hs au vr ch → crC o X au vr x ⊆ D) : ((crs (X.Rec0 o P Hs au vr ch)).map (·.nt.cm o)).Nodup := distinctZ c L F.fz k
variable (G : HPress o P X D Sg au vr)
include G
/-- for the wallet without Base, under k: the balance is the credits that no mined bundle spends -/
theorem bal0_iff (k : ∀ x, .cr x ∈ X.Rec0 o P Hs au vr ch → crC o X au vr x ⊆ D ∧ ∀ t i b, At ch t i b → nfC ((pakV o au vr x.j).mkk o P x.nt) b.x ⊆ D) :
    x ∈ bal (X.Rec0 o P Hs au vr ch) ↔ .cr x ∈ X.Rec0 o P Hs au vr ch ∧ ∀ t i b, At ch t i b → x.nt ∉ ins t i := by
  refine mem_bal.trans (and_congr_right fun h => ⟨fun n t i b a m => n t i ?_, fun n t i m => ?_⟩)
  · obtain ⟨u, v⟩ := F.shows a m (crC_open (k x h).1).1 (Rec_sound L h).1.pk
    obtain ⟨_, s, w⟩ := F.sig a (crC_open (k x h).1).2 v u; obtain ⟨q, z, ys, ls, p, r, e⟩ := G _ s
    exact (Rec0_mono (take_prefix ..)).subset (found0_spent c L F ⟨p, a, congrArg _ (w _ q p.run r e)⟩ h (k x h).1 m)
  · obtain ⟨b, y, a, my, e, _, g⟩ := spentZ L F.fz m; obtain ⟨b, a', rfl⟩ := a.un
    exact n t i b a' (g (k y my).1 (e ▸ (k y my).2 t i b a'))
omit c L F G in
variable (o P D Sg ch au) in
/-- the duty of Ob t i n t' (the form mined at (t, i) stands over note n of block t', made on an own ground) -/
def Under (Ob : Nat → Nat → Note W → Nat → Prop) : Prop := ∀ t i n t', Ob t i n t' → noteC o n ⊆ D → t' < t ∧ ∃ i' b', At ch t' i' b' ∧ n.cm o ∈ fsts b' ∧
  ∃ m, Sg (au, m) ∧ ∀ au q, DRun o D au q → q.tau = none → q.msg o P = m → q.hd = b'.toHd
omit c L F G in
variable (o P X D ch au vr) in
/-- hosts and provers obeyed on the link key k: each thin line on k mined up to height T stands over a parent and ends within Lam of it -/
def Obeyed (Ob : Nat → Nat → Note W → Nat → Prop) (k : W) (T : Nat) : Prop := ∀ t ≤ T, ∀ q z ys ls i b, Mn0 o P X D ch au vr q z ys ls t i b → ∀ a ∈ ls, a.fat = false → a.ch = k →
  ∃ psi v ht t', lnkC o X a.nt.pk (lfp o X a) k psi v ht ⊆ D ∧ Ob t i (X.note o a.nt.pk (lfp o X a) k psi v ht) t' ∧ q.hd.till.toNat ≤ t' + X.Lam
/-- thin lines; the payer reads them too, under keys found from openings (sigma is not read) -/
theorem found0 {Ob} (U : Under o P D Sg ch au Ob) (O : Obeyed o P X D ch au vr Ob a.ch t) (m : Mn0 o P X D ch au vr q z ys ls t i b) (h : a ∈ ls) :
    .out ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ X.Rec0 o P Hs au vr (ch.take (t + 1)) ∧ (X.shw o P au' vr' j = some (lfp o X a) → shwC o P X au' vr' j ⊆ D →
      .cr (lcr o X a j t) ∈ X.Rec0 o P Hs au' vr' (ch.take (t + 1)) ∨ ErrsOpen0 o P X D ch au vr vr' j a t) := by
  induction t using Nat.strongRecOn generalizing q z ys ls i b a with | _ t ih =>
  have g := m.got c L F; obtain ⟨l, p, k⟩ := g.line a h
  obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at'.st g.shp
  have ow : (a.nt.pk, a.hr, a.ch) ∈ X.tries o vr (S a.r) (X.row o t i (strip b) a.r) → .out ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ X.Rec0 o P Hs au vr (ch.take (t + 1)) := fun y => by
    have : (⟨a.nt, a.hr, a.ch, a.text, t, i⟩ : Out W) ∈ X.reads o vr (S a.r) (X.row o t i (strip b) a.r) := mem_eraseDups.2 (mem_flatMap.2 ⟨_, y, mem_map.2 ⟨_, k.opn, rfl⟩⟩)
    exact Rec0_take (o := o) (P := P) (Hs := Hs) (X := X) (ch := ch) ▸ s.hi _ l (s.ev _ (by simp [Ver.evs, g.oOk _ l, Ver.own, own1, this]))
  obtain ⟨f1, f2, f3, _, f5⟩ := k.face
  cases lb : p.lab with
  | some u =>
    refine ⟨ow ?_, found0_fat c L F m h (by rw [← f5, lb]; rfl)⟩
    generalize X.row o t i (strip b) a.r = ρ at k
    obtain ⟨x, ex⟩ := length_eq_one_iff.1 (mask_len (o := o) (X := X) (r := 19) (ks := [X.ovk o vr, ρ.A]) (l := [a.ch]))
    obtain ⟨y, z, ey⟩ := length_eq_two.1 (mask_len (o := o) (X := X) (r := 20) (ks := [a.ch, ρ.A]) (l := [a.nt.pk, a.hr]))
    have e := congrArg (·.part) k.e
    simp only [payE0, lb, f1, f2, f3, ex, ey, cons_append, nil_append] at e
    simp only [tries, e, ← ex, mask_mask L, getD_cons_zero, ← ey, getD_cons_succ, mem_singleton]
  | none =>
    obtain ⟨psi, v, ht, t', cs, ob, tl⟩ := O t (Nat.le_refl _) _ _ _ _ _ _ m a h (by rw [← f5, lb]; rfl) rfl
    obtain ⟨lt, i', b', a1, a2, _, sg, w⟩ := U _ _ _ _ ob (append_subset.1 cs).1
    obtain ⟨q', z', ys', ls', p', r, e⟩ := G _ sg
    have m' : Mn0 o P X D ch au vr q' z' ys' ls' t' i' b' := ⟨p', a1, congrArg _ (w _ q' p'.run r e)⟩
    have g' := m'.got c L F
    obtain ⟨a', ma, ea⟩ := g'.lined _ (F.all a1 p'.run g'.hd g'.lo g'.len (append_subset.1 cs).1 a2) (by simp [isVoid, note, k.nt.2])
    obtain ⟨_, _, k'⟩ := g'.line a' ma
    obtain ⟨e0, e3, _⟩ := lnk_inj c L k'.calls.2.2 cs (k'.nt.1.symm.trans ea)
    obtain ⟨e1, e2⟩ := fp_inj c k'.calls.1 k.calls.1 e0
    have le : t ≤ t' + X.Lam := F.life m.at' m.pr.run g.hd (by have : q.hd.till ≠ 0 := g.hd ▸ fit_till g.shp.1.2; simp [ends, this, tl])
    have n : X.nOk o a.ch (X.row o t i (strip b) a.r) = true := by simp [nOk, k.e, payE0, lb, f3]
    obtain ⟨i1, i2⟩ := ih t' lt (e3 ▸ fun u l => O u (by omega)) m' ma
    rw [Rec0_take] at i1 i2
    refine ⟨ow ?_, fun sh sc => (i2 (e0 ▸ sh) sc).imp (fun y => ?_) fun ⟨u, lu, q2, z2, ys2, ls2, i2, b2, m2, a2, ma2, x1, x2, x3, x4⟩ =>
      ⟨u, by omega, q2, z2, ys2, ls2, i2, b2, m2, a2, ma2, x1, x2.trans e0, x3.trans e3, x4⟩⟩
    · have : (X.row o t i (strip b) a.r).e.part = [] := by rw [k.e]; simp [payE0, lb]
      simp only [tries, this]
      exact mem_map.2 ⟨_, mem_filter.2 ⟨mem_outs.2 (s.lo _ (Rec_le lt i1)), Bool.and_eq_true_iff.2 ⟨decide_eq_true lt, e3 ▸ n⟩⟩, by simp only [e1, e2, e3]⟩
    · obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at'.st g.shp
      refine Rec0_take (o := o) (P := P) (Hs := Hs) (X := X) (ch := ch) ▸ s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_right _ (mem_eraseDups.2 (mem_flatMap.2 ⟨(lcr o X a' j t', a.ch),
        mem_filter.2 ⟨mem_filterMap.2 ⟨_, mem_crs.2 (s.lo _ (Rec_le lt y)), by simp [lcr, row, lt, le, e3]⟩, n⟩, ?_⟩))))))
      simp only [lcr, e0, e1]; exact mem_map.2 ⟨_, k.opn, rfl⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.found0
#print axioms LedgerRules.Safe.SeedWalletLaws.handed
#print axioms LedgerRules.Safe.SeedWalletLaws.found0_fee
#print axioms LedgerRules.Safe.SeedWalletLaws.bal0_iff
#print axioms LedgerRules.Safe.SeedWalletLaws.Rec0_distinct
