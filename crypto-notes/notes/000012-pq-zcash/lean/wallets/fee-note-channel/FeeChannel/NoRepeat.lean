import FeeChannel.DeviceDuties
import FeeChannel.ParserInverse
/-! No repeat and load, on a witnessed chain. Every mask of a memo is keyed by a secret and one public point: A (slot, record), N_r (j, places; its cut feeds the tag) or cm. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs}
  {Z : List (WB W)} {M} {z : WB W} {q : SReq W} {bs : List (Rwf W)} {b b' : Rwf W} {g g' : GoF W} {ys : List (PyF W)}
theorem ents_at {h : Hd W} {y} (m : y ∈ (X.ents o h).zipIdx) : y.1.2 = N o h (y.2 + 1) ∧ ∃ e, X.prs h = some e ∧ y.2 < e.fat.length := by
  have m := mem_zipIdx_iff_getElem?.1 m
  cases e : X.prs h <;> simp only [ents, e, Option.toList, flatMap_nil, flatMap_singleton, getElem?_nil, getElem?_map, getElem?_zipIdx, Option.map_eq_some_iff] at m
  · cases m
  · obtain ⟨_, ⟨_, u, rfl⟩, v⟩ := m
    exact ⟨by rw [← v, Nat.add_comm], _, rfl, (List.getElem?_eq_some_iff.1 u).1⟩
theorem parse_few {Y : PS W} {h m} (e : Y.parseF o h = some m) : m.fat.length < 2 ^ 16 := by
  have k t f n : (Y.nE o t f n).length = f := by induction f generalizing n <;> simp only [nE, length_nil, length_cons, *]
  unfold parseF at e; split at e; swap; cases e
  cases (Option.ite_none_right_eq_some.1 e).2
  dsimp only; split; rw [k]; exact Nat.mod_lt _ (by decide); exact Nat.two_pow_pos _
variable (c : Cx o P D)
include c
variable (H : Fm.Ok Sg D lv vs Z M)
include H
/-- finds with one cm, psi or nullifier key are one note: credits are distinct leaves, spent apart -/
theorem found_twin {a : Arch W (Hs.S W)} {ch ms au' vr' y y'} (al : a.leaves = lv) (fl : Filed o a ch ms) (m : y ∈ X.found o P Hs au vr (rows ch) ms)
    (m' : y' ∈ X.found o P Hs au' vr' (rows ch) ms) (k : openC o y.1 y.2 ⊆ D) (k' : openC o y'.1 y'.2 ⊆ D)
    (e : y.2.cm o = y'.2.cm o ∨ y.2.psi = y'.2.psi ∨ y.1.mkk o P y.2 = y'.1.mkk o P y'.2) : y.2 = y'.2 := by
  have nc {y : PK W × Note W} (k : openC o y.1 y.2 ⊆ D) : Safe.noteC o y.2 ⊆ D := cons_subset.2 ⟨k (.head _), cons_subset.2 ⟨k (.tail _ (.head _)), nil_subset _⟩⟩
  refine c.note (nc k) (nc k') (e.elim id fun e => ?_)
  obtain ⟨_, _, l, ml, u⟩ := found_sound c.ok.on fl m; obtain ⟨_, _, l', ml', u'⟩ := found_sound c.ok.on fl m'
  obtain ⟨_, x, mx, e1, f, _⟩ := H.leaf_made c k (al ▸ ml) u; obtain ⟨_, x', mx', e1', f', _⟩ := H.leaf_made c k' (al ▸ ml') u'
  have e : y.2.psi = y'.2.psi := e.elim id fun e => by
    simp only [PK.mkk, mkOf, Safe.u_on c.ok.on] at e
    have := (c.nc.args (k (by simp [openC])) (k' (by simp [openC])) e).2
    simp only [cons.injEq] at this; exact this.2.2.2.1
  cases H.psi c mx mx' (f.trans (e.trans f'.symm)); exact e1.symm.trans e1'
variable (er : Z.map (fun y => (y.t, y.b)) = bs)
include er
/-- a credit is an output of its body -/
theorem got_output (e : ∀ t, (Fm.at' t).vt.on = false) {x} (m : x ∈ X.got o P Hs au vr bs) (k : Safe.noteC o (X.note o x.2) ⊆ D) :
    ∃ z ∈ Z, (z.t, z.b) = x.1 ∧ ∃ a ∈ z.outs o (Fm.at' z.t), a.g = (X.cm o x.2, x.2.psi) := by
  obtain ⟨mb, pr, _⟩ := got_sound c.ok.on m
  obtain ⟨z, mz, ez⟩ := mem_map.1 (er ▸ mb)
  have h := (H.body z mz).1
  obtain ⟨a, ma, ea⟩ := h.pair (cx c _) (show _ ∈ z.b.pairs by rw [← ez] at pr; exact pr)
  obtain ⟨_, _, p⟩ := h.ap ma
  have t : Tag o D DomainTagNumber.cm a.g.1 := ⟨_, k (.head _), ea ▸ rfl⟩
  refine ⟨z, mz, ez, a, mem_filter.2 ⟨ma, ?_⟩, ea⟩
  cases s : a.p.sp
  · cases v : a.isV o (Fm.at' z.t)
    · simp [AP.out, s, v]
    · exact absurd (isV_on v) (by simp [e])
  · have q := p.nf.1; rw [p.spk (cx c _) s] at q
    exact absurd (nf_t c q (by have := (p.shows (cx c _) s).1; rw [UInt64.ofNat_toNat] at this; exact this) t) (by decide)
/-- A names one row -/
theorem A_once (m : b ∈ bs) (m' : b' ∈ bs) (e : b.2.A o = b'.2.A o) : b = b' := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 (er ▸ m); obtain ⟨y', my', rfl⟩ := mem_map.1 (er ▸ m')
  have h := (H.body y my).1; have h' := (H.body y' my').1
  rw [H.same c my my' (A_share c h h' (Nat.sub_lt (h.cells (cx c _)).1 Nat.one_pos) (Nat.sub_lt (h'.cells (cx c _)).1 Nat.one_pos) e)]
/-- N_r names one filed entry -/
theorem nonce_once (few : ∀ h m, X.prs h = some m → m.fat.length < 2 ^ 256) (k : ∀ y ∈ X.ix o bs, (DomainTagNumber.fword, [y.1.2.A o, o.num (6 : Nat), o.num (y.2.2 + 1 : Nat)]) ∈ D)
    {y y'} (m : y ∈ X.ix o bs) (m' : y' ∈ X.ix o bs) (e : y.2.1.2 = y'.2.1.2) : y = y' := by
  obtain ⟨a, u⟩ := mem_ix.1 m; obtain ⟨a', u'⟩ := mem_ix.1 m'
  obtain ⟨n, _, p, l⟩ := ents_at u; obtain ⟨n', _, p', l'⟩ := ents_at u'
  have t := (c.nc.args (k y m) (k y' m') (n.symm.trans (e.trans n'))).2
  simp only [cons.injEq, and_true, true_and] at t
  have r := A_once c H er a a' t.1
  have i := Nat.succ.inj (c.num _ _ (by have := few _ _ p; omega) (by have := few _ _ p'; omega) t.2)
  rw [← r] at u'
  exact Prod.ext r (Prod.ext (Option.some.inj ((mem_zipIdx_iff_getElem?.1 u).symm.trans (i ▸ mem_zipIdx_iff_getElem?.1 u'))) i)
/-- with the empty slot no word of a pair (cm, pad, nullifier) shows twice -/
theorem words_once (e : ∀ t, (Fm.at' t).vt.on = false) : (bs.flatMap fun b => b.2.pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  rw [← er, flatMap_map]; exact H.words c fun z _ => no_virt (e z.t) z
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.found_twin
#print axioms LedgerRules.ChainCircuits.FeePay.nonce_once
#print axioms LedgerRules.ChainCircuits.FeePay.words_once
#print axioms LedgerRules.ChainCircuits.FeePay.got_output
