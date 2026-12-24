import FeeChannel.PressCredits
import LedgerRules.StaticMemoBytesEnd
/-! The fee-note protocol on bytes: logged presses, THE node on bytes, THE press, any KEM code and parser. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs}
  {Z : List (WB W)} {M} {au vr : W} {q : SReq W} {g : GoF W} {b : Body W} {z : WB W} {d : Nat}
theorem mem_kept (on : ∀ c, P.off c = false) {gs y} : y ∈ X.kept o P au vr b gs ↔ ∃ m, X.prs b.toHd = some m ∧ y.2.pk = y.1.pk o P ∧
    let r := X.mine o vr b.toHd m
    (∃ u, b.at r.2.2.1 = some u ∧ (y = (X.innK o au vr u.2 8, X.innN o P au vr u.2 8 u.2 r.2.1) ∧ y.2.cm o = u.1 ∨
      y = (X.innK o au vr u.2 10, atFee (X.innN o P au vr u.2 10 (b.A o) r.1) b.fee.toNat) ∧ y.2.cm o = b.cmF)) ∨
    ∃ g ∈ gs, y = (X.batK o au vr g, atFee (bat o g.l (X.cm o g) g.x (b.A o) r.1) b.fee.toNat) ∧ y.2.cm o = b.cmF := by
  simp only [kept, on, mem_flatMap, Option.mem_toList, mem_filterMap, mem_append, mem_map, mem_cons, not_mem_nil, or_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq]
  refine exists_congr fun m => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, a, rfl | rfl⟩ | ⟨g, a, rfl⟩, ⟨e, k⟩, rfl⟩
    exacts [⟨k, .inl ⟨u, a, .inl ⟨rfl, e⟩⟩⟩, ⟨k, .inl ⟨u, a, .inr ⟨rfl, e⟩⟩⟩, ⟨k, .inr ⟨g, a, rfl, e⟩⟩]
  · rintro ⟨k, ⟨u, a, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨g, a, rfl, e⟩⟩
    exacts [⟨_, .inl ⟨u, a, .inl rfl⟩, ⟨e, k⟩, rfl⟩, ⟨_, .inl ⟨u, a, .inr rfl⟩, ⟨e, k⟩, rfl⟩, ⟨_, .inr ⟨g, a, rfl⟩, ⟨e, k⟩, rfl⟩]
theorem Seen.chg (on : ∀ c, P.off c = false) {m ls gs n} (h : Seen o P X D au vr q b m ls) (e : IsChg o P X au vr b m n) :
    ∃ k, (k, n) ∈ X.kept o P au vr b gs := ⟨_, (mem_kept on).2 ⟨m, h.prs, congrArg Note.pk e.2, .inl ⟨_, e.1, .inl ⟨Prod.ext rfl e.2, rfl⟩⟩⟩⟩
/-- the fee note is found once the payments of its body are; else it is a baton worth the cap at most -/
theorem Seen.feeNote (on : ∀ c, P.off c = false) {m ls n} (h : Seen o P X D au vr q b m ls) (e : q.chg o P = some n) (t : (atFee n b.fee.toNat).cm o = b.cmF) :
    (∀ gs, ∃ k, (k, atFee n b.fee.toNat) ∈ X.kept o P au vr b gs) ∨ n.v.toNat = (q.display o P).cap ∧ ∃ g, Paid o P X D au vr q b g ∧
      ∀ gs j, { g with j } ∈ gs → (X.batK o au vr g, atFee n b.fee.toNat) ∈ X.kept o P au vr b gs :=
  (h.fee n e).2.imp (fun ⟨_, a, u, _⟩ _ => ⟨_, (mem_kept on).2 ⟨m, h.prs, congrArg Note.pk u, .inl ⟨_, a.1, .inr ⟨Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩⟩⟩)
    fun ⟨g, a, u, v⟩ => ⟨v, g, a, fun _ _ k => (mem_kept on).2 ⟨m, h.prs, (congrArg Note.pk u).trans (by
      rw [PK.pk, Safe.u_on on]; exact congrArg (o.H DomainTagNumber.pk [·, _]) (congrArg Lnk.h a.lnk.1)), .inr ⟨_, k, Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩⟩
/-- a logged press: under the fee-note check on payees ys, or under any check that left the fee note on the card's address j -/
abbrev Pf (W : Type) := Pr W × (List (PyF W) ⊕ Nat) × List (W × W)
variable (X Fm d) in
def Pf.Ok (p : Pf W) : Prop := ∃ chk ln dp ls, press o (Fm.at' p.1.t) d p.1.sd chk p.1.c p.1.en ln p.1.q = some (dp, ls, p.2.2) ∧
  p.2.1.elim (Runs o (Fm.at' p.1.t) X · chk) fun j => ∀ n, p.1.q.chg o P = some n → n.pk = (pakV o (p.1.c.avk o d p.1.sd) (p.1.c.view o p.1.sd) j).pk o P
variable (X Fm d) in
def Pf.calls (p : Pf W) : List (Safe.Call W) := let au := p.1.c.avk o d p.1.sd; let vr := p.1.c.view o p.1.sd
  devC (Fm.N p.1.t).sc au p.1.q ++ p.2.1.elim (chkC o P X · au vr p.1.q) (derC o au vr)
variable (o P) in
/-- max(1, t) places of policy p have a signature on a message of a mined body that no logged press made -/
def Forged (Ver : W × W → Prop) (Lg : List (Pf W)) (p : Quo W) (bs : List (Body W)) : Prop := ∃ b ∈ bs, ∃ lo hi,
  Safe.Met p fun k => Ver (k, msgOf (val o) P (b.m o P) lo hi) ∧ ∀ x ∈ Lg, (k, msgOf (val o) P (b.m o P) lo hi) ∉ x.2.2
theorem Pf.run (c : Cx o P D) {x : Pf W} (ok : x.Ok X Fm d) (k : x.calls X Fm d ⊆ D) {y} (m : y ∈ x.2.2) : ∃ ks, Dev o P D (x.1.c.avk o d x.1.sd) x.1.q ks ∧
    x.1.q.tau = none ∧ x.1.q.msg o P = y.2 ∧ ∀ z, Fm.B Sg D z → x.1.q.hd = z.b.toHd → Fee o P X D (x.1.c.avk o d x.1.sd) x.1.q z.b ∧ Sh Fm z x.1.q := by
  obtain ⟨p, w, ss⟩ := x
  obtain ⟨_, _, _, _, pr, t⟩ := ok
  have k := append_subset.1 k
  have e := pr
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, _, _, _, _, _, ⟨_, s0⟩, e, _, _, rfl⟩ := e
  obtain ⟨_, u, v⟩ := (cx (F := Fm) c p.t).sign e k.1
  obtain ⟨x, mx, rfl⟩ := mem_map.1 m
  obtain ⟨n, rfl⟩ := u x mx
  rw [n] at v
  refine ⟨_, c.dev (cx c p.t) v, n, rfl, fun z h hd => ⟨?_, sh_of c h ((cx c z.t).dev (cx c p.t) v) hd⟩⟩
  cases w with
  | inl ys => exact let ⟨_, _, _, _, _, s⟩ := pressed c (cx c p.t) h t pr k.1 k.2 (by rw [hd]); s.duty hd
  | inr j => exact fun n e => ⟨fee_call k.1 e, .inl (derived k.2 (t n e))⟩
theorem hon_of (c : Cx o P D) {Ver ad p} {Lg : List (Pf W)} (lg : ∀ x ∈ Lg, x.Ok X Fm d ∧ x.calls X Fm d ⊆ D) (pc : polQ o ad 1 p ⊆ D)
    (hz : ∀ z ∈ Z, Fm.B Sg D z) (n : ¬ Forged o P Ver Lg p (Z.map (·.b))) : Hon o P X D Fm (SgQ o ad 1 Ver D) Z (p.au o ad) := fun y my lo hi s => by
  refine Classical.byContradiction fun u => n ⟨_, mem_map_of_mem my, lo, hi, (s p pc rfl).imp fun k v => ⟨v, fun x mx m => u ?_⟩⟩
  obtain ⟨ks, a, b, e, f⟩ := Pf.run c (lg x mx).1 (lg x mx).2 m
  exact ⟨_, _, ks, a, b, e, fun r hd => r ▸ f y (hz y my) hd⟩
theorem rows_snd (ch : List (Blk W)) : (rows ch).map (·.2) = Safe.bodies ch := by
  induction ch with
  | nil => rfl
  | cons b r ih => simp [rows, ih, Safe.bodies, Function.comp_def]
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
theorem mem_rows {ch : List (Blk W)} {x} (m : x ∈ rows ch) : ∃ b ∈ ch, x.2.leaves ⊆ b.leaves := by
  obtain ⟨b, mb, m⟩ := mem_flatMap.1 (show x.2 ∈ Safe.bodies ch from rows_snd ch ▸ mem_map_of_mem m)
  obtain ⟨y, my, e⟩ := mem_map.1 m
  exact ⟨b, mem_reverse.1 mb, fun _ u => mem_flatMap.2 ⟨y, my, e ▸ u⟩⟩
variable {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)}
/-- SOUND: what the wallet finds is a filed note under au, with its keys -/
theorem found_sound (on : ∀ c, P.off c = false) (fl : Filed o a ch ms) {y} (m : y ∈ X.found o P Hs au vr (rows ch) ms) :
    y.1.au = au ∧ y.2.pk = y.1.pk o P ∧ ∃ l ∈ a.leaves, y.2.cm o ∈ l := by
  have f {x n} (m : x ∈ rows ch) (e : n ∈ x.2.leaves) : ∃ l ∈ a.leaves, n ∈ l := let ⟨b, u, v⟩ := mem_rows m; let ⟨l, s, t⟩ := fl.1 b u; ⟨l, s, t (v e)⟩
  simp only [found, mem_append, mem_map, mem_flatMap, mem_filterMap] at m
  obtain (⟨x, m, rfl⟩ | ⟨b, mb, m⟩) | ⟨_, ⟨r, mr, t⟩, rfl⟩ := m
  · obtain ⟨u, v, w⟩ := got_sound on m
    exact ⟨rfl, w.1, f u (mem_append_left _ (mem_map.2 ⟨_, v, rfl⟩))⟩
  · obtain ⟨_, _, k, ⟨u, p, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨_, _, rfl, e⟩⟩ := (mem_kept on).1 m
    exact ⟨rfl, k, f mb (mem_append_left _ (mem_map.2 ⟨_, mem_of_getElem? p, e.symm⟩))⟩
    all_goals exact ⟨rfl, k, f mb (mem_append_right _ (mem_singleton.2 e))⟩
  · obtain ⟨rfl, t⟩ := (minted_iff on).1 t
    exact ⟨rfl, rfl, by rw [Note.cm, t]; exact fl.2 r mr⟩
variable (o P Hs X a ch ms) in
/-- credited from keys and chain, or found and the chain shows its nullifier -/
def Has (au vr : W) (n : Note W) : Prop := n ∈ X.credit o P Hs au vr a ch ms ∨
  ∃ k, (k, n) ∈ X.found o P Hs au vr (rows ch) ms ∧ a.live o P Hs (k.mkk o P n) = false
theorem has_found (on : ∀ c, P.off c = false) (fl : Filed o a ch ms) {k n} (m : (k, n) ∈ X.found o P Hs au vr (rows ch) ms) : Has o P Hs X a ch ms au vr n := by
  cases e : a.live o P Hs (k.mkk o P n)
  · exact .inr ⟨k, m, e⟩
  · refine .inl (mem_eraseDups.2 (mem_map.2 ⟨_, mem_filter.2 ⟨m, ?_⟩, rfl⟩))
    simpa only [accept, on, e, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] using (found_sound on fl m).2
variable (o P X) in
def full (a : W × W × Nat) : AdF W := X.adr o (X.ik o a.2.1) ((X.pub o a.1 a.2.1 a.2.2).pk o P) a.2.2
variable (o P Hs X a ch ms) in
/-- Of a press (display dp, lines ls, account au, vr) and body b at height t. The fee note and each line with no fingerprint are the account's. Any other line
    is a payment g in the payer's Sent, with the text shown; a listed address with that fingerprint has g under its index, in the record of the
    bodies up to b, unless the KEM fails on its key and the payer's coin for a mined word. -/
def Found (au vr : W) (b : Nat × Body W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) (as : List (W × W × Nat)) : Prop :=
  (∀ n, dp.chg = some n → Has o P Hs X a ch ms au vr (atFee n b.2.fee.toNat)) ∧ dp.outs.length ≤ ls.length ∧ ∀ x ∈ dp.outs.zip ls,
    x.2.fp = zero o ∧ Has o P Hs X a ch ms au vr x.1 ∨ ∃ g, x.2 = X.face o (some g) ∧ x.2.fp ≠ zero o ∧ x.1 = X.note o g ∧
      (b, { g with j := 0 }) ∈ X.walk o P Hs (X.outgoing o P (X.ovk o vr)) (rows ch) ∧ ∀ y ∈ as, 0 < X.q (X.ik o y.2.1) → y.2.2 < 2 ^ 128 →
        x.2.fp = X.fp o (full o P X y).pk (dg o (full o P X y)) →
        (∃ l r, rows ch = l ++ b :: r ∧ (b, { g with j := y.2.2 }) ∈ X.got o P Hs y.1 y.2.1 (l ++ [b])) ∧ Has o P Hs X a ch ms y.1 y.2.1 x.1 ∨
        ∃ u ∈ (Safe.bodies ch).flatMap (·.pairs), X.Fails (X.dk o (X.ik o y.2.1) y.2.2) (o.H DomainTagNumber.sm [X.ovk o vr, x.2.fp, u.1])
theorem found_any (c : Cx o P D) (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch) (fl : Filed o a ch ms)
    {P' Hs' chk sd cd en ln dp ls ss ys as} {N' : Slot o P' Hs'} (c' : Cx o P' D) (ru : Runs o P' X ys chk) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (k : devC N'.sc (cd.avk o d sd) q ++ chkC o P X ys (cd.avk o d sd) (cd.view o sd) q ⊆ D) (ka : as.flatMap (fun y => adrC o X (full o P X y)) ⊆ D)
    (hon : Hon o P X D Fm Sg Z (cd.avk o d sd)) (mz : z ∈ Z) (e : q.hd.m o P = z.b.m o P) :
    Found o P Hs X a ch ms (cd.avk o d sd) (cd.view o sd) (z.t, z.b) dp ls as := by
  obtain ⟨rfl, hd, s, l, m, v⟩ := pressed c c' (H.body z mz).1 ru pr (append_subset.1 k).1 (append_subset.1 k).2 e
  obtain ⟨Z1, Z2, eZ⟩ := append_of_mem mz
  have r : rows ch = (Z1 ++ [z]).map (fun y => (y.t, y.b)) ++ Z2.map fun y => (y.t, y.b) := by simp [← er, eZ]
  have st {g} (p : Paid o P X D _ (cd.view o sd) q z.b g) := r ▸ walk_mono (sent c L H hon eZ hd s p)
  have kp {k n} (u : (k, n) ∈ X.kept o P _ _ z.b _) : Has o P Hs X a ch ms (cd.avk o d sd) (cd.view o sd) n := has_found c.ok.on fl
    (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨(z.t, z.b), er ▸ mem_map_of_mem mz, u⟩)))
  refine ⟨fun n u => ?_, l, fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg c.ok.on t; kp u) fun ⟨g, f, n, p⟩ =>
    ⟨g, f, f ▸ c.nc.ne (p.lnk.2.1 (.head _)), n, st p, fun y my q0 jl ef => ?_⟩⟩
  · obtain t | ⟨_, g, p, t⟩ := v.feeNote c.ok.on u (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm
    · exact let ⟨_, u⟩ := t _; kp u
    · exact kp (t _ 0 (mem_map.2 ⟨_, mem_filter.2 ⟨st p, beq_iff_eq.2 rfl⟩, rfl⟩))
  · rw [f] at ef ⊢
    refine (received (pkOf := fun j => (X.pub o y.1 y.2.1 j).pk o P) c L H hon eZ hd s p q0 jl (fun _ u => ka (mem_flatMap.2 ⟨y, my, u⟩)) ef).imp
      (fun t => ⟨⟨_, _, by rw [r, map_append, append_assoc]; rfl, by rwa [map_append] at t⟩, has_found c.ok.on fl
        (mem_append_left _ (mem_append_left _ (mem_map.2 ⟨_, r ▸ walk_mono t, Prod.ext rfl n.symm⟩)))⟩) fun ⟨w, mw, u, mu, t⟩ =>
      ⟨u, mem_flatMap.2 ⟨_, by rw [← rows_snd, ← er, map_map]; exact mem_map_of_mem mw, mu⟩, t⟩
theorem Pf.tg (t : ∀ t, (Fm.N t).sc.core.Tg) (x : Pf W) : Tg (x.calls X Fm d) := Tg_app.2 ⟨devC_tg (t _).a _ _, by
  have : ∀ au vr j, Tg (derC o au vr j) := fun _ _ _ => by unfold derC keyC; tg
  cases x.2.1 with
  | inr => exact this _ _ _
  | inl => exact Tg_flat fun _ => Tg_app.2 ⟨this _ _ _, Tg_flat fun y => Tg_app.2 ⟨by unfold lnkC batC; tg, by unfold howC adrC batC evC; split <;> tg⟩⟩⟩
end
end LedgerRules.ChainCircuits.FeePay
