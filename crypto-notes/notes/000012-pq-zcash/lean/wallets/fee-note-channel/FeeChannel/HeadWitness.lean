import FeeChannel.ListWitness
import FeeChannel.PayerSide
/-! Non-vacuity of exactH, topH, Exact.whole, mineH_any, kernel-checked. B meets a copy of a true payment in a fake block, twice. A is denied every nullifier under
    fake headers, stores a cursor, reads entry 1 only and tests its batons on own heads only. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def bsT := rows taleF.ch
def fakeBs := bsT.take 3 ++ ((bsT.drop 2).take 1).map fun b => (3, b.2)
def ixH (l : List (Rwf Nat)) := fb.indexH kF.o kF.P 1 dgX 1 4 l []
/-- rows of l, second reads from l', lists f, no nullifier -/
def liarH (l l' : List (Rwf Nat)) (f : Nat → Lst) : SrvH Nat :=
  { ixH l with dig := fun w => dgX (f w), lst := fun w => some (f w), nf := fun _ _ => some none, cel := (ixH l').cel, own := (ixH l').own }
def bat? : Ft Nat → Bool | .snt .. => true | .hld _ y => y.2.v < 5 | _ => false
def capH (z : Bool) (x : Ft Nat) := if z && bat? x then 0 else 9
def goH (Q : Par) (sd : Nat) (z : Bool) (h : Nat) := fb.syncH kF.o Q (HS kF) (au sd) (vr sd) 1 dgX (capH z) (fun x _ => z && bat? x) (fun _ => 3) h
def bkH (Q : Par) (sd : Nat) := fb.backH kF.o Q (HS kF) (au sd) (vr sd) 1
def lF := fb.lists kF.o kF.P 1 fakeBs
def b1 := (goH kF.P 2 false 0 (liarH fakeBs fakeBs.reverse fun w => if w = 2 then ((lF w).1, []) else lF w) {}).getD {}
def b2 := (goH kF.P 2 false 0 (liarH fakeBs fakeBs lF) b1).getD {}
def a0 := (goH kF.P 1 false 4 (ixH bsT) (bkH kF.P 1 0 {})).getD {}
def a1 := (goH kF.P 1 true 2 (liarH bsT bsT (fb.lists kF.o kF.P 1 bsT)) {}).getD {}
def a2 := (goH kF.P 1 true 2 (ixH bsT) (bkH kF.P 1 2 a1)).getD {}
def balH (a : WalH Nat) := (((a.S.filter fun x => !a.dead.any (·.2 == x)).filterMap fun | .hld _ y => some y.2 | _ => none).eraseDups).map (·.v.toNat)
theorem lzH {z h x f} (e : (z && bat? x) = true) : min h (capH z x) ≤ f * kF.P.E := by simp [capH, e]
theorem upH {z h : Nat} (l : h ≤ 4) (x : Ft Nat) (t) (a : x.rx = true → t < (4 / 1 + 1) * 1) (b : x.rx = false → t < min h z) : t / kF.P.E < 3 := by
  show t / 2 < 3; cases e : x.rx; have := b e; omega; have := a e; omega
theorem sessH {l l' f tr h z} (a : ∀ b ∈ l ++ l', b.1 < tr → b ∈ bsT) (c : min h (kF.P.x tr * kF.P.E) = 0) (u : h ≤ 4) :
    SessH kF.o kF.P fb 1 1 (capH z) bsT [] tr (liarH l l' f) (fun x _ => z && bat? x) (fun _ => 3) h :=
  ⟨fun _ _ _ e t => by
      obtain ⟨z, m, rfl⟩ := mem_map.1 (mem_of_getElem? e); exact ⟨z, mem_ix.2 ((mem_ix.1 (mem_filter.1 m).1).imp_left fun m => a _ (mem_append_left _ m) t), rfl⟩,
    fun _ _ _ e t => by obtain ⟨z, m, rfl⟩ := mem_map.1 (mem_of_getElem? e); exact ⟨z, a _ (mem_append_left _ (mem_filter.1 m).1) t, rfl⟩, nofun,
    fun _ _ _ e t => by obtain ⟨b, v, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some v; exact ⟨b, a _ (mem_append_right _ (mem_of_find?_eq_some v)) t, beq_iff_eq.1 u, rfl⟩,
    fun _ _ e t => by obtain ⟨b, v, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some v; exact ⟨b, a _ (mem_append_right _ (mem_of_find?_eq_some v)) t, beq_iff_eq.1 u, rfl⟩,
    nofun, fun _ _ _ _ _ _ l => by omega, fun _ _ => lzH, fun x t => upH u x t⟩
def noCol (a : WalH Nat) := a.seen.zipIdx.all fun y => y.1 == fb.lists kF.o kF.P 1 bsT y.2 || dgX y.1 != dgX (fb.lists kF.o kF.P 1 bsT y.2)
local macro "heads_decide" : tactic => `(tactic| tale_decide [noCol, b2, b1, a2, a1, a0, lF, fakeBs, bsT])
theorem headX : (balH b1, balH b2, balH a1, balH a2) = ([30, 20], [30, 20], [90, 7], [7, 3, 24]) ∧
    (∃ w, goH kF.P 2 false 0 (ixH bsT) (bkH kF.P 2 3 b2) = some w ∧ ∃ A g, .rcv 3 A g ∈ w.S ∧ (fb.note kF.o g).v = 10) ∧
    ∃ w, goH kF.P 1 true 2 (ixH bsT) (bkH kF.P 1 4 a2) = some w ∧ ∃ y, .hld 3 y ∈ w.S ∧ y.2.v = 2 := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := taleF) (B := moreF) (t := tF) taleF_bare tF_ok
  have rd := append_subset.1 (append_subset.1 sb).2
  have l1 := lit_any (ms := []) c H er cn.arch.2.1 rd.1 nofun
  have l2 := lit_any (ms := []) c H er cn.arch.2.1 rd.2 nofun
  have nd : (bsT.map (·.2.A kF.o)).Nodup := l1.nd.map_on fun _ m _ m' => A_once c H er m m'
  have tp := taleF_len
  have ex {sd z h tr a} (l : Lit kF.o kF.P (HS kF) fb [] (arch kF.o kF.P (HS kF) taleF.ch) taleF.ch (au sd) (vr sd)) (u : h ≤ 4) (n : noCol a = true)
      (g : StoredH kF.o kF.P (HS kF) fb (au sd) (vr sd) 1 1 dgX (capH z) bsT [] tr a) : ∃ w, goH kF.P sd z h (ixH bsT) (bkH kF.P sd tr a) = some w ∧
      Exact kF.o kF.P (HS kF) fb (au sd) (vr sd) 1 (capH z) bsT [] (fun x _ => z && bat? x) (fun _ => 3) h (bkH kF.P sd tr a) w :=
    (exactH c.ok.on nd (by decide) (fun _ => by simp) (tp ▸ l.td) g (fun _ _ => lzH) fun x t => upH u x t).imp fun _ e => e.imp_right (·.resolve_right fun ⟨i, u, a, b, d⟩ => by
      simpa [b, d] using all_eq_true.1 n (u, i) (mem_zipIdx_iff_getElem?.2 a))
  have k : (taleF.log.all (fun e => e.1 != au 1 || taleF.lg.any fun l => (pressF l).isSome && (pfOf l).2.2.any (·.2 == e.2)) && taleF.lg.all (fun l => (fb.ents kF.o l.1.hd).length ≤ 1 &&
      (l.1.hd.coin != 0 || (l.1.acts true).any fun n => a0.S.any fun | .hld _ y => y.2 == n | _ => false)) &&
    (taleF.lg.any fun l => (pressF l).any fun r => bsT.any fun b => l.1.hd.m kF.o kF.P == b.2.m kF.o kF.P && b.1 == 3 && r.1.ins == l.1.acts true && b.2.coin == l.1.hd.coin &&
      r.1.chg.any (fun n => (atFee n b.2.fee.toNat).v == 2) &&
      (r.1.outs.zip r.2.1).any fun x => x.1.v == 10 && x.2.fp != zero kF.o && x.2.fp == fb.fp kF.o (full kF.o kF.P fb aB).pk (dg kF.o (full kF.o kF.P fb aB))) &&
    (a0.S.all fun x => bsT.all fun b => let Y := fb.sysH kF.o kF.P (HS kF) (au 1) (vr 1); let r := vw kF.o kF.P fb 1 b; !(Y.hit x r && bat? x) ||
      (filed kF.P b).head? == some (fb.wordF kF.o kF.P (HS kF) x (b.1 / kF.P.E)) && a0.S.any fun | .hld t y => !bat? (.hld t y) && Y.hit (.hld t y) r | _ => false) &&
    bsT.all fun b => (bkH kF.P 1 4 a2).S.contains (.own (fb.hed kF.o b))) = true := by heads_decide
  simp only [Option.any_eq_true, any_eq_true, all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true', contains_iff_mem] at k
  obtain ⟨⟨⟨⟨lg, ld⟩, l, ml, r, pr, b, mb, ⟨⟨⟨⟨e, t⟩, ei⟩, ec⟩, n, en, vn⟩, x, mx, ⟨v, nz⟩, ef⟩, sd⟩, st⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ show b ∈ rows taleF.ch from mb)
  have sc {l} (m : l ∈ taleF.lg) : callsF l ⊆ calls kF moreF taleF.toScn := fun _ q => sb (mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨l, m, q⟩)))
  have le {l r} (m : l ∈ taleF.lg) (p : pressF l = some r) : Lead kF.o kF.P fb 1 l.2 (au 1) (vr 1) l.1 := let ⟨_, _, u, _⟩ := press_inv p; lead_all c.ok.on u (ld l m).1
  have hon : HonV kF.o kF.P fb (calls kF moreF taleF.toScn) (Log kF.o kF.P fb 1 (taleF.lg.map (·.1))) FF (· ∈ taleF.log) Z (au 1) := fun y my lo hi s => by
    obtain ⟨l, ml, p, u, mu, e⟩ := (lg _ s).resolve_left (· rfl)
    obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
    obtain ⟨ks, a, b, q, f⟩ := Pf.run (Fm := FF) (X := fb) (d := 1) (x := pfOf l) c ⟨_, none, r.1, r.2.1, by rw [pfOf, p]; exact p, fun _ _ _ _ => id⟩ (sc ml) mu
    refine ⟨_, _, ks, a, b, q.trans e, fun _ hd => (f y (H.body y my).1 hd).imp_left fun f n en => ⟨(f n en).1, .inr ?_⟩⟩
    have kc := append_subset.1 (sc ml)
    obtain ⟨_, _, _, _, m, v⟩ := pressed (N' := NS kF) c c (H.body y my).1 (fun _ _ _ _ => id) p kc.1 kc.2 (congrArg (Hd.m _ _) hd)
    exact (led (N' := NS kF) c fb_law c (H.body y my).1 p kc.1 kc.2 hd (le ml p) v.prs en).imp (fun ⟨_, _, _, d⟩ => d)
      fun ⟨g, ⟨pd, fs⟩, u, _⟩ => ⟨_, g, _, ⟨pd, mem_map_of_mem ml, v.mark, fs⟩, (show l.1.hd = _ from hd) ▸ u⟩
  refine ⟨by heads_decide, ?_, ?_⟩
  · obtain ⟨w, ew, p⟩ := ex (h := 0) (tr := 3) (a := b2) l2 (by decide) (by heads_decide) (.sess (.sess (.born (l := []) nofun) (sessH (by heads_decide) rfl (by decide))
      (.of (some_getD (x := goH kF.P 2 false 0 _ {}) (by heads_decide)))) (sessH (by heads_decide) rfl (by decide)) (.of (some_getD (x := goH kF.P 2 false 0 _ b1) (by heads_decide))))
    obtain ⟨g, p1, p2, _⟩ := (topH (found_anyV (ms := []) (as := [aB]) (N' := NS kF) c fb_law H er (PS.filed_chain cn) c (fun _ _ _ _ => id) pr (sc ml)
      (fun _ q => sb (mem_append_left _ (mem_append_right _ (by simpa using q)))) hon mz e) (.head _) (by decide) (by decide) p x mx nz ef).resolve_right fun ⟨_, _, bad⟩ => toy_ok _ _ bad
    exact ⟨w, ew, _, g, t ▸ p1, p2 ▸ v⟩
  · obtain ⟨w0, e0, p0⟩ := ex (z := false) (h := 4) (tr := 0) l1 (by decide) rfl (.born (h := 0) (l := []) nofun)
    cases (show a0 = w0 from congrArg (·.getD {}) e0)
    have all {x} r := (p0.whole (x := x) c.ok.on (tp ▸ l1.td) (Nat.zero_le _) (fun _ => .inl (by decide)) nofun nofun r).1
    have held {l} (m : l ∈ taleF.lg) := (ld l m).2.imp_right fun ⟨n, i, x, u, v⟩ => show ∃ t y, RcH kF.o kF.P (HS kF) fb (au 1) (vr 1) 1 bsT [] (.hld t y) ∧ y.2 ∈ l.1.acts true by
      cases x <;> first | exact ⟨_, _, p0.tru _ u, beq_iff_eq.1 v ▸ i⟩ | cases v
    have g1 : StoredH kF.o kF.P (HS kF) fb (au 1) (vr 1) 1 1 dgX (capH true) bsT [] 2 a1 :=
      .sess (.born (l := []) nofun) (sessH (by simp +contextual) rfl (by decide)) (.of (some_getD (x := goH kF.P 1 true 2 _ {}) (by heads_decide)))
    obtain ⟨w, ew, p⟩ := ex (h := 2) (tr := 4) (a := a2) l1 (by decide) (by heads_decide) (.sess (g1.fork (h := 2) (by decide)) (sess_index (fun _ _ => lzH) fun x t => upH (by decide) x t)
      (.of (some_getD (x := goH kF.P 1 true 2 _ _) (by heads_decide))))
    obtain ⟨y, q⟩ := ((mineH_any (N' := NS kF) c fb_law H er rd.1 l1 c (fun _ _ _ _ => id) pr rfl rfl (sc ml) (le ml pr) hon mz e ((held ml).imp (ec ▸ ·) (ei ▸ ·))).2.1 n en).resolve_right
      fun ⟨_, _, _, _, _, _, _, _, _, m, hd, z0, no, _⟩ => by
        obtain ⟨l, ml, rfl⟩ := mem_map.1 m
        exact (held ml).elim (· ((congrArg Hd.coin hd).trans z0)) fun ⟨_, _, r, i⟩ => no _ _ r i
    refine ⟨w, ew, _, t ▸ (p.whole c.ok.on (tp ▸ l1.td) (Nat.min_le_right ..) (fun _ => .inl (by decide)) (fun _ _ _ y m => ?_) (fun x r b mb u z => ?_) q).1, vn⟩
    · obtain ⟨x, _, e⟩ | ⟨b, u, _, e⟩ := rcH_sound c.ok.on (p.tru _ m)
      · cases x <;> cases e
      · exact e ▸ st b u
    · obtain ⟨s1, y, s2, s3⟩ := (sd x (all r) b mb).resolve_left (by rw [u, show bat? x = true from z]; decide)
      cases y <;> first | exact ⟨s1, .inr ⟨_, _, p0.tru _ s2, by simpa using (Bool.and_eq_true_iff.1 s3).1, (Bool.and_eq_true_iff.1 s3).2⟩⟩ | cases s3
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.headX
