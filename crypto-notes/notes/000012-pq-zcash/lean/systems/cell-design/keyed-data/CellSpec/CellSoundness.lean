import CellSpec.CellActions
import CellSpec.HighRows
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField RowChecker Leaf
variable [X : Ctx] (P : Par)
theorem link_eq (c : CS) {w} (hw : V w) (i : c.Inv w) (s : Dg) :
    H P "lk" (s.l ++ ([c.u.e w, c.c0.e w, c.c1.e w, (c.opn.v ^^^ c.need ^^^ c.last).e w] ++ (c.pol.e w).l)) = link P s (c.s w) := by
  obtain ⟨-, a, b, d, e⟩ := i; simp only [nn] at *
  simp only [link, CS.s, scW_l, e_xor, c.opn.h w hw, nn]
  rw [flags _ (c.need.e w) (c.last.e w) ((c.need.e w).toNat / 2 ^ 8) ((c.last.e w).toNat / 2 ^ 16) (by omega) (by omega) (by omega), ← n64_of _ _ rfl]; rfl
def cellG [HB] (Γ : Gd) : G (Stmt Kv × (Wv → Wit)) fun r w => Accept P (Γ.Sat X.BS) (fun j => w (X.o + j)) (r.1.v w) (r.2 w) := do
  let a ← nd; let pb ← nw; let f ← many nd 8; let s0 ← nw; let s1 ← nw
  let x : Stmt Kv := ⟨ck (n64 P.kind), a.a, a.b, a.c, a.d, pb, f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, s0, s1⟩
  let ⟨d, hd⟩ ← chainToG P "stmt" 1 x.l 5
  let ⟨x1⟩ ← isLt x.i x.m; let ⟨x2⟩ ← isLt x.m (ck 2049); let ⟨x3⟩ ← isLt x.h (ck 4294967232); let ⟨x4⟩ ← below x.phi 51
  let ⟨y, hy⟩ ← add x.pub (ck 0x7ffffffffffff); let ⟨x5⟩ ← isLt y (ck 0xfffffffffffff)
  let ⟨first, hf⟩ ← ltN x.i (ck 1); let ⟨i1, hi1⟩ ← add x.i (ck 1); let ⟨more, hm⟩ ← ltN i1 x.m; let ⟨dl, hdl⟩ ← add x.h (ck 64); let ⟨dm, hdm⟩ ← add x.h (ck 1216)
  let sa ← nd; let l ← nd; let pol ← nd; let ⟨lk, hlk⟩ ← HG P "lk" (sa.l ++ ([l.a, l.b, l.c, l.d] ++ pol.l)); let ⟨n1⟩ ← eqIfD first.not lk x.lkIn; let ⟨n2⟩ ← eqIfD first (cd Z) x.lkIn
  let o := ck 0x4000000000000000; let ⟨u0, hu0⟩ ← sub o x.pub; let ⟨n3⟩ ← eqIf first u0 l.a
  let ⟨n4⟩ ← eqIf first l.b (ck 0); let ⟨n5⟩ ← eqIf first l.c (ck 0); let ⟨n6⟩ ← eqIf first l.d (ck 0); let ⟨n7⟩ ← eqIfD first pol (cd Z)
  let ⟨r1⟩ ← below l.a 63; let ⟨r2⟩ ← below l.b 56; let ⟨r3⟩ ← below l.c 51
  let ⟨op, hop⟩ ← fldG l.d 0 1; let ⟨nd', hnd⟩ ← fldG l.d 8 8; let ⟨la, hla⟩ ← fldG l.d 16 8; let ⟨r4⟩ ← eqk l.d (op ^^^ nd' ^^^ la)
  let c0 : CS := ⟨l.a, l.b, l.c, nd', la, pol, ⟨op, fun w => op.e w == 1, fun w hw => by
    have : nn op w = 0 ∨ nn op w = 1 := by have := hop w hw; omega
    rcases this with e | e <;> rw [n64_of _ _ e] <;> rfl⟩⟩
  let ⟨c1, h1⟩ ← actG P Γ x 0 x.nf0 x.cm0 first (dl.sc (.twoPow 64 24)) (dm.sc (.twoPow 64 24)) c0
  let ⟨c2, h2⟩ ← actG P Γ x 1 x.nf1 x.cm1 first (dl.sc (.twoPow 64 24)) (dm.sc (.twoPow 64 24)) c1.1
  let ⟨e1⟩ ← eqIf more.not c2.1.u o; let ⟨e2⟩ ← nand more.not c2.1.opn; let ⟨e3⟩ ← eqIfD more.not (cd Z) x.lkOut
  let so ← nd; let ⟨lo, hlo⟩ ← HG P "lk" (so.l ++ ([c2.1.u, c2.1.c0, c2.1.c1, c2.1.opn.v ^^^ c2.1.need ^^^ c2.1.last] ++ c2.1.pol.l)); let ⟨e4⟩ ← eqIfD more lo x.lkOut
  let sim ← bit; let out ← nd; let ⟨q1⟩ ← eqIfD sim.not out d; let t0 ← nd; let t1 ← nd; let ⟨ty, hty⟩ ← HG P "td" (t0.l ++ t1.l); let ⟨q2⟩ ← eqIfD sim ty (cd Z)
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) out; let ⟨u5⟩ ← eqk (vr (X.o + 5)) (ck (n64 P.id)); let ⟨u6⟩ ← eqk (vr (X.o + 6)) (ck 0); let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  pure ⟨(x, fun w => ⟨c0.s w, c1.1.s w, c2.1.s w, c1.2 w, c2.2 w, sa.e w, so.e w, t0.e w, t1.e w⟩), by
    sp
    have xk : (x.v w).kind = n64 P.kind := e_ck ..
    have hd : d.e w = Hstmt P (x.v w).l := by rw [hd, Hstmt, show ev w x.l = (x.v w).l from rfl, show ((x.v w).l.length + 7) / 8 = 5 by simp [Stmt.l, D.l]]
    have I0 : c0.Inv w := by simp only [CS.Inv, c0, nn] at *; omega
    have k0 := link_eq P c0 hw I0 (sa.e w)
    have es : c0.s w = ⟨nn l.a w, op.e w == 1, scW (l.b.e w) (l.c.e w), pol.e w, nn nd' w / 2 ^ 8, nn la w / 2 ^ 16⟩ := rfl
    replace k0 : lk.e w = link P (sa.e w) (c0.s w) := by rw [← k0, hlk]; simp only [ev_app, ev_l, ev_cons, ev_nil, r4]; rfl
    clear_value x c0
    simp only [o, ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e_vr, e_sc, nn, zi, not_b, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Bool.not_eq_true', Nat.reducePow, Nat.reduceMod] at x1 x2 x3 x4 hy x5 hf hi1 hm hdl hdm n1 n2 hu0 n4 n5 n6 n7 e1 e2 e3 hlo q1 hty q2 u5 u6 u7 hop hnd hla
    have dl' : nn (dl.sc (.twoPow 64 24)) w = (nn x.h w + 64) * 2 ^ 24 := by simp only [nn, e_sc]; rw [sc_nat _ 24 (by omega) (by omega)]; omega
    have dm' : nn (dm.sc (.twoPow 64 24)) w = (nn x.h w + 1216) * 2 ^ 24 := by simp only [nn, e_sc]; rw [sc_nat _ 24 (by omega) (by omega)]; omega
    have h1 := h1 (by omega) (by simp only [nn]; omega) hf dl' dm' I0
    have h2 := h2 (by omega) (by simp only [nn]; omega) hf dl' dm' h1.2
    have pe := BitVec.toInt_eq_toNat_cond (x.pub.e w); have := (x.pub.e w).isLt
    refine ⟨⟨⟨xk, x1, ?_, ?_, x4, ?_⟩, ?_, h1.1, h2.1, ?_⟩, ?_, u5, u6, u7⟩
    · simp only [Stmt.v]; omega
    · simp only [Stmt.v]; omega
    · simp only [Stmt.v]; split at pe <;> omega
    · split
      · next z =>
        simp only [Stmt.v] at z ⊢
        have f : first.b w = true := by rw [hf, z]; rfl
        rw [n3 f] at hu0; rw [n6 f] at hop hnd hla
        refine ⟨(n2 f).symm, by rw [es]; simp only [nn]; split at pe <;> omega, ?_⟩
        rw [es, n4 f, n5 f, n7 f, n64_of _ _ hop]; simp [nn, hnd, hla, scW]
      · next z =>
        simp only [Stmt.v] at z ⊢
        have f : first.b w = false := by rw [hf]; exact decide_eq_false fun c => z (n64_of _ 0 (by omega))
        refine ⟨(n1 f).symm.trans k0, ?_⟩; rw [es]; simp only [State.ok, Scope.ok, scW, nn]; omega
    · split
      · next z =>
        simp only [Stmt.v] at z ⊢
        have f : more.b w = false := by rw [hm]; simp; omega
        exact ⟨congrArg BitVec.toNat (e1 f), e2 f, (e3 f).symm⟩
      · next z =>
        simp only [Stmt.v] at z ⊢
        have f : more.b w = true := by rw [hm]; simp; omega
        exact (e4 f).symm.trans (hlo.trans (link_eq P _ hw h2.2 _))
    · simp only [vd, D.e, e_vr] at u1; revert q1 q2; cases sim.b w <;> intro q1 q2
      · exact .inl (u1.trans ((q1 rfl).trans hd))
      · exact .inr (hty.symm.trans (q2 rfl))⟩
omit X
/-- cols and find are untrusted; the result is the extractor -/
def check (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (Γ : Gd) : Except String ((Wv → Stmt K × Wit) × Leaf.St) :=
  ((@cellG ⟨o, zb, cap, R, cols, find, Full, true⟩ P (@HB.mk ⟨o, zb, cap, R, cols, find, Full, true⟩ hi_sound) Γ).run ⟨0, zb + 1, zb, .replicate R.size false⟩).map fun r => (fun w => (r.1.1.1.v w, r.1.1.2 w), r.2)
/-- If the checker accepts the glue rows g, every assignment with constant 1, all rows of the block (Full) in blocks zb..cap-1 and the glue rows
satisfies the keyed-data mode's cell relation on values computed from w by ex, with Vf = "the rows Γ of one signature gadget hold on (ak, msg)". -/
theorem cell_sound {o zb cap g cols find Γ ex s} (h : check P o zb cap (tableK g) cols find Γ = .ok (ex, s)) (w : Wv) (h1 : w o = 1#64)
    (hb : ∀ b, zb ≤ b → b < cap → Full (blk w b)) (hg : g.Sat w) : Accept P (Γ.Sat Full) (fun j => w (o + j)) (ex w).1 (ex w).2 := by
  unfold check at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r => cases h; exact r.1.2 w ⟨h1, fun b p q => .of (hb b p q).1, tableK_holds hg, hb⟩
end Cell
#print axioms Cell.cell_sound
