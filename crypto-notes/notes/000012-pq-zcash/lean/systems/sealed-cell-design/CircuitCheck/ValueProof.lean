import SealedCellSteps.SealedCellSteps
import CellSpec.StandardModeGadgets
/-! The checker for the application of the value proof P: it looks up the rows that PRel needs, over keyed BLAKE3. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell
variable [X : Ctx] (P : Cell.Par) (Vf : Dg → Dg → (Nat → K) → Prop)
omit X in theorem climb_node (x p) : ∀ n, SealedCell.climb (real P Vf) nt x p n = Cell.node P x p n
  | 0 => rfl
  | n+1 => by rw [SealedCell.climb, Cell.node, climb_node x p n]; rfl
omit X in theorem real_H (d m) : SealedCell.ev (real P Vf) (d, m) = H P d m := rfl
omit X in theorem real_com2 (d m s) : SealedCell.ev (real P Vf) (com2 (real P Vf) d m s) = Com P d (H P d m) s := rfl
omit X in theorem kind_word : ∀ a b : Bool, (2 ^^^ kmul (bitK a) 256 ^^^ kmul (bitK b) 512 : K) = n64 (2 + 2 ^ 8 * a.toNat + 2 ^ 9 * b.toNat) := by decide +kernel
omit X in theorem sub_word {a b r : K} (h : (r.toNat : Int) = ((a.toNat : Int) - b.toNat) % 2 ^ 64) : r = a - b := by
  apply BitVec.eq_of_toNat_eq; have := b.isLt; rw [BitVec.toNat_sub]; omega
/-- cv(a; s) -/
def cvG (a : Kv) : G (D Kv × MK) fun r w => r.1.e w = SealedCell.ev (real P Vf) (cvQ (real P Vf) (a.e w) (r.2.e w)) := do
  let ⟨r, h⟩ ← comN P "lk" ⟨a, ck 0, ck 0, ck 0⟩
  pure ⟨r, by sp; rw [h, cvQ, real_com]; simp only [D.e, e_ck]⟩
structure ActOut where
  (pol : D Kv) (val v' : Kv)
  A : Wv → SealedCell.Act
/-- clauses S1, S2 and O -/
def noteG [HB] (root nfa cma : D Kv) : G ActOut fun r w => let A := r.A w; let E := real P Vf
    r.pol.e w = A.n.pol ∧ nn r.val w = A.n.val ∧ r.v'.e w = A.v' ∧
    (A.n.nf E = nfa.e w ∧ A.n.v.toNat < 2 ^ 51 ∧ A.n.amt.toNat < 2 ^ 51 ∧ if A.n.mode then A.n.v = 0 else A.n.amt.toNat ≤ A.n.v.toNat) ∧
    (A.n.val = 0 ∨ SealedCell.climb E nt (A.n.lam E) A.path E.depth = root.e w) ∧
    cma.e w = SealedCell.ev E (com2 E "cm" (cmM A.v' (nfa.e w) A.rcm' A.pk') A.s') ∧ A.v'.toNat < 2 ^ 51 := do
  let nk ← nd; let pol ← nd; let ⟨ow0, how0⟩ ← Cell.HG P "ow" (nk.l ++ pol.l); let ⟨ow, how⟩ ← comN P "ow" ow0
  let bl ← nd; let ⟨pk0, hpk0⟩ ← Cell.HG P "pk" (ow.1.l ++ bl.l); let ⟨pk, hpk⟩ ← comN P "pk" pk0
  let v ← nw; let rho ← nd; let rcm ← nd; let ⟨cm0, hcm0⟩ ← Cell.HG P "cm" ([ck 0, v] ++ rho.l ++ rcm.l ++ pk.1.l); let ⟨cm, hcm⟩ ← comN P "cm" cm0
  let e ← nd; let ⟨lam, hlam⟩ ← Cell.HG P "leaf" (cm.1.l ++ [e.a, e.b, e.c, e.d])
  let ⟨k0, hk0⟩ ← prf33 nk lam 0; let ⟨k1, hk1⟩ ← prf33 rcm lam 1; let ⟨k2, hk2⟩ ← prf33 bl lam 2
  let ⟨sn, hsn⟩ ← xof96G (xorK (xorK k0 k1) k2) lam
  let ⟨nf, hnf⟩ ← comW P "nf" lam sn; let ⟨n1⟩ ← eqd nf nfa
  let ⟨v1⟩ ← below v 51; let ⟨a1⟩ ← below e.b 51; let ⟨md, hmd⟩ ← asBit e.a; let ⟨m1⟩ ← eqIf md v (ck 0); let ⟨m2⟩ ← geIf md.not v e.b
  let ⟨dd, hdd⟩ ← sub v e.b; let ⟨val, hval⟩ ← selk md dd e.b
  let ⟨rt, hrt⟩ ← climbG P lam P.depth; let ⟨s2⟩ ← zeroOr val rt.1 root
  let v' ← nw; let rcm' ← nd; let pk' ← nd; let ⟨co0, hco0⟩ ← Cell.HG P "cm" ([ck 0, v'] ++ nfa.l ++ rcm'.l ++ pk'.l)
  let ⟨co, hco⟩ ← comN P "cm" co0; let ⟨o1⟩ ← eqd co.1 cma; let ⟨o2⟩ ← below v' 51
  pure ⟨⟨pol, val, v', fun w => ⟨⟨pol.e w, nk.e w, bl.e w, rho.e w, rcm.e w, v.e w, e.b.e w, e.c.e w, e.d.e w, md.b w, ow.2.e w, pk.2.e w, cm.2.e w⟩,
      (fun t l => t.getD l default) (rt.2 w ++ []), v'.e w, rcm'.e w, pk'.e w, co.2.e w⟩⟩, by
    sp; replace hrt := hrt.2 []; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, nn, zi, not_b, e_xorK] at *
    have em : e.a.e w = n64 (md.b w).toNat := by rw [← hmd, md.h w hw]; cases md.b w <;> rfl
    rw [em, hcm, hcm0, hpk, hpk0, how, how0] at hlam
    have hv : (val.e w).toNat = if md.b w then (e.b.e w).toNat else (v.e w).toNat - (e.b.e w).toNat := by
      rw [hval]; revert m2; cases md.b w <;> simp; omega
    refine ⟨trivial, hv, trivial, ⟨by rw [← n1, hnf, hsn, hk0, hk1, hk2, hlam]; rfl, v1, a1, ?_⟩, ?_, by rw [← o1, hco, hco0]; rfl, o2⟩
    · revert m1 m2; cases md.b w <;> simp +contextual
    · refine s2.imp (fun z => ?_) fun z => ?_
      · exact hv.symm.trans (by rw [z]; rfl)
      · rw [z, hlam] at hrt; rw [climb_node]; exact hrt⟩
/-- clause B -/
def balanceG (u val v' : Kv) : G Kv fun r w => (nn r w + nn v' w) % 2 ^ 64 = (nn u w + nn val w) % 2 ^ 64 ∧ nn r w < 2 ^ 63 := do
  let ⟨s, hs⟩ ← add u val; let ⟨r, hr⟩ ← sub s v'; let ⟨b⟩ ← below r 63
  pure ⟨r, by sp; simp only [zi, nn] at *; exact ⟨by omega, b⟩⟩
/-- The tests of A.3 that the ledger theorems do not use. -/
structure PMore (x : SealedCell.Stmt) (u : PWit) : Prop where
  out : x.first = false → x.out = 0
  last : x.last → x.lkOut = Z
  range : u.u0.toNat < 2 ^ 63 ∧ u.u1.toNat < 2 ^ 63 ∧ u.u2.toNat < 2 ^ 63
def valueG [HB] : G (D Kv × (Wv → SealedCell.Stmt × PWit)) fun r w => let E := real P Vf
    r.1.e w = SealedCell.ev E (r.2 w).1.Q ∧ PRel E (r.2 w).1 (r.2 w).2 ∧ PMore (r.2 w).1 (r.2 w).2 := do
  let first ← bit; let last ← bit; let out ← nw; let f ← many nd 8
  let kind := ck 2 ^^^ first.v.sc 256 ^^^ last.v.sc 512
  let ⟨d, hd⟩ ← Cell.HG P "st" ([kind, out] ++ (f 0).l ++ (f 1).l ++ (f 2).l ++ (f 3).l ++ (f 4).l ++ (f 5).l ++ (f 6).l ++ (f 7).l)
  let e1 ← nw; let e2 ← nw; let ⟨g1, h1⟩ ← cvG P Vf e1; let ⟨g2, h2⟩ ← cvG P Vf e2; let ⟨fg, hfg⟩ ← Cell.HG P "fg" (g1.1.l ++ g2.1.l)
  let ⟨i1⟩ ← eqIfD first fg (f 6); let ⟨i2⟩ ← eqIfD first.not g1.1 (f 6); let ⟨i3⟩ ← eqIf first.not out (ck 0)
  let o := ck 0x4000000000000000; let ⟨st, hst⟩ ← sub o out; let ⟨u0, hu0⟩ ← selk first e1 st; let ⟨r0⟩ ← below u0 63
  let ⟨a0, ha0⟩ ← noteG P Vf (f 0) (f 1) (f 3); let ⟨l1⟩ ← geIf first a0.v' e1; let ⟨l2⟩ ← geIf first a0.v' e2
  let ⟨u1, hu1⟩ ← balanceG u0 a0.val a0.v'
  let ⟨a1, ha1⟩ ← noteG P Vf (f 0) (f 2) (f 4); let ⟨u2, hu2⟩ ← balanceG u1 a1.val a1.v'
  let ⟨rk0, hrk0⟩ ← Cell.HG P "rk" (a0.pol.l ++ a1.pol.l); let ⟨rk, hrk⟩ ← comN P "rk" rk0; let ⟨k1⟩ ← eqd rk.1 (f 5)
  let ⟨z1⟩ ← eqIf last u2 o; let ⟨z2⟩ ← eqIfD last (cd Z) (f 7); let ⟨y, hy⟩ ← cvG P Vf u2; let ⟨z3⟩ ← eqIfD last.not y.1 (f 7)
  pure ⟨(d, fun w => (⟨first.b w, last.b w, out.e w, (f 0).e w, (f 1).e w, (f 2).e w, (f 3).e w, (f 4).e w, (f 5).e w, (f 6).e w, (f 7).e w⟩,
      ⟨a0.A w, a1.A w, u0.e w, u1.e w, u2.e w, e1.e w, e2.e w, g1.2.e w, g2.2.e w, g1.2.e w, y.2.e w, rk.2.e w⟩)), by
    sp; obtain ⟨p0, q0, w0, s0, m0, c0⟩ := ha0; obtain ⟨p1, q1, w1, s1, m1, c1⟩ := ha1
    simp only [kind, o, ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e_xor, e_sc, first.h w hw, last.h w hw, nn, zi, not_b, Bool.not_eq_true'] at *
    refine ⟨?_, ⟨?_, ⟨s0, m0, c0, by rw [← w0, ← q0]; exact hu1.1⟩, ⟨s1, m1, c1, by rw [← w1, ← q1]; exact hu2.1⟩,
      by rw [real_com2, ← k1, hrk, hrk0, p0, p1], ?_⟩, i3, fun z => (z2 z).symm, r0, hu1.2, hu2.2⟩
    · rw [hd, kind_word, SealedCell.Stmt.Q, real_H]
    · dsimp only; split
      · next z =>
        refine ⟨?_, by rw [fgQ, real_H, ← i1 z, hfg, h1, h2], w0 ▸ l1 z, w0 ▸ l2 z⟩
        rw [hu0, if_pos z]; exact sub_word hst
      · next z => rw [← i2 (by simpa using z), h1, hu0, if_neg z]
    · dsimp only; split
      · next z => exact z1 z
      · next z => rw [← z3 (by simpa using z), hy]⟩
end SealedCell.Check
