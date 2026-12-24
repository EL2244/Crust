import CellSpec.CellState
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField RowChecker Leaf
variable [X : Ctx] (P : Par)
def spendG [HB] (root nfa cma : D Kv) : G SO fun r w => let A := r.A w
    r.t.e w = A.t ∧ r.kr.e w = A.kr ∧ r.pa.e w = A.pol P ∧ nn r.val w = A.val ∧ A.val < 2 ^ 51 ∧ r.v'.e w = A.v' ∧
    (1 ≤ A.t.toNat ∧ A.t.toNat ≤ 15 ∧ A.nf P = nfa.e w ∧ A.v.toNat < 2 ^ 51 ∧ A.amt.toNat < 2 ^ 51 ∧ if A.mode then A.v = 0 else A.amt.toNat ≤ A.v.toNat) ∧
    (A.val = 0 ∨ Member P P.depth (A.lam P) A.path (root.e w)) ∧ cma.e w = cmOf P A.v' (nfa.e w) A.rcm' A.srcm' A.pk' ∧ A.v'.toNat < 2 ^ 51 := do
  let t ← nw; let kr ← nd; let ⟨pa, hpa⟩ ← HG P "pol" ([ck (n64 P.alg), t] ++ kr.l); let ⟨t1⟩ ← isGe t (ck 1); let ⟨t2⟩ ← below t 4
  let nk ← nd; let ⟨ow0, how0⟩ ← HG P "ow" (nk.l ++ pa.l); let ⟨ow, how⟩ ← comN P "ow" ow0; let bl ← nd; let ⟨pk0, hpk0⟩ ← HG P "pk" (ow.1.l ++ bl.l); let ⟨pk, hpk⟩ ← comN P "pk" pk0
  let v ← nw; let rho ← nd; let rcm ← nd; let ⟨cm0, hcm0⟩ ← HG P "cm" ([ck 0, v] ++ rho.l ++ rcm.l ++ pk.1.l); let ⟨cm, hcm⟩ ← comN P "cm" cm0
  let e ← nd; let ⟨lam, hlam⟩ ← HG P "leaf" (cm.1.l ++ [e.a, e.b, e.c, e.d])
  let ⟨k0, hk0⟩ ← prf33 nk lam 0; let ⟨k1, hk1⟩ ← prf33 rcm lam 1; let ⟨k2, hk2⟩ ← prf33 bl lam 2; let ⟨sn, hsn⟩ ← xof96G (xorK (xorK k0 k1) k2) lam
  let ⟨nf, hnf⟩ ← comW P "nf" lam sn; let ⟨n1⟩ ← eqd nf nfa
  let ⟨v1⟩ ← below v 51; let ⟨a1⟩ ← below e.b 51; let ⟨md, hmd⟩ ← asBit e.a; let ⟨m1⟩ ← eqIf md v (ck 0); let ⟨m2⟩ ← geIf md.not v e.b
  let ⟨dd, hdd⟩ ← sub v e.b; let ⟨val, hval⟩ ← selk md dd e.b
  let ⟨rt, hrt⟩ ← climbG P lam P.depth; let ⟨s2⟩ ← zeroOr val rt.1 root
  let v' ← nw; let rcm' ← nd; let pk' ← nd; let ⟨co0, hco0⟩ ← HG P "cm" ([ck 0, v'] ++ nfa.l ++ rcm'.l ++ pk'.l); let ⟨co, hco⟩ ← comN P "cm" co0; let ⟨o1⟩ ← eqd co.1 cma; let ⟨o2⟩ ← below v' 51
  pure ⟨⟨t, val, v', pa, kr, fun w => ⟨t.e w, kr.e w, nk.e w, bl.e w, v.e w, rho.e w, rcm.e w, md.b w, e.b.e w, e.c.e w, e.d.e w, (fun t l => t.getD l default) (rt.2 w ++ []), v'.e w, rcm'.e w, pk'.e w,
      ⟨0, 0, 0, 0⟩, false, false, Z, Z, Z, fun _ => false, fun _ => Z, fun _ => 0, ow.2.e w, pk.2.e w, cm.2.e w, co.2.e w⟩⟩, by
    sp; replace hrt := hrt.2 []; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, nn, zi, not_b, e_xorK] at *
    have em : e.a.e w = n64 (md.b w).toNat := by rw [← hmd, md.h w hw]; cases md.b w <;> rfl
    rw [em, hcm, hcm0, hpk, hpk0, how, how0, hpa] at hlam
    have ev : (val.e w).toNat = if md.b w then (e.b.e w).toNat else (v.e w).toNat - (e.b.e w).toNat := by
      rw [hval]; revert m2; cases md.b w <;> simp; omega
    refine ⟨trivial, trivial, hpa, ev, ?_, trivial, ⟨t1, by omega, by rw [← n1, hnf, hsn, hk0, hk1, hk2, hlam]; rfl, v1, a1, ?_⟩, ?_, by rw [← o1, hco, hco0]; rfl, o2⟩
    · simp only [Act.val]; split <;> omega
    · revert m1 m2; cases md.b w <;> simp +contextual
    · refine s2.imp (fun z => ?_) fun z => ?_
      · exact ev.symm.trans (by rw [z]; rfl)
      · rw [z, hlam] at hrt; exact hrt⟩
end Cell
