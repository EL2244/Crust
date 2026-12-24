import CellSpec.CellSpend
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField RowChecker Leaf
variable [X : Ctx] (P : Par)
def capG (j : Nat) (first : Bit) (phi cap v : Kv) : C fun w => j = 0 → first.b w → nn phi w ≤ nn cap w ∧ nn cap w ≤ nn v w :=
  if hj : j = 0 then do let ⟨a⟩ ← geIf first cap phi; let ⟨b⟩ ← geIf first v cap; pure ⟨by sp; exact fun _ f => ⟨a f, b f⟩⟩ else pure ⟨fun _ _ a => absurd a hj⟩
def actG [HB] (Γ : Gd) (x : Stmt Kv) (j : Nat) (nfa cma : D Kv) (first : Bit) (dl dm : Kv) (c : CS) : G (CS × (Wv → Act)) fun r w =>
    j < 2 → nn x.i w < 2048 → first.b w = decide (nn x.i w < 1) → nn dl w = (nn x.h w + 64) * 2 ^ 24 → nn dm w = (nn x.h w + 1216) * 2 ^ 24 → c.Inv w →
    Step P (Γ.Sat X.BS) (x.v w) (2 * nn x.i w + j) (nfa.e w) (cma.e w) (r.2 w) (c.s w) (r.1.s w) ∧ r.1.Inv w := do
  let a := x.i.sc (.twoPow 64 1) ^^^ ck (n64 j)
  let ⟨s, hs⟩ ← spendG P x.root nfa cma
  let g0 ← nw; let g1 ← nw; let ⟨ms, hms⟩ ← HG P "msg" (x.sh.l ++ [g0, g1]); let ⟨k0⟩ ← eqIf c.opn g0 c.c0; let ⟨k1⟩ ← eqIf c.opn g1 c.c1; let ⟨r0⟩ ← below g0 56; let ⟨r1⟩ ← below g1 51
  let ⟨lo, hlo⟩ ← fldG g0 0 12; let ⟨hi, hhi⟩ ← fldG g0 12 12; let ⟨dd, hdd⟩ ← fldG g0 24 32; let sw ← bit
  let ⟨a1⟩ ← eqIf c.opn.not lo a; let ⟨a2⟩ ← imp c.opn.not sw; let a12 := a.sc (.twoPow 64 12); let ⟨a3⟩ ← isGe hi a12; let ⟨a4⟩ ← isGe dd dl; let ⟨a5⟩ ← isGe dm dd
  let ⟨a6⟩ ← capG j first x.phi g1 s.v'
  let ⟨b1⟩ ← eqIf sw c.need (ck 0); let ⟨b2⟩ ← eqIfD sw.not s.pa c.pol; let ⟨n1, hn1⟩ ← selk sw c.need (s.t.sc (.twoPow 64 8)); let ⟨l1, hl1⟩ ← gate sw.not c.last
  let act ← bit; let ak ← ncd; let uw ← nd; let ⟨p0, hp0⟩ ← HG P "pl" ((vrd ak).l ++ uw.l); let mp ← ncd; let ⟨ρ, vf⟩ ← gadG Γ ak mp; let ⟨c1⟩ ← eqIfD act (vrd mp) ms
  let ⟨p1, hp1⟩ ← keyG P 0 p0; let ⟨p2, hp2⟩ ← keyG P 1 p1.2.2; let ⟨p3, hp3⟩ ← keyG P 2 p2.2.2; let ⟨p4, hp4⟩ ← keyG P 3 p3.2.2; let ⟨c2⟩ ← eqIfD act p4.2.2 s.kr
  let ix := ck 0 ^^^ p1.1.v.sc (.twoPow 64 16) ^^^ p2.1.v.sc (.twoPow 64 17) ^^^ p3.1.v.sc (.twoPow 64 18) ^^^ p4.1.v.sc (.twoPow 64 19)
  let ⟨c3⟩ ← geIf act n1 (ck 1); let ⟨c4⟩ ← geIf act ix l1; let ⟨nx, hnx⟩ ← add ix (ck 65536); let ⟨l2, hl2⟩ ← selk act l1 nx; let ⟨n2, hn2⟩ ← sub n1 (act.v.sc 256)
  let ⟨op, hop⟩ ← ltN a12 hi; let ⟨d1⟩ ← eqIf op.not n2 (ck 0)
  let ⟨e0, he0⟩ ← gate op g0; let ⟨e1, he1⟩ ← gate op g1; let ⟨e2, he2⟩ ← seld op (cd Z) s.pa; let ⟨e3, he3⟩ ← gate op l2
  let ⟨u1, hu1⟩ ← add c.u s.val; let ⟨u2, hu2⟩ ← sub u1 s.v'; let ⟨u3⟩ ← below u2 63
  pure ⟨(⟨u2, e0, e1, n2, e3, e2, op⟩, fun w => { s.A w with
      sc := scW (g0.e w) (g1.e w), sw := sw.b w, act := act.b w, ak := (vrd ak).e w, uw := uw.e w, msg := (vrd mp).e w,
      bit := fun l => [p1.1.b w, p2.1.b w, p3.1.b w, p4.1.b w].getD l false, sib := fun l => [p1.2.1 w, p2.2.1 w, p3.2.1 w, p4.2.1 w].getD l Z, sig := fun c => w (ρ c) }), by
    sp; intro hj hi' hf hdl hdm ⟨i1, i2, i3, i4, i5⟩; obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hs
    have ea : nn a w = 2 * nn x.i w + j := by
      simp only [a, nn, e_xor, e_sc, e_ck] at *; rw [n64_of _ _ (sc_nat (x.i.e w) 1 (by omega) (by omega))]; exact idx2 _ hi' _ hj
    have ea12 : nn a12 w = (2 * nn x.i w + j) * 2 ^ 12 := by rw [← ea]; simp only [a12, nn, e_sc] at *; exact sc_nat _ 12 (by omega) (by omega)
    have eix : nn ix w = ((p1.1.b w).toNat + 2 * (p2.1.b w).toNat + 4 * (p3.1.b w).toNat + 8 * (p4.1.b w).toNat) * 2 ^ 16 := by
      simp only [ix, nn, e_xor, e_sc, e_ck, Bit.h _ w hw]; exact idx4 ..
    have et : nn (s.t.sc (.twoPow 64 8)) w = (s.A w).t.toNat * 2 ^ 8 := by simp only [nn, e_sc, s1]; exact sc_nat _ 8 (by omega) (by omega)
    have eact : nn (act.v.sc 256) w = (act.b w).toNat * 256 := by simp only [nn, e_sc, act.h w hw]; cases act.b w <;> decide +kernel
    have esc : ∀ A : Act, A.sc = scW (g0.e w) (g1.e w) → scOf A (c.s w) = scW (g0.e w) (g1.e w) := by
      intro A e; simp only [scOf, CS.s, e]; split
      · next o => rw [k0 o, k1 o]
      · rfl
    have ib : (p1.1.b w).toNat + 2 * (p2.1.b w).toNat + 4 * (p3.1.b w).toNat + 8 * (p4.1.b w).toNat < 16 := by
      cases p1.1.b w <;> cases p2.1.b w <;> cases p3.1.b w <;> cases p4.1.b w <;> decide
    replace a1 := fun o => congrArg BitVec.toNat (a1 o); replace b1 := fun o => congrArg BitVec.toNat (b1 o); replace d1 := fun o => congrArg BitVec.toNat (d1 o)
    replace hn1 := congrArg BitVec.toNat hn1; replace hl1 := congrArg BitVec.toNat hl1; replace hl2 := congrArg BitVec.toNat hl2; have he3' := congrArg BitVec.toNat he3
    clear_value a a12 ix
    simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, nn, zi, not_b, apply_ite BitVec.toNat, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Bool.not_eq_true', s6] at *
    generalize hI : (p1.1.b w).toNat + 2 * (p2.1.b w).toNat + 4 * (p3.1.b w).toNat + 8 * (p4.1.b w).toNat = I at *
    have N1 : (n1.e w).toNat = (if sw.b w then (s.A w).t.toNat else (c.need.e w).toNat / 2 ^ 8) * 2 ^ 8 ∧ (n1.e w).toNat < 2 ^ 16 := by rw [hn1]; split <;> omega
    have L1 : (l1.e w).toNat = (if sw.b w then 0 else (c.last.e w).toNat / 2 ^ 16) * 2 ^ 16 ∧ (l1.e w).toNat < 2 ^ 24 := by rw [hl1]; cases sw.b w <;> simp <;> omega
    generalize hN : (if sw.b w then (s.A w).t.toNat else (c.need.e w).toNat / 2 ^ 8) = N at N1
    generalize hL : (if sw.b w then 0 else (c.last.e w).toNat / 2 ^ 16) = L at L1
    have N2 : (n2.e w).toNat = (if act.b w then N - 1 else N) * 2 ^ 8 ∧ (n2.e w).toNat < 2 ^ 16 := by rw [eact] at hn2; revert c3 hn2; cases act.b w <;> simp <;> omega
    have L2 : (l2.e w).toNat = (if act.b w then I + 1 else L) * 2 ^ 16 ∧ (l2.e w).toNat < 2 ^ 24 := by rw [hl2]; split <;> omega
    refine ⟨⟨s7, s8, s9, ?_, ?_, ⟨vf, fun o => ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [esc _ rfl]; simp only [scW, Scope.ok, CS.s, Stmt.v]
      refine ⟨fun o => ⟨by omega, by have := a1 o; omega, a2 o⟩, by omega, by omega, by omega, fun z => a6 (by omega) (by rw [hf]; simp; omega)⟩
    · simp only [CS.s, nn]; split
      · next o => have := b1 o; omega
      · next o => exact s3.symm.trans (b2 (by simpa using o))
    · have := c3 o; have := c4 o
      refine ⟨lt_of_lt_of_eq (by omega : 0 < N) hN.symm, by rw [esc _ rfl, scW_l]; exact (c1 o).trans hms, ?_, lt_of_eq_of_lt hL (lt_of_lt_of_eq (by omega : L < I + 1) (congrArg (· + 1) hI.symm))⟩
      refine Eq.trans ?_ ((c2 o).trans s2); rw [hp4, hp3, hp2, hp1, hp0]; rfl
    · rw [esc _ rfl]
      have q1 : ∀ A : Act, A.sw = sw.b w → A.act = act.b w → A.t = (s.A w).t → need2 A (c.s w) = if act.b w then N - 1 else N := by
        intro A e1 e2 e3; simp only [need2, need1, e1, e2, e3, CS.s, nn, hN]
      have q2 : ∀ A : Act, A.sw = sw.b w → A.act = act.b w → A.idx = I → last2 A (c.s w) = if act.b w then I + 1 else L := by
        intro A e1 e2 e3; simp only [last2, last1, e1, e2, e3, CS.s, nn, hL]
      rw [q1 _ (by rfl) (by rfl) (by rfl), q2 _ (by rfl) (by rfl) (by exact hI)]; split
      · next z =>
        have o : op.b w = false := by rw [hop]; simp only [scW] at z; simp; omega
        have := d1 o; refine ⟨by omega, ?_⟩; simp only [CS.s, nn, he0, he1, he2, he3, o, this]; simp [scW]
      · next z =>
        have o : op.b w = true := by rw [hop]; simp only [scW] at z; simp; omega
        simp only [CS.s, nn, he0, he1, he2, he3, o, if_true, State.mk.injEq, true_and]
        refine ⟨?_, by omega, by omega⟩; split
        · exact s3
        · next o => exact b2 (by simpa using o)
    · show (u2.e w).toNat + (s.A w).v'.toNat = (c.u.e w).toNat + (s.A w).val ∧ (u2.e w).toNat < _; omega
    · simp only [CS.Inv, nn, he3']; split <;> omega⟩
end Cell
