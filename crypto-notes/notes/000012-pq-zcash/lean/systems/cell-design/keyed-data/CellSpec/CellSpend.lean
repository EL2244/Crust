import CellSpec.CellState
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField RowChecker Leaf
variable [X : Ctx] (P : Par)
def chainToG (dom : String) (tag : Nat) (m : List Kv) : (n : Nat) → G (D Kv) fun r w => r.e w = chainTo P dom tag (ev w m) n
  | 0 => pure ⟨cd (kd P dom), by sp; simp [chainTo]⟩
  | i+1 => do
    let ⟨s, hs⟩ ← chainToG dom tag m i
    let ⟨r, h⟩ ← hG (ck (chainTweak tag m.length i)) s (m.drop (8 * i)); pure ⟨r, by sp; rw [chainTo, h, hs, ev_len, ev_drop, e_ck]⟩
/-- one ternary node that has cur as a child: the selector is 3 + 15 a + 51 b, and with both bits set cur is every child -/
def node3 (t : Kv) (cur : D Kv) : G (D Kv × D3) fun r w => r.1.e w = h (t.e w) (r.2.1.e w) ((r.2.2.1.e w).l ++ (r.2.2.2.e w).l) ∧
    (cur.e w = r.2.1.e w ∨ cur.e w = r.2.2.1.e w ∨ cur.e w = r.2.2.2.e w) := do
  let a ← bit; let b ← bit; let k ← nd; let p ← nd; let q ← nd
  let ⟨r, hr⟩ ← block t (ck 0x100001b00000040 ^^^ (ck 3 ^^^ a.v.sc 15 ^^^ b.v.sc 51).sc 0x200000000000000) k p q
  let ⟨hc⟩ ← eqd r.2 cur
  pure ⟨(r.1, k, p, q), by
    sp; simp only [e_xor, e_sc, e_ck, a.h w hw, b.h w hw, hc] at hr
    have c : ∀ a b : Bool, let x : K := 0x100001b00000040 ^^^ kmul (3 ^^^ kmul (bitK a) 15 ^^^ kmul (bitK b) 51) 0x200000000000000
      okf 64 27 x ∧ ∀ u < 12, u / 4 = (if a && !b then 1 else if b && !a then 2 else 0) → x.getLsbD (57 + u / 2) := by decide +kernel
    have s := fun u hu x => (hr.2 u hu ((c (a.b w) (b.b w)).2 u hu x)).symm
    refine ⟨hr.1 _ _ (c ..).1, ?_⟩; revert s; cases a.b w <;> cases b.b w <;> intro s
    · exact .inl (D.ext (s 0 (by omega) rfl) (s 1 (by omega) rfl) (s 2 (by omega) rfl) (s 3 (by omega) rfl))
    · exact .inr (.inr (D.ext (s 8 (by omega) rfl) (s 9 (by omega) rfl) (s 10 (by omega) rfl) (s 11 (by omega) rfl)))
    · exact .inr (.inl (D.ext (s 4 (by omega) rfl) (s 5 (by omega) rfl) (s 6 (by omega) rfl) (s 7 (by omega) rfl)))
    · exact .inl (D.ext (s 0 (by omega) rfl) (s 1 (by omega) rfl) (s 2 (by omega) rfl) (s 3 (by omega) rfl))⟩
def climb3 (n : Nat) (leaf : D Kv) : G (D Kv × (Wv → Path)) fun r w => Member n (leaf.e w) (r.2 w) (r.1.e w) := do
  let ⟨g, h⟩ ← trace (α := D Kv × D3) (fun l x y w => y.1.e w = Leaf.h (treeTweak 0 (l + 1)) (y.2.1.e w) ((y.2.2.1.e w).l ++ (y.2.2.2.e w).l) ∧
      (x.1.e w = y.2.1.e w ∨ x.1.e w = y.2.2.1.e w ∨ x.1.e w = y.2.2.2.e w)) (leaf, default) (fun l x => do
    let ⟨r, hr⟩ ← node3 (ck (treeTweak 0 (l + 1))) x.1; pure ⟨r, by sp; rwa [e_ck] at hr⟩) n
  pure ⟨((g n).1, fun w l => let y := (g (l + 1)).2; (y.1.e w, y.2.1.e w, y.2.2.e w)), by
    sp
    have e : ∀ l ≤ n, node3At (leaf.e w) (fun l => ((g (l + 1)).2.1.e w, (g (l + 1)).2.2.1.e w, (g (l + 1)).2.2.2.e w)) l = (g l).1.e w := by
      intro l hl; cases l with
      | zero => rw [h.1]; rfl
      | succ l => exact (h.2 l hl).1.symm
    exact ⟨fun l hl => by rw [e l (by omega)]; exact (h.2 l hl).2, e n (by omega)⟩⟩
def spendG [HB] (root nfa cma : D Kv) : G SO fun r w => let A := r.A w
    r.t.e w = A.t ∧ r.kr.e w = A.kr ∧ r.pa.e w = A.pol P ∧ nn r.val w = A.val ∧ A.val < 2 ^ 51 ∧ r.v'.e w = A.v' ∧
    (1 ≤ A.t.toNat ∧ A.t.toNat ≤ 15 ∧ A.nf P = nfa.e w ∧ A.v.toNat < 2 ^ 51 ∧ A.amt.toNat < 2 ^ 51 ∧ if A.mode then A.v = 0 else A.amt.toNat ≤ A.v.toNat) ∧
    (A.val = 0 ∨ Member P.depth (A.lam P) A.path (root.e w)) ∧ cma.e w = cmOf P A.v' (nfa.e w) A.rcm' A.pk' ∧ A.v'.toNat < 2 ^ 51 := do
  let t ← nw; let kr ← nd; let ⟨pa, hpa⟩ ← HG P "pol" ([ck (n64 P.alg), t] ++ kr.l); let ⟨t1⟩ ← isGe t (ck 1); let ⟨t2⟩ ← below t 4
  let nk ← nd; let ⟨ow, how⟩ ← HG P "ow" (nk.l ++ pa.l); let bl ← nd; let ⟨pk, hpk⟩ ← HG P "pk" (ow.l ++ bl.l)
  let v ← nw; let rho ← nd; let rcm ← nd; let ⟨cm, hcm⟩ ← HG P "cm" ([ck 0, v] ++ rho.l ++ rcm.l ++ pk.l)
  let e ← nd; let ⟨lam, hlam⟩ ← HG P "leaf" (cm.l ++ [e.a, e.b, e.c, e.d])
  let ⟨nf, hnf⟩ ← HG P "nf" (nk.l ++ rcm.l ++ lam.l ++ bl.l); let ⟨n1⟩ ← eqd nf nfa
  let ⟨v1⟩ ← below v 51; let ⟨a1⟩ ← below e.b 51; let ⟨md, hmd⟩ ← asBit e.a; let ⟨m1⟩ ← eqIf md v (ck 0); let ⟨m2⟩ ← geIf md.not v e.b
  let ⟨dd, hdd⟩ ← sub v e.b; let ⟨val, hval⟩ ← selk md dd e.b
  let ⟨rt, hrt⟩ ← climb3 P.depth lam; let ⟨s2⟩ ← zeroOr val rt.1 root
  let v' ← nw; let rcm' ← nd; let pk' ← nd; let ⟨co, hco⟩ ← HG P "cm" ([ck 0, v'] ++ nfa.l ++ rcm'.l ++ pk'.l); let ⟨o1⟩ ← eqd co cma; let ⟨o2⟩ ← below v' 51
  pure ⟨⟨t, val, v', pa, kr, fun w => ⟨t.e w, kr.e w, nk.e w, bl.e w, v.e w, rho.e w, rcm.e w, md.b w, e.b.e w, e.c.e w, e.d.e w, rt.2 w, v'.e w, rcm'.e w, pk'.e w,
      ⟨0, 0, 0, 0⟩, false, false, Z, Z, Z, fun _ => false, fun _ => Z, fun _ => 0⟩⟩, by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, nn, zi, not_b] at *
    have em : e.a.e w = n64 (md.b w).toNat := by rw [← hmd, md.h w hw]; cases md.b w <;> rfl
    rw [em, hcm, hpk, how, hpa] at hlam
    have ev : (val.e w).toNat = if md.b w then (e.b.e w).toNat else (v.e w).toNat - (e.b.e w).toNat := by
      rw [hval]; revert m2; cases md.b w <;> simp; omega
    refine ⟨trivial, trivial, hpa, ev, ?_, trivial, ⟨t1, by omega, by rw [← n1, hnf, hlam]; rfl, v1, a1, ?_⟩, ?_, by rw [← o1, hco]; rfl, o2⟩
    · simp only [Act.val]; split <;> omega
    · revert m1 m2; cases md.b w <;> simp +contextual
    · refine s2.imp (fun z => ?_) fun z => ?_
      · exact ev.symm.trans (by rw [z]; rfl)
      · rw [z, hlam] at hrt; exact hrt⟩
end Cell
