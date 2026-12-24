import LinkProofs.FundArithmetic
import LinkProofs.ListTestGather
/-! Gadgets of the funds rows. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
theorem lec_ok (o : X.Ok y) {a c} : Sp (lec X a c) fun _ => nt y a ≤ c.toNat := (le_ok o).mono fun _ h => by rwa [ev_k o] at h
theorem c2 (w : Wd X y E C) {t} {a b o : Dv} {n} (h : Cl X y t [a.val y, b.val y] (o.val y)) (hb : b.val y = n)
    (ht : ∀ a e, frame (t, [a, e]) = some [swap a, e] := by exact fun _ _ => rfl) : Hs E C t [a.w y, n] (o.w y) := h.hs w (by rw [ht, sw, hb])
theorem c3 (w : Wd X y E C) {a b c o : Dv} {n} (h : Cl X y .st [a.val y, b.val y, c.val y] (o.val y)) (hb : b.val y = n) : Hs E C .st [a.w y, n, c.w y] (o.w y) :=
  h.hs w (by rw [fr_st, sw, sw, hb])
theorem c4 (w : Wd X y E C) {t} {a b c d o : Dv} {n} (h : Cl X y t [a.val y, b.val y, c.val y, d.val y] (o.val y)) (hb : c.val y = n)
    (ht : ∀ a b c d, frame (t, [a, b, c, d]) = some [swap a, swap b, c, swap d] := by exact fun _ _ _ _ => rfl) : Hs E C t [a.w y, b.w y, n, d.w y] (o.w y) :=
  h.hs w (by rw [ht, sw, sw, sw, hb])
theorem s0_ok (w : Wd X y E C) {e} : Sp (h1 X .s0 [int e]) fun r => Hs E C .s0 [num (nt y e)] (r.w y) := (h1_cl w.toOk).mono fun _ h => h.hs w (by rw [fr_s0, ← val_intA]; rfl)
theorem nf_ok (w : Wd X y E C) {mk e} : Sp (h1 X .nf [mk, int e]) fun r => Ok E C (nf (mk.w y) (nt y e)) (r.w y) :=
  (h1_cl w.toOk).mono fun _ h => ok_h.mpr (c2 w h (val_intA _))
theorem top_cons {x : W} {p l} : topOf y x (p :: l) = topOf y (p.2.2.2.val y) l := by simp only [topOf, List.foldl_cons]
theorem pick_top : ∀ (p : List (Form × Dv × Dv × Dv)) (x : Dv) (j : Nat), j ≤ p.length → (x :: outs p)[j]!.val y = topOf y (x.val y) (p.take j)
  | _, _, 0, _ => by rw [List.take_zero, List.getElem!_cons_zero]; rfl
  | q :: p, _, j + 1, h => by rw [List.take_succ_cons, top_cons, List.getElem!_cons_succ]; exact pick_top p _ j (Nat.le_of_succ_le_succ h)
theorem last_top : ∀ (p : List (Form × Dv × Dv × Dv)) (x : Dv), ((outs p).getLastD x).val y = topOf y (x.val y) p
  | [], _ => rfl
  | q :: p, _ => by rw [top_cons, ← last_top p, outs, List.map_cons, List.getLastD_cons]; rfl
theorem up_ok (w : Wd X y E C) {t x n} (ht : plain t 2 = true := by rfl) : Sp (up X t x n) fun r =>
    ∃ i s, s.length ≤ n ∧ ev y r.1 = .ofNat 64 s.length ∧ Ok E C (path t (x.w y) i s) (r.2.w y) :=
  (climb_ok w.toOk).bind fun p hp => (unary_ok w.toOk).bind fun u ⟨j, hu⟩ => (pick_ok w.toOk hu (by simp [outs, hp.1])).bind fun r hr => Sp.pure <| by
    obtain ⟨i, s, e, k⟩ := path_any w (fr2 ht) (hp.2.take j)
    have := hu.1
    rw [List.length_take, Nat.min_eq_left (by omega)] at e
    rw [← pick_top p x j (by omega), ← hr] at k
    exact ⟨i, s, by omega, by rw [e]; exact numF_ok w.toOk hu, k⟩
theorem place_ok (w : Wd X y E C) : Sp (place X) fun r => ∃ ch, r.1.w y ≠ 0 → ∀ i s j u n, Ok E C (path .nd (r.2.w y) i s) n → Ok E C (Pth.root cf ⟨ch, i, s, j, u⟩ (r.1.w y)) n :=
  (chunk_ok w.toOk).bind fun c hc => (unary_ok w.toOk).bind fun u ⟨j, hu⟩ => (pick_ok w.toOk hu hc.1).bind fun r hr => Sp.pure <| by
    have : j < c.1.length := by have := hu.1; omega
    refine ⟨c.1.map (·.w y), fun z i s _ _ n h => ok_bind.mpr ⟨(), ok_need.mpr ⟨z, ?_, by rw [List.length_map, hc.1]; rfl⟩, ok_bind.mpr ⟨_, ok_h.mpr (hc.2.w w (by rw [hc.1]; rfl)), h⟩⟩⟩
    rw [getElem!_pos c.1 j this] at hr
    exact List.mem_map.mpr ⟨_, List.getElem_mem this, (weq hr).symm⟩
theorem mem_ok (w : Wd X y E C) {k} : Sp (mem X k) fun r => ∃ ch i s, r.1.w y ≠ 0 → ∀ j u n, u.length ≤ 20 → Ok E C (path .jn (r.2.w y) j u) n →
    Ok E C (Pth.name cf ⟨ch, i, s, j, u⟩ k (r.1.w y)) n :=
  (place_ok w).bind fun p ⟨ch, hp⟩ => (up_ok w).bind fun r ⟨i, s, h1, h2, h3⟩ => (h1_cl w.toOk).bind fun q hq => Sp.pure
    ⟨ch, i, s, fun z j u n hu h => ok_bind.mpr ⟨(), ok_need.mpr ⟨h1, hu⟩, ok_bind.mpr ⟨_, hp z i s j u _ h3, ok_bind.mpr ⟨_, ok_h.mpr (hq.hs w (by
      refine (list_frame k h1 _).trans ?_
      simp only [List.map, Dv.val, ev_k w.toOk, h2, ev_nil])), h⟩⟩⟩⟩
theorem tie1 (o : X.Ok y) {g : Form} {a b : Dv} : Sp (dot0 X [(add g (X.k 1), a.add b)]) fun _ => ev y g = 0 → a.val y = b.val y := (dot0_ok o).mono fun _ h z => by
  have e : ev y (add g (X.k 1)) = 1 := by rw [ev_add, z, ev_k o]; rfl
  have := h (List.forall_mem_singleton.mpr (.inr e))
  simp only [List.foldr, e, ite_true, val_add] at this
  exact x1 ((BitVec.xor_zero).symm.trans this)
theorem st_seed {v psi rcm ak nk pk cm mk} (h0 : v ≤ MAX) (h1 : Hs E C .pk [ak, nk] pk) (h2 : Hs E C .cm [rcm, pk, num v, psi] cm)
    (h3 : Hs E C .mk [rcm, nk, cm] mk) : Ok E C (step (Hi := histFile cf) cf (.noteStart v psi rcm ak nk) none none) (.secret cm pk v mk) :=
  ok_bind.mpr ⟨(), ok_need.mpr h0, ok_bind.mpr ⟨_, ok_h.mpr h1, ok_bind.mpr ⟨_, ok_h.mpr h2, ok_bind.mpr ⟨_, ok_h.mpr h3, ok_pure.mpr rfl⟩⟩⟩⟩
theorem note_ok (w : Wd X y E C) : Sp (note X) fun n => Hs E C .pk [n.ak.w y, n.nk.w y] (n.pk.w y) ∧ nt y n.v ≤ MAX ∧ n.cm.val y ≠ 0 ∧
    ∀ base, Der E C base (.secret (n.cm.w y) (n.pk.w y) (nt y n.v) (n.mky.w y)) := by
  have o := w.toOk
  refine (hh_ok o).bind ?_
  rintro ⟨u, pk⟩ ⟨⟨ak, _, (rfl : u = _), nk, _, rfl, rfl⟩, k1⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, cm⟩ ⟨⟨rcm, _, (rfl : u = _), _, rfl, v, _, rfl, psi, _, rfl, rfl⟩, k2⟩
  refine (isInt_ok o).bind fun _ (i1 : v.val y = num (nt y v.a)) => (lec_ok o).bind fun _ (le : nt y v.a ≤ MAX) => (nzd_ok o).bind fun _ z =>
    (h1_ok w).bind fun mk (k4 : Hs E C .mk [rcm.w y, nk.w y, cm.w y] (mk.w y)) => Sp.pure ?_
  have k1 : Hs E C .pk [ak.w y, nk.w y] (pk.w y) := k1.w w
  exact ⟨k1, le, z, fun _ => .n0 _ (st_seed le k1 (c4 w (a := rcm) (b := pk) (d := psi) k2 i1) k4)⟩
theorem peek_ok (o : X.Ok y) {t l} : Sp (peek X t l) fun _ => True := Sp.here.bind fun _ _ => (hh_ok o).bind fun _ _ => Sp.seek.bind fun _ _ => .pure trivial
theorem nfs_ok (w : Wd X y E C) {mk e} : Sp (nfs X mk e) fun f => nt y e < cf.emax ∧ Ok E C (nf (mk.w y) (nt y e)) (f.1.w y) ∧ Ok E C (nf (mk.w y) (nt y e + 1)) (f.2.w y) :=
  (plus_ok w.toOk).bind fun f hf => (lec_ok w.toOk).bind fun _ (le : nt y e ≤ 1048574) => (nf_ok w).bind fun _ h1 => (nf_ok w).bind fun _ h2 => Sp.pure <| by
    rw [ev_k w.toOk] at hf
    rw [show nt y f = nt y e + 1 from succ_nat hf (Nat.lt_of_le_of_lt le (by decide))] at h2
    exact ⟨Nat.lt_succ_of_le le, h1, h2⟩
theorem spendG_ok (w : Wd X y E C) {id ak p q} : Sp (spendG X id ak p q) fun d => d.w y ≠ 0 ∧ ∀ base nk pk a v, Hs E C .pk [ak.w y, nk] pk →
    Der E C base (.sph (id.w y) (p.w y) (q.w y) a pk v) → Der E C base (.loose (.act a (.ofNat 72 v) 0) [.word (d.w y)]) := by
  refine (hh_ok w.toOk).bind ?_
  rintro ⟨u, al⟩ ⟨⟨th, _, (rfl : u = _), _, rfl, rfl⟩, k1⟩
  have k1 : Hs E C .sp [th.w y, id.w y] (al.w y) := k1.w w
  exact (h1_ok w).bind fun rk (k2 : Hs E C .rk [al.w y, ak.w y] (rk.w y)) => (dg_ok w).mono fun d ⟨n1, n2, _, _, hd⟩ =>
    ⟨w.G.ne0 (ok_h.mp hd), fun _ _ _ _ _ k h => h.spend k n1 n2 k1 k2 hd⟩
theorem der_out {base th au t a s rcm pk v al rk cm pad d} (h : Der E C base (.ouh rcm pk v)) (k1 : Hs E C .ou [th, rcm, pk, num v] al) (k2 : Hs E C .rk [al, au] rk)
    (k3 : Hs E C .cm [rcm, pk, num v, t] cm) (k4 : Hs E C .pad [rcm, pk, num v, rk] pad) (n1 : cm ≠ 0) (n2 : pad ≠ 0) (hd : Ok E C (dRoot rk t (turn s (cm, pad))) d) :
    Der E C base (.loose (.act a (-.ofNat 72 v) 0) [.word d]) := h.one (wt := .soft (.outputRoot th au t a s)) (ok_bind.mpr ⟨_,
      ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr k1, ok_h.mpr k2⟩, ok_bind.mpr ⟨_, ok_h.mpr k3, ok_bind.mpr ⟨_, ok_h.mpr k4, ok_bind.mpr ⟨(), ok_need.mpr ⟨n1, n2⟩, hd⟩⟩⟩⟩,
      ok_pure.mpr rfl⟩)
theorem output_ok (w : Wd X y E C) : Sp (output X) fun d => d.1.w y ≠ 0 ∧ ∀ base a, Der E C base (.ouh (d.2.1.w y) (d.2.2.1.w y) (nt y d.2.2.2)) →
    Der E C base (.loose (.act a (-.ofNat 72 (nt y d.2.2.2)) 0) [.word (d.1.w y)]) := by
  have o := w.toOk
  refine (hh_ok o).bind ?_
  rintro ⟨u, al⟩ ⟨⟨th, _, (rfl : u = _), rcm, _, rfl, pk, _, rfl, v, _, rfl, rfl⟩, k1⟩
  refine (isInt_ok o).bind fun _ (i1 : v.val y = num (nt y v.a)) => (hh_ok o).bind ?_
  rintro ⟨u, rk⟩ ⟨⟨_, (rfl : u = _), au, _, rfl, rfl⟩, k2⟩
  have k1 : Hs E C .ou [th.w y, rcm.w y, pk.w y, num (nt y v.a)] (al.w y) := k1.hs w (by rw [fr_ou, sw, sw, sw, ← i1]; rfl)
  have k2 : Hs E C .rk [al.w y, au.w y] (rk.w y) := k2.w w
  refine (hh_ok o).bind ?_
  rintro ⟨u, cm⟩ ⟨⟨_, (rfl : u = _), _, rfl, _, rfl, t, _, rfl, rfl⟩, k3⟩
  exact (h1_cl o).bind fun pad k4 => (dg_ok w).bind fun d ⟨n1, n2, _, _, hd⟩ => Sp.pure ⟨w.G.ne0 (ok_h.mp hd), fun _ _ h =>
    der_out (rcm := rcm.w y) (pk := pk.w y) (v := nt y v.a) h k1 k2 (c4 w (a := rcm) (b := pk) (d := t) k3 i1) (c4 w (a := rcm) (b := pk) (d := rk) k4 i1) n1 n2 hd⟩
theorem fee_frame {vb u : K} (h : u = vb + MX) (hu : u.toNat ≤ 2 * MAX) (c f g e t : W) :
    frame (.fee, [c, f, g, .ofInt 256 ((u.toNat : Int) - MAX), e, t]) = some [swap c, f, swap g, num vb.toNat, e, swap t] := by
  have a := congrArg BitVec.toNat h
  have := vb.isLt
  rw [BitVec.toNat_add, show MX.toNat = 2100000000000000 from rfl] at a
  rw [← fr_fee, show (u.toNat : Int) - MAX = vb.toInt by rw [BitVec.toInt_eq_toNat_cond]; unfold MAX at *; split <;> omega]
theorem dFee_ok {pk rcm au fm cap fee e em t r x fcw g cm f n} {vb : Int} (k1 : Hs E C .fb [pk, rcm] r) (k2 : Hs E C .fm [num fm, r, num em, num cap] x) (k3 : Hs E C .fcw [x, au] fcw)
    (k4 : Hs E C .cg [rcm, num e] g) (k5 : Hs E C .cm [g, pk, num (fm - fee), t] cm) (k6 : Hs E C .fee [fcw, num fee, cm, .ofInt 256 vb, num e, t] f)
    (h : fee ≤ cap ∧ fm ≤ MAX ∧ vb.natAbs ≤ MAX ∧ n = .ofInt 72 (vb + fm) ∧ cm ≠ 0 ∧ e ≤ cf.emax ∧ e ≤ em) (hm : em < 2 ^ 64 ∧ cap ≤ fm) :
    Ok E C (dFee cf ⟨pk, fm, t, rcm⟩ au fee vb e em cap n) f :=
  ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr k4, ok_pure.mpr rfl⟩, ok_bind.mpr ⟨_, ok_h.mpr k5, ok_bind.mpr ⟨(), ok_need.mpr h, ok_bind.mpr ⟨_,
    ok_bind.mpr ⟨(), ok_need.mpr hm, ok_bind.mpr ⟨_, ok_h.mpr k1, ok_bind.mpr ⟨_, ok_h.mpr k2, ok_h.mpr k3⟩⟩⟩, ok_h.mpr k6⟩⟩⟩⟩
/-- f is a fee root of a note worth m at vBal + MAX = u. -/
def FeeP (E : Env) (C : Ev → Prop) (f : W) (m u : Nat) : Prop := f ≠ 0 ∧ m ≤ MAX ∧ u ≤ 2 * MAX ∧ ∃ pk psi rcm au fee e em cap, (fee ≤ cap ∧ cap ≤ m) ∧
    ∀ n : BitVec 72, (n.toNat + MAX) % 2 ^ 72 = (u + m) % 2 ^ 72 → Ok E C (dFee cf ⟨pk, m, psi, rcm⟩ au fee ((u : Int) - MAX) e em cap n) f
theorem feeP (G : Good E C) {pk rcm au fm cap fee e em t r x fcw g cm f} {u : Nat} (k1 : Hs E C .fb [pk, rcm] r) (k2 : Hs E C .fm [num fm, r, num em, num cap] x) (k3 : Hs E C .fcw [x, au] fcw)
    (k4 : Hs E C .cg [rcm, num e] g) (k5 : Hs E C .cm [g, pk, num (fm - fee), t] cm) (k6 : Hs E C .fee [fcw, num fee, cm, .ofInt 256 ((u : Int) - MAX), num e, t] f)
    (l0 : e ≤ em) (l1 : em ≤ 1048575) (l2 : fee ≤ cap) (l5 : cap ≤ fm) (l3 : fm ≤ MAX) (l4 : u ≤ 2 * MAX) : FeeP E C f fm u :=
  ⟨G.ne0 k6, l3, l4, _, _, _, _, _, _, _, _, ⟨l2, l5⟩, fun _ hn => dFee_ok k1 k2 k3 k4 k5 k6 ⟨l2, l3, by omega, ofInt72 hn, G.ne0 k5, Nat.le_trans l0 l1, l0⟩ ⟨by omega, l5⟩⟩
theorem feeG_ok (w : Wd X y E C) : Sp (feeG X) fun f => FeeP E C (f.1.w y) (nt y f.2.1) (nt y f.2.2) := by
  have o := w.toOk
  refine (hh_ok o).bind ?_
  rintro ⟨u, r⟩ ⟨⟨pk, _, (rfl : u = _), rcm, _, rfl, rfl⟩, k1⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, x⟩ ⟨⟨fm, _, (rfl : u = _), _, rfl, rfl⟩, k2⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, fcw⟩ ⟨⟨_, (rfl : u = _), au, _, rfl, rfl⟩, k3⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, g⟩ ⟨⟨_, (rfl : u = _), e, _, rfl, rfl⟩, k4⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, cm⟩ ⟨⟨_, (rfl : u = _), _, rfl, ch, _, rfl, t, _, rfl, rfl⟩, k5⟩
  refine (hh_ok o).bind ?_
  rintro ⟨u, f⟩ ⟨⟨_, (rfl : u = _), fee, _, rfl, _, rfl, vb, _, rfl, _, rfl, _, rfl, rfl⟩, k6⟩
  refine (eqd_ok o).bind fun _ (i1 : fm.val y = w4 (ev y fm.a) (ev y fm.b) (ev y fm.c) 0) => (isInt_ok o).bind fun _ (i2 : e.val y = num (nt y e.a)) =>
    (isInt_ok o).bind fun _ (i3 : fee.val y = num (nt y fee.a)) => (isInt_ok o).bind fun _ (i4 : vb.val y = num (nt y vb.a)) => (nzd_ok o).bind fun _ _ =>
    (le_ok o).bind fun _ (l0 : nt y e.a ≤ nt y fm.c) => (lec_ok o).bind fun _ (l1 : nt y fm.c ≤ 1048575) => (le_ok o).bind fun _ (l2 : nt y fee.a ≤ nt y fm.b) =>
    (le_ok o).bind fun _ (l5 : nt y fm.b ≤ nt y fm.a) => (lec_ok o).bind fun _ (l3 : nt y fm.a ≤ MAX) =>
    (minus_ok o).bind fun m (hm : ev y m = ev y fm.a - ev y fee.a) => (eqd_ok o).bind fun _ (i5 : ch.val y = _) => (plus_ok o).bind fun u (hu : ev y u = ev y vb.a + _) =>
    (lec_ok o).bind fun _ (l4 : nt y u ≤ 2 * MAX) => Sp.pure ?_
  rw [val_intA, sub_nat hm (Nat.le_trans l2 l5)] at i5; rw [ev_k o] at hu
  have k1 : Hs E C .fb [pk.w y, rcm.w y] (r.w y) := k1.w w
  have k2 : Hs E C .fm [num (nt y fm.a), r.w y, num (nt y fm.c), num (nt y fm.b)] (x.w y) := k2.hs w (by rw [fr_fm, sw, ← i1]; rfl)
  have k3 : Hs E C .fcw [x.w y, au.w y] (fcw.w y) := k3.w w
  have k6 : Cl X y .fee [fcw.val y, fee.val y, cm.val y, vb.val y, e.val y, t.val y] (f.val y) := k6
  have k6 : Hs E C .fee [fcw.w y, num (nt y fee.a), cm.w y, .ofInt 256 ((nt y u : Int) - MAX), num (nt y e.a), t.w y] (f.w y) :=
    k6.hs w (by rw [fee_frame hu l4, sw, sw, sw, i2, i3, i4])
  exact feeP w.G k1 k2 k3 (c2 w (a := rcm) k4 i2) (c4 w (a := g) (b := pk) (d := t) k5 i5) k6 l0 l1 l2 l5 l3 l4
theorem net_ok (o : X.Ok y) {l t} : Sp (net X l t) fun _ => ((BitVec.ofNat 72 (nt y l.i + 2 ^ 64 * nt y l.j)).toNat + MAX) % 2 ^ 72 = nt y t % 2 ^ 72 :=
  (alu_ok o bit0).bind fun a h1 => (eq1_ok o).bind fun _ e1 => (alu_ok o h1.1).bind fun b h2 => (band_ok o).bind fun c h3 => (eq1_ok o).mono fun _ e2 => by
    have a1 := h1.2; have a2 := h2.2; have a3 := congrArg BitVec.toNat h3
    rw [e1, ev_k o, ev_nil] at a1; rw [ev_nil] at a2; rw [e2, ev_k o, and255, ev_nil] at a3
    have : MX.toNat = MAX := rfl
    have : (0 : K).toNat = 0 := rfl
    rw [BitVec.toNat_ofNat]; unfold nt; omega
end PrimeDesign.CircuitLink.FundsRows
