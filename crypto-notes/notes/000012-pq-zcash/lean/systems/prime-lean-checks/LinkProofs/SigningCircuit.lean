import LinkProofs.AuthWalk
import LinkProofs.LoadTest
import LinkProofs.TicksClimbs
import LinkProofs.FundArithmetic
import LinkTest.SigningCircuit
/-! Soundness of the check for the signing circuit sg. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem val_range (n : Nat) : ∀ k s, val ((List.range' s k).map fun i => UInt8.ofNat (n / 256 ^ i)) = n / 256 ^ s % 256 ^ k
  | 0, _ => by simp [val, Nat.mod_one]
  | k + 1, s => by
    have := val_range n k (s + 1)
    rw [val] at this ⊢
    rw [List.range'_succ, List.map_cons, List.foldr_cons, this, UInt8.toNat_ofNat', Nat.pow_succ 256 s, ← Nat.div_div_eq_div_mul, Nat.pow_succ' (m := 256) (n := k), Nat.mod_mul]
theorem pack_bytes (w : W) : pack (bytes w) = [32, w] := by
  have l : (bytes w).length = 32 := by simp [bytes]
  have v : val (bytes w) = w.toNat := by
    rw [bytes, List.range_eq_range', val_range, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show w.toNat < 256 ^ 32 from w.isLt)]
  rw [pack, l]
  show [num 32, num (val (((bytes w).drop 0).take 32))] = _
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq l), v, num, num, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
theorem place4 {a b c d : K} (ha : Bit a) (hb : Bit b) (hc : Bit c) (hd : Bit d) : let n := (a ^^^ (kmul 2 b ^^^ (kmul 4 c ^^^ kmul 8 d))).toNat
    n < 16 ∧ (n.testBit 0 = true ↔ a = 1) ∧ (n.testBit 1 = true ↔ b = 1) ∧ (n.testBit 2 = true ↔ c = 1) ∧ (n.testBit 3 = true ↔ d = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp only [kmul_zero, kmul_one] <;> decide
theorem val2 (i j : Form) : Dv.val y ⟨i, j, [], []⟩ = w4 (ev y i) (ev y j) 0 0 := by rw [Dv.val, ev_nil]
theorem last_of : ∀ (p : List (Form × Dv × Dv × Dv)) (x : Dv), ((outs p).getLastD x).val y = topOf y (x.val y) p
  | [], _ => rfl
  | q :: p, _ => by rw [topOf, List.foldl_cons, ← topOf, ← last_of p, outs, List.map_cons, List.getLastD_cons]; rfl
/-- The signature test passes at place pl, from any fitting state. -/
def Sgd (E : Env) (C : Ev → Prop) (avk m cl : W) (t pl : Nat) : Prop := pl < 16 ∧ ∃ kr hv key sibs sig, ∀ next left, 1 ≤ left → left < 2 ^ 64 → next ≤ pl →
  Ok E C (Sign.test ⟨1, t, kr, hv, m, cl, next, left, key, pl, sibs, sig⟩) avk
theorem sgd_of {avk m cl t pl kr hv k uw lf M s} {sibs : List W} (h1 : Hs E C .pol [num 1, num t, kr, hv] avk) (h2 : t ≤ 16) (h3 : pl < 16) (h4 : sibs.length = 4)
    (h5 : Hs E C .kl [32, k, uw] lf) (h6 : Ok E C (path .kn lf pl sibs) kr) (h7 : Hs E C .msg [m, cl, avk] M) (h8 : C (.sig 1 (bytes k) M)) (h9 : E.vf 1 (bytes k) M s) :
    Sgd E C avk m cl t pl := ⟨h3, kr, hv, (bytes k, uw), sibs, s, fun _ _ a b c => by
  simp only [Sign.test, leaf, pack_bytes, ok_bind, ok_h, ok_need, ok_sig, ok_pure]
  exact ⟨_, h1, (), ⟨by decide, h2, a, b, c, h3, h4⟩, _, h5, _, h6, (), rfl, _, h7, (), ⟨h9, h8, trivial⟩, rfl⟩⟩
theorem signedG_ok (w : Wd X y E C) : Sp (signedG X) fun s => Sgd E C (s.avk.w y) (s.m.w y) (s.top.w y) (ev y s.t).toNat (ev y s.pl).toNat := by
  have o := w.toOk
  refine (hh_ok o).bind ?_
  rintro ⟨q, lf⟩ ⟨⟨k, _, (rfl : q = _), uw, _, rfl, rfl⟩, c1⟩
  refine (climb_ok o).bind fun p ⟨p4, hp⟩ => (hh_ok o).bind ?_
  rintro ⟨q, avk⟩ ⟨⟨a, _, (rfl : q = _), _, rfl, hv, _, rfl, rfl⟩, c2⟩
  simp only [List.getElem!_cons_zero]
  refine (eqd_ok o).bind fun _ e => (lec_ok o).bind fun _ t16 => (hw_ok w).bind ?_
  rintro ⟨q, M⟩ ⟨⟨m, _, (rfl : q = _), cl, _, rfl, _, rfl, rfl⟩, c3⟩
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine (sigG_ok w).bind fun _ ⟨s1, s, s2⟩ => Sp.pure ?_
  simp only [List.map_cons, List.map_nil] at c1 c2 c3 hp ⊢
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ a b c d, p = [a, b, c, d] := match p, p4 with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
  have pl := place4 (hp.bit b0 (by simp)) (hp.bit b1 (by simp)) (hp.bit b2 (by simp)) (hp.bit b3 (by simp))
  simp only [← ev_scl, ← ev_add] at pl
  obtain ⟨sb, k1, k2⟩ := path_of w (fun _ _ => fr_words rfl) (i := (ev y (placeF [b0, b1, b2, b3])).toNat) (r := []) hp (ok_pure.mpr rfl) fun j q hq => by
    rcases j with _ | _ | _ | _ | j <;> cases hq
    exacts [pl.2.1, pl.2.2.1, pl.2.2.2.1, pl.2.2.2.2]
  rw [← last_of] at k2
  exact sgd_of (c2.hs w ((fr_pol 1 _ _ (hv.w y)).trans (by rw [swap_swap, sw, e, val2, ev_k o]))) t16 pl.1 k1 (c1.hs w (by rw [fr_kl, sw])) k2 c3 s1 s2
/-- Links from c0 up to cl, with roots rs. -/
def Wkd (E : Env) (C : Ev → Prop) (avk m cl : W) (rs : List W) : Prop := ∃ (zs : List Lnk) (z : W), zs ≠ [] ∧ zs.length ≤ 16 ∧ (∀ u ∈ zs, u.Ok E C avk m) ∧ Hs E C .c0 [] z ∧
  Ok E C (links z (zs.map fun u => (u.k, u.x))) cl ∧ (nz rs).Perm (zs.map (·.rt))
theorem walkG_ok (w : Wd X y E C) {s} : Sp (walkG X s) fun r => r.length = 16 ∧ Wkd E C (s.avk.w y) (s.m.w y) (s.top.w y) (r.map (·.w y)) := by
  have o := w.toOk
  refine (unary_ok o).bind fun u ⟨j, hu⟩ => (eq1_ok o).bind fun _ e0 => ?_
  have hj := hu.1
  have lv : ((u.take 16).map (add · (X.k 1))).map (ev y) = .replicate j 1 ++ .replicate (16 - j) 0 := by
    have : ((u.take 16).map (add · (X.k 1))).map (ev y) = ((u.map (ev y)).take 16).map (· ^^^ 1) := by
      rw [← List.map_take, List.map_map, List.map_map]; exact List.map_congr_left fun a _ => by simp only [Function.comp, ev_add, ev_k o]
    rw [this, hu.2, List.take_append, List.take_replicate, List.take_replicate, List.length_replicate, List.map_append, List.map_replicate, List.map_replicate,
      Nat.min_eq_right hj, Nat.min_eq_left (by omega)]; rfl
  refine (linksG_ok w lv).bind fun p ⟨p1, zs, z1, z2, z3, z4⟩ => (Sp.mapM fun _ _ => dot0_ok o).bind fun _ hz => Sp.pure ?_
  rw [List.length_map, List.length_take, hu.len] at p1
  have n0 : j ≠ 0 := fun e => by
    obtain ⟨b, b1, b2⟩ := hu.on (i := 0) (Nat.le_of_eq e) (Nat.zero_le _)
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, b1, Option.getD_some, b2, ev_nil] at e0; cases e0
  obtain ⟨b, b1, b2⟩ : ∃ b, (hot u)[j]? = some b ∧ ev y b = 1 := Option.map_eq_some_iff.mp (by
    rw [← List.getElem?_map, hot_ok hu, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl)
  have lt : j < (s.top :: p.map (·.1)).length := by rw [List.length_cons, List.length_map, p1]; omega
  obtain ⟨_, _, z, _⟩ := hz.left (b, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨b1, List.getElem?_eq_getElem lt⟩))
  have z := z (List.forall_mem_singleton.mpr (.inr b2))
  rw [List.foldr_cons, List.foldr_nil, ite_eq_left b2, xz, val_add, val_cw o] at z
  rw [getElem!_pos _ j lt, Dv.w, xeq z] at z4
  refine ⟨by rw [List.length_map, p1]; rfl, zs.reverse, _, fun e => n0 (by rw [← z1, List.reverse_eq_nil_iff.mp e]; rfl), by rw [List.length_reverse]; omega,
    fun u m => z2 u (List.mem_reverse.mp m), c0_hs w, z4, ?_⟩
  rw [z3, nz_append, nz_zero, List.append_nil, nz_self fun m => by obtain ⟨u, m, e⟩ := List.mem_map.mp m; obtain ⟨_, _, _, h⟩ := z2 u m; exact w.G.ne0 h e]
  exact (List.reverse_perm zs).symm.map _
theorem finish_ok {x : Sign} {avk rs o} (h1 : Wkd E C avk x.m x.cl rs) (h2 : x.left = 1) (h3 : Hs E C .on [avk, x.m] o) :
    ∃ l ws, ws.length ≤ 16 ∧ (nz rs).Perm ws ∧ Ok E C (finish (Hi := histFile cf) x avk l) (.loose (.auths 0 o 0) (ws.map .word)) := by
  obtain ⟨zs, z, a1, a2, a3, a4, a5, a6⟩ := h1
  refine ⟨zs.map fun u => (u.k, u.al, u.be), _, by rwa [List.length_map], a6, ?_⟩
  simp only [finish, opens, ok_bind, ok_h, ok_need, ok_pure, ok_mapM]
  exact ⟨_, all2_maps fun u hu => let ⟨au, a, b, _⟩ := a3 u hu; ⟨au, a, _, b, rfl⟩, z, a4, _, a5, (), ⟨h2, by simpa using a1, rfl⟩, o, h3, _,
    all2_maps fun u hu => let ⟨_, _, _, h⟩ := a3 u hu; ok_h.mpr h, rfl⟩
/-- The last signature, first (t = 1) or on a child, and the whole walk. -/
theorem Der.last {avk m cl t pl rs o} (h0 : Sgd E C avk m cl t pl) (h1 : Wkd E C avk m cl rs) (h2 : Hs E C .on [avk, m] o)
    (h3 : t = 1 ∨ ∃ s u A n, Der E C base (.auths s u A) ∧ n ≤ pl ∧ Hs E C .sg [avk, m, cl, num n, num 1] s) :
    ∃ ws, ws.length ≤ 16 ∧ (nz rs).Perm ws ∧ Der E C base (.loose (.auths 0 o 0) (ws.map .word)) := by
  obtain ⟨_, kr, hv, key, sibs, sig, k⟩ := h0
  rcases h3 with e | ⟨s, u, A, n, d, le, c⟩
  · obtain ⟨l, ws, a, b, f⟩ := finish_ok (x := ⟨1, t, kr, hv, m, cl, 0, 1, key, pl, sibs, sig⟩) h1 rfl h2
    exact ⟨ws, a, b, .step (.last _ l) none none (fun _ e => by cases e) (fun _ e => by cases e)
      (ok_bind.mpr ⟨_, k 0 1 (by decide) (by decide) (Nat.zero_le _), ok_bind.mpr ⟨(), ok_need.mpr e, f⟩⟩)⟩
  · obtain ⟨l, ws, a, b, f⟩ := finish_ok (x := ⟨1, t, kr, hv, m, cl, n, 1, key, pl, sibs, sig⟩) h1 rfl h2
    exact ⟨ws, a, b, d.one (wt := .last _ l) (ok_bind.mpr ⟨_, k n 1 (by decide) (by decide) le, ok_bind.mpr ⟨_, ok_h.mpr c, ok_bind.mpr ⟨(), ok_need.mpr rfl, f⟩⟩⟩)⟩
theorem Der.sign {avk m cl t pl o n k s s' A} (h0 : Sgd E C avk m cl t pl) (h1 : Hs E C .on [avk, m] o) (b1 : 1 ≤ k) (b2 : k < 2 ^ 64) (b3 : n ≤ pl)
    (c : Hs E C .sg [avk, m, cl, num n, num k] s) (c' : Hs E C .sg [avk, m, cl, num (pl + 1), num (k - 1)] s')
    (h2 : (n = 0 ∧ k = t) ∧ Ok E C (name cf .act []) A ∨ Der E C base (.auths s o A)) : Der E C base (.auths s' o A) := by
  obtain ⟨_, kr, hv, key, sibs, sig, h⟩ := h0
  have r : Ok E C (Sign.run ⟨1, t, kr, hv, m, cl, n, k, key, pl, sibs, sig⟩) (s, s', o) :=
    ok_bind.mpr ⟨_, h n k b1 b2 b3, ok_bind.mpr ⟨_, ok_h.mpr c, ok_bind.mpr ⟨_, ok_h.mpr c', ok_bind.mpr ⟨_, ok_h.mpr h1, ok_pure.mpr rfl⟩⟩⟩⟩
  rcases h2 with ⟨e, a⟩ | d
  · exact .step (.authSign _) none none (fun _ e => by cases e) (fun _ e => by cases e)
      (ok_bind.mpr ⟨_, r, ok_bind.mpr ⟨(), ok_need.mpr e, ok_bind.mpr ⟨_, a, ok_pure.mpr rfl⟩⟩⟩)
  · exact d.one (wt := .authSign _) (ok_bind.mpr ⟨_, r, ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_pure.mpr rfl⟩⟩)
theorem chunk1_ok (w : Wd X y E C) {k l} (hl : l.length ≤ 16) : Sp (oneChunk X k l) fun n => ∀ {base} {o : O} {A f ws}, (nz (l.map (·.w y))).Perm ws →
    Der E C base (.loose o (ws.map .word)) → o.named = pure (k, A, f) → Der E C base (f (n.w y)) :=
  have e : (l ++ List.replicate (16 - l.length) d0).length = 16 := by rw [List.length_append, List.length_replicate]; omega
  (h1_ok w (by rw [e]; rfl)).bind fun r hr => (h1_cl w.toOk).mono fun n hn _ _ _ _ _ z d nm => d.pack nm (by
    rwa [List.map_append, nz_append, List.map_replicate, w_d0, nz_zero, List.append_nil]) (by rwa [List.length_map]) hr (hn.hs w (by
      rw [Dv.w, list_frame k (Nat.zero_le 9)]; simp only [List.map_cons, List.map_nil, int, Dv.val, ev_k w.toOk, ev_nil]; rfl))
/-- The header under the public root is derived. -/
def Pub (X : Ctx) (f : File) (y : Tab) (E : Env) (C : Ev → Prop) (base : Base) : Prop := ∃ x : Hd, Cl X y .hd x.words (f.pub.val y) ∧ Has E C base x
theorem pub_ok (o : X.Ok y) {f} {g : HF → G Unit} (h : ∀ x, Sp (g x) fun _ => Has E C base (x.val y)) : Sp (pub X f >>= g) fun _ => Pub X f y E C base :=
  Sp.bind (P := fun x => Cl X y .hd (x.val y).words (f.pub.val y)) ((head_ok o).bind fun _ c => (eqd_ok o).bind fun _ e => Sp.pure (e ▸ c))
    fun x c => (h x).mono fun _ k => ⟨_, c, k⟩
theorem authOut_ok (o : X.Ok y) {h} {A s u : Dv} (d : Der E C base (.auths (s.w y) (u.w y) (A.w y))) :
    Sp (authOut X h A s u) fun _ => Has E C base (h.val y) := out_has o (ev_k o 16) (by rw [hf16 (ev_k o 16)]; exact d)
theorem sg_hs (w : Wd X y E C) {a m c n s : Dv} {i j} (h : Cl X y .sg ([a, m, c, n].map (·.val y)) (s.val y)) (e : n.val y = Dv.val y ⟨i, j, [], []⟩) :
    Hs E C .sg [a.w y, m.w y, c.w y, num (ev y i).toNat, num (ev y j).toNat] (s.w y) :=
  h.hs w ((fr_sg ..).trans (by simp only [List.map_cons, List.map_nil, sw]; rw [e, val2]))
theorem sgApp_ok (on wk : Bool) : (sgApp on wk).Sound := fun X f y E C base w _ hb => by
  have o := w.toOk
  refine (head_ok o).bind fun l hl => (kidG_ok o hb hl).bind fun _ kd => (signedG_ok w).bind fun s sg => (h1_ok w).bind fun u c1 => (hh_ok o).bind ?_
  rintro ⟨q, h⟩ ⟨⟨_, (rfl : q = _), _, rfl, _, rfl, n, _, rfl, rfl⟩, c2⟩
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine (eqd_ok o).bind fun _ e => Sp.bind (P := fun _ => ((ev y n.a).toNat = 0 ∧ (ev y n.b).toNat = (ev y s.t).toNat) ∧ Ok E C (name cf .act []) (l.1.c.w y) ∨
    Der E C base (.auths (h.w y) (u.w y) (l.1.c.w y))) ?_ fun _ k => (le_ok o).bind fun _ b1 => (le_ok o).bind fun _ b3 => (plus_ok o).bind fun p hp =>
    (minus_ok o).bind fun lf hf => (h1_cl o).bind fun st c3 => ?_
  · cases on
    · exact (eq1_ok o).bind fun _ e1 => (eq1_ok o).bind fun _ e2 => (eqd_ok o).mono fun _ e3 =>
        .inl ⟨⟨by rw [e1, ev_nil]; rfl, by rw [e2]⟩, by rw [Dv.w, e3, val_cw o]; exact eps_name w _⟩
    · exact (eqd_ok o).bind fun _ e1 => (eqd_ok o).mono fun _ e2 => .inr (by rw [w_eq e1, w_eq e2]; exact kid16 kd)
  have c2 := sg_hs w c2 e
  have c3 := sg_hs w c3 rfl
  simp only [List.map_cons, List.map_nil] at c1 c2
  rw [ev_k o] at b1 hp hf
  have := sg.1
  have hp := add_nat hp (show _ + 1 < _ by omega)
  have hf := sub_nat hf b1
  rw [show (1 : K).toNat = 1 from rfl] at b1 hp hf
  cases wk
  · exact pub_ok o fun _ => authOut_ok o (.sign sg c1 b1 (BitVec.isLt _) b3 c2 (hp ▸ hf ▸ c3) k)
  · refine (eq1_ok o).bind fun _ z => (walkG_ok w).bind fun r ⟨r1, r2⟩ => (chunk1_ok w (Nat.le_of_eq r1)).bind fun Y g => pub_ok o fun _ => authOut_ok o ?_
    rw [z, ev_nil, show (0 : K).toNat = 0 from rfl] at hf
    have e1 : (ev y n.b).toNat = 1 := by omega
    obtain ⟨ws, _, a, d⟩ := Der.last sg r2 c1 (k.imp (fun k => (And.left k).right.symm.trans e1) fun d => ⟨_, _, _, _, d, b3, e1 ▸ c2⟩)
    rw [w_d0]; exact g a d rfl
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.sgApp_ok
