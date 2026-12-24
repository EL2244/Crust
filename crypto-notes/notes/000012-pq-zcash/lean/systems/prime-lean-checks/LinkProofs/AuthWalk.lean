import LinkProofs.AuthJoinRows
/-! Row AuthWalk. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem key2_val (o : X.Ok y) {b s t} (k : Bool) (hb : ev y b = .ofNat 64 k.toNat) : (key2 X b s t).val y = X.z.cv (tags.idxOf (if k then t else s)) := by
  rw [key2, val_add, val_cw o, Dv.val]; simp only [ev_scl, hb]
  cases k
  · rw [show BitVec.ofNat 64 false.toNat = (0 : K) from rfl]; simp only [kmul_zero, w4_zero, xz]; rfl
  · rw [show BitVec.ofNat 64 true.toNat = (1 : K) from rfl]; simp only [kmul_one, w4_ext, ← BitVec.xor_assoc, xs, zx]; rfl
theorem hk_ok (w : Wd X y E C) {b s t l} (k : Bool) (hb : ev y b = .ofNat 64 k.toNat) (h1 : plain s l.length = true := by rfl) (h2 : plain t l.length = true := by rfl) :
    Sp (hs X (key2 X b s t) l) fun r => Fill l r.1 ∧ Hs E C (if k then t else s) (r.1.map (·.w y)) (r.2.w y) := (hs_ok w.toOk).mono fun r h => by
  rw [key2_val w.toOk k hb] at h
  exact ⟨h.1, Cl.w w h.2 (by rw [fill_len h.1]; cases k; exact h1; exact h2)⟩
/-- A link: kind, alpha, beta, word, root. -/
structure Lnk where (k : Bool) (al be x rt : W)
def Lnk.Ok (E : Env) (C : Ev → Prop) (avk m : W) (z : Lnk) : Prop := ∃ au, Hs E C .ak [avk, z.be] au ∧ Hs E C (if z.k then .fcw else .rk) [z.al, au] z.x ∧
  Hs E C (if z.k then .af else .au) [z.x, m] z.rt
theorem bit_bool {b : K} (h : Bit b) : ∃ k : Bool, b = .ofNat 64 k.toNat ∧ b.toNat = k.toNat := h.elim (fun e => ⟨false, e, e ▸ rfl⟩) fun e => ⟨true, e, e ▸ rfl⟩
theorem linksG_ok (w : Wd X y E C) {avk m : Dv} : ∀ {lvs : List Form} {cur a b}, lvs.map (ev y) = .replicate a 1 ++ .replicate b 0 →
    Sp (linksG X avk m cur lvs) fun p => p.length = lvs.length ∧ ∃ zs : List Lnk, zs.length = a ∧ (∀ z ∈ zs, z.Ok E C (avk.w y) (m.w y)) ∧
      (p.map (·.2)).map (·.w y) = zs.map (·.rt) ++ .replicate b 0 ∧ Ok E C (links ((cur :: p.map (·.1))[a]!.w y) (zs.reverse.map fun z => (z.k, z.x))) (cur.w y)
  | [], _, a, b, e => by
    have := congrArg List.length e
    simp only [List.map_nil, List.length_nil, List.length_append, List.length_replicate] at this
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact Sp.pure ⟨rfl, [], rfl, nofun, rfl, by rw [List.getElem!_cons_zero]; exact ok_pure.mpr rfl⟩
  | lv :: l, cur, a, b, e => by
    have o := w.toOk
    refine Sp.here.bind fun _ _ => (hh_ok o).bind ?_
    rintro ⟨q, c⟩ ⟨⟨c0, _, (rfl : q = _), kd, _, rfl, x', _, rfl, rfl⟩, cl⟩
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    refine (isInt_ok o).bind fun _ ki => Sp.chk.bind fun _ kb => Sp.seek.bind fun _ _ => (hw_ok w).bind ?_
    rintro ⟨q, au⟩ ⟨⟨_, (rfl : q = _), be, _, rfl, rfl⟩, c1⟩
    obtain ⟨k, k1, k2⟩ := bit_bool (bit_ok o kb)
    refine (hk_ok w k k1).bind ?_
    rintro ⟨q, x⟩ ⟨⟨al, _, (rfl : q = _), _, rfl, rfl⟩, c2⟩
    refine (eqd_ok o).bind fun _ ex => (hk_ok w k k1).bind ?_
    rintro ⟨q, rt⟩ ⟨⟨_, (rfl : q = _), _, rfl, rfl⟩, c3⟩
    simp only [List.map_cons, List.map_nil] at c1 c2 c3 cl ex
    have c4 : Hs E C .c [c0.w y, num k.toNat, x.w y] (c.w y) := cl.hs w (by rw [fr_c, sw, sw, ki, k2, ex])
    refine (dot0_ok o).bind fun _ hd => ?_
    cases a with
    | zero =>
      obtain _ | b := b
      · cases e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      refine (by1_ok o (.inl e1)).bind fun g hg => (linksG_ok w (a := 0) (b := b) e2).bind fun p ⟨h1, zs, h2, _, h4, _⟩ => Sp.pure ⟨congrArg (· + 1) h1, [], rfl, nofun, ?_, ?_⟩
      · rw [List.length_eq_zero_iff.mp h2] at h4
        rw [List.map_cons, List.map_cons, h4, Dv.w, hg, ite_eq_right (e1 ▸ k01), swap_zero]; rfl
      · rw [List.getElem!_cons_zero]; exact ok_pure.mpr rfl
    | succ a =>
      obtain ⟨e1, e2⟩ := List.cons.inj e
      have hd := hd (List.forall_mem_singleton.mpr (.inr e1))
      rw [List.foldr_cons, List.foldr_nil, ite_eq_left e1, xz, val_add] at hd
      refine (by1_ok o (.inr e1)).bind fun g hg => (linksG_ok w (a := a) (b := b) e2).bind fun p ⟨h1, zs, h2, h3, h4, h5⟩ =>
        Sp.pure ⟨congrArg (· + 1) h1, ⟨k, al.w y, be.w y, x.w y, rt.w y⟩ :: zs, congrArg (· + 1) h2, List.forall_mem_cons.mpr ⟨⟨_, c1, c2, c3⟩, h3⟩, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, h4, w_eq (hg.trans (ite_eq_left e1))]; rfl
      · rw [List.getElem!_cons_succ, List.map_cons, List.reverse_cons, List.map_append, ← w_eq (xeq hd)]
        exact ok_foldlM_append.mpr ⟨_, h5, ok_foldlM_cons.mpr ⟨_, ok_h.mpr c4, ok_pure.mpr rfl⟩⟩
theorem all2_maps {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} : ∀ {l : List α}, (∀ a ∈ l, R (f a) (g a)) → All2 R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (all2_maps fun b m => h b (List.mem_cons_of_mem _ m))
theorem walk_ok {avk m rest cur s s' z} {f : Option W} {zs : List Lnk} (h0 : zs ≠ []) (h1 : ∀ u ∈ zs, u.Ok E C avk m) (h2 : Ok E C (links rest (zs.map fun u => (u.k, u.x))) cur)
    (h3 : (∃ p, f = some p ∧ p >>> 64 = 0 ∧ Hs E C .sg [avk, m, cur, p, 0] s) ∨ f = none ∧ Hs E C .wk [avk, m, cur] s) (h4 : Hs E C .c0 [] z)
    (h5 : rest = z ∧ s' = 0 ∨ rest ≠ z ∧ Hs E C .wk [avk, m, rest] s') : Ok E C (walk avk m f rest (zs.map fun u => (u.k, u.al, u.be)) s) (zs.map (·.rt), s') := by
  have n : (zs.map fun u => (u.k, u.al, u.be)) ≠ [] := by simpa using h0
  have a2 : All2 (fun a b => Ok E C (aRoot m a) b) (zs.map fun u => (u.k, u.x)) (zs.map (·.rt)) := all2_maps fun u hu => let ⟨_, _, _, h⟩ := h1 u hu; ok_h.mpr h
  rcases h3 with ⟨p, rfl, h3, h6⟩ | ⟨rfl, h6⟩ <;> simp only [walk, opens, ok_bind, ok_h, ok_need, ok_ite, ok_pure, ok_mapM] <;>
    refine ⟨_, all2_maps fun u hu => let ⟨au, a, b, _⟩ := h1 u hu; ⟨au, a, _, b, rfl⟩, cur, h2, s, h6, (), ⟨n, ?_, rfl⟩, _, a2, z, h4,
      h5.imp (fun h => ⟨h.1, _, rfl, by rw [h.2]⟩) fun h => ⟨h.1, _, h.2, rfl⟩⟩
  · exact h3
  · rfl
theorem Der.walk {avk m f rest l s o A p rs s'} (h : Der E C base (.loose (.auths s o A) p)) (c : Ok E C (walk avk m f rest l s) (rs, s')) (n : p.length + rs.length ≤ 64) :
    Der E C base (.loose (.auths s' o 0) (p ++ rs.map .word)) := h.one (wt := .authWalk avk m f rest l ⟨0, [], [], [], 0⟩)
  (ok_bind.mpr ⟨_, c, ok_bind.mpr ⟨_, cat_ok (by simpa using n), ok_pure.mpr rfl⟩⟩)
theorem c0_hs (w : Wd X y E C) : Hs E C .c0 [] (swap (hx X.z .c0 [0])) := by
  have f := w.fix
  simp only [fixed, ok_bind, ok_h] at f
  obtain ⟨_, _, _, _, _, _, _, f, _⟩ := f
  exact ⟨f.1, w.fr _ _ fr_c0⟩
theorem live_bits (o : X.Ok y) {u j} (h : Un y u 4 j) : (X.k 1 :: (u.take 4).map (add · (X.k 1))).map (ev y) = .replicate (j + 1) 1 ++ .replicate (4 - j) 0 := by
  have : ((u.take 4).map (add · (X.k 1))).map (ev y) = ((u.map (ev y)).take 4).map (· ^^^ 1) := by
    rw [← List.map_take, List.map_map, List.map_map]; exact List.map_congr_left fun a _ => by simp only [Function.comp, ev_add, ev_k o]
  rw [List.map_cons, ev_k o, this, h.2]
  have := h.1
  rcases j with _ | _ | _ | _ | _ | j <;> first | omega | decide
theorem w4_one (a : K) : w4 a 0 0 0 = num a.toNat := BitVec.eq_of_toNat_eq (by have := a.isLt; rw [w4_nat, num, BitVec.toNat_ofNat]; simp; omega)
theorem small_int (p : K) : num p.toNat >>> 64 = 0 := BitVec.eq_of_toNat_eq (by
  have := num_lt p; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]; rfl)
theorem authWalk_ok : (r1 16 authWalk).Sound := fun X y E C base l _ h w _ hl _ => by
  have o := w.toOk
  refine (left_ok w).bind fun s ⟨lL, fin⟩ => (hh_ok o).bind ?_
  rintro ⟨q, s0⟩ ⟨⟨avk, _, (rfl : q = _), m, _, rfl, cur, _, rfl, pn, _, rfl, rfl⟩, cl⟩
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine (isInt_ok o).bind fun _ pi => (h1_ok w).bind fun s1 c1 => (gate_ok o).bind fun g hg => (eqd_ok o).bind fun _ es => (unary_ok o).bind fun u ⟨j, hu⟩ =>
    (linksG_ok w (live_bits o hu)).bind fun p ⟨p1, zs, z1, z2, z3, z4⟩ => ?_
  have hj := hu.1
  have p5 : p.length = 5 := by rw [p1, List.length_cons, List.length_map, List.length_take, hu.len]; rfl
  refine (extra_ok o).bind fun _ ex => (pick_ok o hu (by rw [List.length_map, p5])).bind fun t ht => (h1_ok w).bind fun v c2 =>
    (gate_ok o).bind fun g' hg' => (eqd_ok o).bind fun _ e0 => (nzIf_ok o).bind fun _ nz => ?_
  have nb : ev y (add g'.1 (X.k 1)) = ev y g'.1 ^^^ 1 := by rw [ev_add, ev_k o]
  refine (by1_ok o (by rw [nb]; rcases hg' with e | e <;> rw [e.1]; exact .inr rfl; exact .inl rfl)).bind fun s' hs' => out_has o (ev_k o 16) ?_
  rw [hf16 (ev_k o 16)]; dsimp only
  simp only [List.map_cons, List.map_nil] at cl c1 c2 hg es
  rw [List.getElem!_cons_succ, ← w_eq ht] at z4
  rw [val_add, val_cw o] at hg' nz
  rw [val_add] at es hg
  obtain ⟨f, hf⟩ : ∃ f : Option W, (∃ p, f = some p ∧ p >>> 64 = 0 ∧ Hs E C .sg [avk.w y, m.w y, cur.w y, p, 0] (l.d.w y)) ∨ f = none ∧ Hs E C .wk [avk.w y, m.w y, cur.w y] (l.d.w y) := by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at es
    · rw [xz] at es
      exact ⟨_, .inl ⟨_, rfl, small_int (ev y pn.a), w_eq es ▸ cl.hs w ((fr_sg _ _ _ _ 0).trans (by rw [sw, sw, sw, pi, w4_one]))⟩⟩
    · rw [← BitVec.xor_assoc, xs, zx] at es
      exact ⟨_, .inr ⟨rfl, w_eq es ▸ c1⟩⟩
  have wk := walk_ok (s' := s'.w y) (zs := zs.reverse) (fun e => by rw [List.reverse_eq_nil_iff] at e; rw [e] at z1; cases z1) (fun u m => z2 u (List.mem_reverse.mp m)) z4 hf (c0_hs w) (by
    rw [nb] at hs' nz
    rcases hg' with ⟨b, _⟩ | ⟨b, e⟩ <;> rw [b] at hs' nz
    · exact .inr ⟨fun e => absurd (nz (by rw [swap_inj e, xs])) (by decide), w_eq (hs'.trans (ite_eq_left rfl)) ▸ c2⟩
    · exact .inl ⟨congrArg swap (xeq (e.symm.trans (e0.trans val_d0))), by rw [Dv.w, hs', ite_eq_right (by decide), swap_zero]⟩)
  have d := ((kid16 hl).loose lL).walk wk (by rw [List.length_singleton, List.length_map, List.length_reverse, z1]; omega)
  exact fin (ex.perm (by rw [z3, nz_append, nz_zero, List.append_nil]; exact ((List.reverse_perm zs).map _).filter _)) d rfl
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.authWalk_ok
