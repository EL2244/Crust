import LinkProofs.SyncReads
import LinkProofs.SigningCircuit
import LinkProofs.SmallCircuit
import LinkTest.EitherKindSlots
/-! Either-kind slots; cells. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
theorem outS_ok (w : Wd X y E C) : Sp (outS X) fun d => d.1.w y ≠ 0 ∧ ∀ base a, Der E C base (.ouh (d.2.1.w y) (d.2.2.1.w y) (nt y d.2.2.2)) →
    Der E C base (.loose (.act a (-.ofNat 72 (nt y d.2.2.2)) 0) [.word (d.1.w y)]) := by
  have o := w.toOk
  refine Sp.here.bind fun _ _ => (hh_ok o).bind ?_
  rintro ⟨u, al⟩ ⟨⟨th, _, (rfl : u = _), rcm, _, rfl, pk, _, rfl, v, _, rfl, rfl⟩, k1⟩
  refine (isInt_ok o).bind fun _ (i1 : v.val y = num (nt y v.a)) => (hh_ok o).bind ?_
  rintro ⟨u, rk⟩ ⟨⟨_, (rfl : u = _), au, _, rfl, rfl⟩, k2⟩
  have k1 : Hs E C .ou [th.w y, rcm.w y, pk.w y, num (nt y v.a)] (al.w y) := k1.hs w (by rw [fr_ou, sw, sw, sw, ← i1]; rfl)
  have k2 : Hs E C .rk [al.w y, au.w y] (rk.w y) := k2.w w
  refine Sp.seek.bind fun _ _ => (hh_ok o).bind ?_
  rintro ⟨u, cm⟩ ⟨⟨_, (rfl : u = _), _, rfl, _, rfl, t, _, rfl, rfl⟩, k3⟩
  exact (h1_cl o).bind fun pad k4 => (dg_ok w).bind fun d ⟨n1, n2, _, _, hd⟩ => Sp.pure ⟨w.G.ne0 (ok_h.mp hd), fun _ _ h =>
    der_out (rcm := rcm.w y) (pk := pk.w y) (v := nt y v.a) h k1 k2 (c4 w (a := rcm) (b := pk) (d := t) k3 i1) (c4 w (a := rcm) (b := pk) (d := rk) k4 i1) n1 n2 hd⟩
attribute [local irreducible] swap Dv.w Dv.val ev
theorem each_ok (w : Wd X y E C) {u g} {P : Prop} (h : ∀ j Y, Wd Y y E C → Sp (g j Y) fun _ => P) : Sp (each X u g) fun _ => P := fun s k e => by
  simp only [each, Bool.and_eq_true] at e
  obtain ⟨_, j, hj, _, o, _⟩ := at_ok (z := X.z) (f := ⟨0, X.nb, true, [], [], X.sig, []⟩) ⟨w.toOk, rfl, rfl, rfl⟩ e.1.1
  have := List.all_eq_true.mp e.1.2 j (List.mem_range.mpr hj)
  rw [not_bad o, Bool.false_or] at this
  obtain ⟨_, _, p, _⟩ := h j _ ⟨o, w.fr, w.sp, w.fix, w.G, w.sg⟩ _ _ this
  exact ⟨(), s, p, e.2⟩
/-- Nothing, or a loose Act. -/
def Opt (E : Env) (C : Ev → Prop) (base : Base) (t : W) (n : BitVec 72) (p : List PrimeDesign.Part) : Prop := p = [] ∧ n = 0 ∨ ∃ A, Der E C base (.loose (.act t n A) p)
theorem Opt.add {t n m p q} (h1 : Opt E C base t n p) (h2 : Opt E C base t m q) (l : p.length + q.length ≤ 64) : Opt E C base t (n + m) (p ++ q) := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
  · rw [List.nil_append, show (0 : BitVec 72) + m = m from BitVec.zero_add m]; exact h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
  · rw [List.append_nil, show n + (0 : BitVec 72) = n from BitVec.add_zero n]; exact .inr ⟨_, h1⟩
  · exact .inr ⟨_, der_acts h1 h2 l⟩
theorem srcG_ok (w : Wd X y E C) {l : HF} {n : Nt} {pk v} (z : n.cm.val y ≠ 0) (d : Der E C base (.secret (n.cm.w y) pk v (n.mky.w y))) :
    ∀ {k}, k < 2 ∨ Der E C base (.liveHd (l.c.w y) (nt y l.i) (l.b.w y)) → Sp (srcG X l n k) fun s => Der E C base (.liveHd (n.cm.w y) (nt y s.2) (s.1.w y))
  | 0, _ => (mem_ok w).bind fun m ⟨_, _, _, hm⟩ => (eqd_ok w.toOk).bind fun _ e => (peek_ok w.toOk).bind fun _ _ => (lec_ok w.toOk).bind fun _ (le : _ ≤ 1048575) => (st_ok w).bind fun _ ⟨_, ht⟩ => Sp.pure <| by
    rw [weq e] at hm
    exact der_born d le (hm (w_ne z) 0 [] _ (Nat.zero_le _) (ok_pure.mpr rfl)) ht
  | 1, _ => (reads_ok w (by decide)).bind fun _ hr => (birth_ok w hr z d).bind fun _ h => Sp.pure h
  | 2, h => (eqd_ok w.toOk).bind fun _ e => Sp.pure (by rw [weq e]; exact h.resolve_left (by omega))
  | k + 3, h => (reads_ok w (by decide)).bind fun _ hr => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (eq1_ok w.toOk).bind fun _ e3 =>
    Sp.pure (hr.old d (by rw [weq e1, weq e2, nte e3]; exact h.resolve_left (by omega)))
theorem mvG_ok (w : Wd X y E C) {b a q t} (hq : Anc y E C q t) : Sp (mvG X b a q) fun _ => Moves E C (a.w y) (t.w y) := by
  cases b; exacts [usame_ok w hq, liftOrSame_ok w hq]
def net2 (a b : Nat) : BitVec 72 := .ofNat 72 a + -.ofNat 72 b
theorem net2_add (a b c d : Nat) : net2 a b + net2 c d = net2 (a + c) (b + d) := by
  simp only [net2, BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg]; ac_rfl
def SlP (E : Env) (C : Ev → Prop) (base : Base) (live : Bool) (t d : W) (a b : Nat) : Prop :=
  a ≤ MAX ∧ b ≤ MAX ∧ (live → d ≠ 0) ∧ Opt E C base t (net2 a b) ((nz [d]).map .word)
def EitherSlots.Ok (y : Tab) (E : Env) (C : Ev → Prop) (base : Base) (s : Sl) : Prop := ∀ k, s.src k < 2 ∨ Der E C base (.liveHd (s.l.c.w y) (nt y s.l.i) (s.l.b.w y))
theorem nt_nil : nt y [] = 0 := by rw [nt, ev_nil]; rfl
theorem slp_of {live t d a b n} (ha : a ≤ MAX) (hb : b ≤ MAX) (z : d ≠ 0) (e : net2 a b = n) (h : Der E C base (.loose (.act t n 0) [.word d])) : SlP E C base live t d a b :=
  ⟨ha, hb, fun _ => z, .inr ⟨0, by rw [e, nz_self (l := [d]) fun m => z (List.mem_singleton.mp m).symm]; exact h⟩⟩
theorem kindG_ok (w : Wd X y E C) {s q t k} (hq : Anc y E C q t) (hs : EitherSlots.Ok y E C base s) :
    Sp (kindG X s q k) fun x => SlP E C base s.live (t.w y) (x.1.w y) (nt y x.2.1) (nt y x.2.2) := by
  unfold kindG; split
  · exact Sp.chk.bind fun _ h => Sp.pure (by
      rw [nt_nil, w_d0]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun e => (by rw [e] at h; cases h), .inl ⟨rfl, rfl⟩⟩)
  · exact (outS_ok w).bind fun d hd => (lec_ok w.toOk).bind fun _ (le : _ ≤ MAX) => Sp.pure (by
      rw [nt_nil]; exact slp_of (Nat.zero_le _) le hd.1 (BitVec.zero_add _) (hd.2 base _ (der_ouh le)))
  · exact (note_ok w).bind fun _ hn => (srcG_ok w hn.2.2.1 (hn.2.2.2 base) (hs _)).bind fun _ h => (mvG_ok w hq).bind fun _ m => (nfs_ok w).bind fun _ hf =>
      (spendG_ok w).bind fun d hd => Sp.pure (by
        rw [nt_nil]; exact slp_of hn.2.1 (Nat.zero_le _) hd.1 (BitVec.add_zero _)
          (hd.2 base _ _ _ _ hn.1 (der_bind (m (.liveHd _ _) (fun _ _ _ => rfl) h) (hn.2.2.2 base) hn.2.1 hf)))
theorem by1_any (o : X.Ok y) {b x} : Sp (by1 X b x) fun _ => True :=
  (kdot1 o).bind fun _ _ => (kdot1 o).bind fun _ _ => (kdot1 o).bind fun _ _ => (kdot1 o).bind fun _ _ => .pure trivial
theorem slotG_ok (w : Wd X y E C) {s q t} (hq : Anc y E C q t) (hs : EitherSlots.Ok y E C base s) :
    Sp (slotG X q s) fun x => SlP E C base s.live (t.w y) (x.1.w y) (nt y x.2.1) (nt y x.2.2) := have o := w.toOk
  Sp.here.bind fun _ _ => (hh_ok o).bind fun _ _ => (hh_ok o).bind fun _ _ => Sp.here.bind fun _ _ => (by1_any o).bind fun d _ => (kdot1 o).bind fun a _ => (kdot1 o).bind fun b _ =>
    Sp.seek.bind fun _ _ => (each_ok w (P := SlP E C base s.live (t.w y) (d.w y) (nt y a) (nt y b)) fun _ _ v => (kindG_ok v hq hs).bind fun _ h =>
      (eqd_ok v.toOk).bind fun _ e1 => (eq1_ok v.toOk).bind fun _ e2 => (eq1_ok v.toOk).mono fun _ e3 => by rw [weq e1, nte e2, nte e3] at h; exact h).bind
    fun _ h => Sp.seek.bind fun _ _ => Sp.pure h
theorem max52 : MAX ≤ 2 ^ 52 := by decide
theorem slots_ok (w : Wd X y E C) {q t} (hq : Anc y E C q t) : ∀ {l i o}, (∀ s ∈ l, EitherSlots.Ok y E C base s) → l.length ≤ 4 → nt y i + l.length * 2 ^ 52 ≤ 2 ^ 60 →
    nt y o + l.length * 2 ^ 52 ≤ 2 ^ 60 → Sp (slots X q i o l) fun r => r.1.length = l.length ∧ (∀ s ∈ l.head?, s.live → nz (r.1.map (·.w y)) ≠ []) ∧ nt y r.2.2 ≤ 2 ^ 60 ∧
      ∃ a b, nt y r.2.1 = nt y i + a ∧ nt y r.2.2 = nt y o + b ∧ Opt E C base (t.w y) (net2 a b) ((nz (r.1.map (·.w y))).map .word)
  | [], _, _, _, _, _, h => Sp.pure ⟨rfl, fun _ h => (by cases h), Nat.le_trans (Nat.le_add_right ..) h, 0, 0, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | s :: l, i, o, hs, h0, h1, h2 => (slotG_ok w hq (hs s List.mem_cons_self)).bind fun x ⟨k1, k2, k3, k4⟩ => (plus_ok w.toOk).bind fun i' e1 => (plus_ok w.toOk).bind fun o' e2 => by
    have := max52
    rw [List.length_cons] at h0 h1 h2
    have e1 : nt y i' = nt y i + nt y x.2.1 := add_nat e1 (by show nt y i + nt y x.2.1 < _; omega)
    have e2 : nt y o' = nt y o + nt y x.2.2 := add_nat e2 (by show nt y o + nt y x.2.2 < _; omega)
    refine (slots_ok w hq (fun s m => hs s (List.mem_cons_of_mem _ m)) (by omega) (by omega) (by omega)).bind fun r ⟨j1, _, j2, a, b, j3, j4, j5⟩ => Sp.pure ?_
    have l1 : (nz [x.1.w y]).length ≤ 1 := List.length_filter_le ..
    have l2 : (nz (r.1.map (·.w y))).length ≤ _ := List.length_filter_le ..
    have := k4.add j5 (by simp only [List.length_map] at l2 ⊢; omega)
    rw [net2_add, ← List.map_append, ← nz_append] at this
    refine ⟨congrArg (· + 1) j1, fun _ e v => ?_, j2, _, _, by rw [j3, e1, Nat.add_assoc], by rw [j4, e2, Nat.add_assoc], this⟩
    cases e; exact List.ne_nil_of_mem (mem_nz.mpr ⟨List.mem_cons_self, k3 v⟩)
theorem Opt.der {t n p} (h : Opt E C base t n p) (e : p ≠ []) : ∃ A, Der E C base (.loose (.act t n A) p) := h.resolve_left fun h => e h.1
theorem one_name (w : Wd X y E C) {k l} (hl : l.length ≤ 16) : Sp (oneChunk X k l) fun n => ∃ u, Ok E C ((Op.list k u).name cf) (n.w y) ∧ nz u = nz (l.map (·.w y)) :=
  have e : (l ++ List.replicate (16 - l.length) d0).length = 16 := by rw [List.length_append, List.length_replicate]; omega
  (h1_ok w (by rw [e]; rfl)).bind fun r hr => (h1_cl w.toOk).mono fun n hn => ⟨(l ++ List.replicate (16 - l.length) d0).map (·.w y), by
    simp only [Op.name, chunks, ok_bind, ok_need, ok_h, List.length_map, e]
    refine ⟨(), Nat.zero_le _, _, ⟨(), rfl, ok_h.mpr hr⟩, ?_⟩
    rw [Dv.w, Dv.w]; exact hn.hs w (by
      refine (list_frame k (Nat.zero_le 9) _).trans ?_; simp only [List.map_cons, List.map_nil, int, Dv.val, ev_k w.toOk, ev_nil]; rfl),
    by rw [List.map_append, nz_append, List.map_replicate, w_d0, nz_zero, List.append_nil]⟩
theorem der_spill {a n A l} (d : Der E C base (.act a n A)) (h : Ok E C ((Op.list .act l).name cf) A) : Der E C base (.loose (.act a n A) ((nz l).map .word)) :=
  d.one (wt := .spill l) (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, h, ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_pure.mpr rfl⟩⟩⟩)
theorem kidA_ok (w : Wd X y E C) {l q t h p u} (hq : Anc y E C q t) (hu : Ok E C ((Op.list .act u).name cf) (Dv.w y h)) : ∀ {b}, (b = true → ev y l.t = 14 ∧ Has E C base (l.val y)) →
    Sp (kidA X l q h p b) fun n => Opt E C base (t.w y) (.ofNat 72 (nt y n.1 + 2 ^ 64 * nt y n.2)) ((nz u).map .word)
  | true, hl => (eqd_ok w.toOk).bind fun _ e => Sp.here.bind fun _ _ => Sp.seek.bind fun _ _ => (liftOrSame_ok w hq).bind fun _ m => Sp.seek.bind fun _ _ => Sp.pure (.inr ⟨_, by
    have d := (hl rfl).2.2.2
    rw [o14 (hl rfl).1, ← weq e] at d
    exact der_spill (m (.act · _ _) (fun _ _ _ => rfl) d) hu⟩)
  | false, _ => (eqd_ok w.toOk).bind fun _ e => Sp.pure (.inl ⟨by rw [nil_eps w hu e]; rfl, by rw [nt_nil]; rfl⟩)
theorem cell_net {a b i j u c v c' p d q d' : Nat} (h1 : u + 2 ^ 64 * c = i + a + 0) (h2 : v + 2 ^ 64 * c' = u + (2 ^ 64 - 1 - b) + 1) (h3 : p + 2 ^ 64 * d = j + 255 + c)
    (h4 : q + 2 ^ 64 * d' = p + 0 + c') (hb : b ≤ 2 ^ 60) : net2 a b + .ofNat 72 (i + 2 ^ 64 * j) = .ofNat 72 (v + 2 ^ 64 * (q % 256)) := by
  have := sub72 (.ofNat 72 a) b
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, net2]; generalize (BitVec.ofNat 72 a + -BitVec.ofNat 72 b).toNat = x at *
  simp only [BitVec.toNat_ofNat] at *; omega
theorem cellSl_ok {l i} : ∀ {a}, (∀ x ∈ a, ev y x.t = 11 ∧ Has E C base (HF.val y x)) → EitherSlots.Ok y E C base (cellSl X l i a)
  | some c, h => fun _ => .inr (g11 (h c rfl)).2
  | none, _ => fun _ => .inl Nat.zero_lt_two
theorem cell_ok (w : Wd X y E C) {act a b l o} (hl : act = true → ev y l.t = 14 ∧ Has E C base (l.val y)) (ha : ∀ x ∈ a, ev y x.t = 11 ∧ Has E C base (HF.val y x))
    (hb : ∀ x ∈ b, ev y x.t = 11 ∧ Has E C base (HF.val y x)) : Sp (cell X act a b l o) fun _ => Has E C base (o.val y) := by
  have k := w.toOk
  refine (anchorG_ok w).bind fun q hq => (slots_ok (base := base) w hq (by
    simp only [List.forall_mem_cons]; exact ⟨cellSl_ok ha, cellSl_ok hb, cellSl_ok fun _ h => (by cases h), cellSl_ok fun _ h => (by cases h), fun _ h => by cases h⟩)
    (by exact Nat.le_refl 4) (by rw [nt_nil]; simp) (by rw [nt_nil]; simp)).bind fun s ⟨s1, s2, s3, A, B, s4, s5, s6⟩ => Sp.here.bind fun _ _ => (chunk_ok k).bind fun c _ => ?_
  have l0 : (c.1.take 12).length ≤ 12 := List.length_take_le ..
  have s1 : s.1.length = 4 := s1
  refine Sp.seek.bind fun _ _ => (one_name w (by omega)).bind fun h ⟨u, h1, h2⟩ => (kidA_ok w hq h1 hl).bind fun n hn => (chunk1_ok w (by rw [List.length_append]; omega)).bind
    fun N fin => (alu_ok k bit0).bind fun _ e1 => (alu_ok k (.inr (ev_k k 1))).bind fun _ e2 => (alu_ok k e1.1).bind fun _ e3 => (alu_ok k e2.1).bind fun _ e4 =>
    (band_ok k).bind fun _ e5 => actOut_ok k ?_
  have l1 : (nz (s.1.map (·.w y))).length ≤ _ := List.length_filter_le ..
  have l2 : (nz ((c.1.take 12).map (·.w y))).length ≤ _ := List.length_filter_le ..
  rw [h2] at hn; rw [nt_nil, Nat.zero_add] at s4 s5; subst s4 s5
  obtain ⟨_, d⟩ := (s6.add hn (by simp only [List.length_map] at l1 l2 ⊢; omega)).der fun e =>
    s2 _ rfl (by cases a <;> rfl) (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1)
  have a1 := e1.2; have a2 := e2.2; have a3 := e3.2; have a4 := e4.2
  rw [ev_nil] at a1 a4; rw [ev_add, ev_k k, ev_k k, not_nat] at a2; rw [ev_k k] at a3 e5
  rw [cell_net a1 a2 a3 a4 s3, ← List.map_append, ← nz_append, ← List.map_append] at d
  rw [e5, and255]; exact fin (.refl _) d rfl
theorem cells_ok : ∀ p ∈ cells, p.Sound := by
  have n11 : (11 : K) ≠ 0 := by decide
  have n14 : (14 : K) ≠ 0 := by decide
  simp only [cells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => by cases h⟩ <;> intro _ _ _ _ _ _ _ _ w _ hl hr <;>
    exact cell_ok w (fun h => by first | exact hl n14 | cases h) (fun _ h => by cases h <;> first | exact hl n11 | exact hr n11) fun _ h => by cases h <;> exact hr n11
theorem planCells_ok : planCells.Sound := fun _ a ha => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact go_ok ((List.mem_append.mp (List.mem_of_getElem? (Option.mem_toList.mp hp))).elim (small_ok p) (cells_ok p))
end PrimeDesign.CircuitLink.FundsRows
#print axioms PrimeDesign.CircuitLink.FundsRows.planCells_ok
