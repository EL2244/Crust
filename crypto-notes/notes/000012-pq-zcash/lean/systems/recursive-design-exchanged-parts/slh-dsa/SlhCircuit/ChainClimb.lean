import SlhCircuit.GateHashes
import SlhCircuit.ControlRows
namespace SlhRows
open Fast
open TowerField
variable {E : Env} {w : Nat → K} {seed : B} {h : Nat → Lk} {tree : K} (R : L3 → B)
/-- the chain named by m, from its digit up to step s -/
def CH (seed : B) (tree m : K) (s : Nat) (x : B) : B :=
  chain seed (m.toNat / 1024 % 32) (tree.toNat / 2 ^ (3 * (m.toNat / 1024 % 32))) (m.toNat / 32768 % 8) (m.toNat / 16 % 64) (s - m.toNat % 16) (m.toNat % 16) x
def Lg (seed : B) (tree : K) (v : T) (x : B) : Prop := b64 v.c0 ++ b64 v.c1 = CH seed tree v.c2 15 x
theorem CH_step (m s x) : CH seed tree m (s + 1) x = if m.toNat % 16 ≤ s then th seed (adr (m.toNat / 1024 % 32) (tree >>> shB m [0, 1, 2, 3, 4]).toNat 0 (m.toNat / 32768 % 8) (m.toNat / 16 % 64) s) (CH seed tree m s x) else CH seed tree m s x := by
  unfold CH; split
  · rw [show s + 1 - m.toNat % 16 = s - m.toNat % 16 + 1 by omega, chain_r, show m.toNat % 16 + (s - m.toNat % 16) = s by omega, shB_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · rw [show s + 1 - m.toNat % 16 = s - m.toNat % 16 by omega]
theorem CH_zero {m s} (x) (c : s ≤ m.toNat % 16) : x = CH seed tree m s x := by rw [CH, Nat.sub_eq_zero_of_le c]; rfl
theorem ctl_ok (a b : K) (s) (hs : s < 15) : ctlB (a.toNat % 16) (b.toNat % 16) s = true :=
  List.all_eq_true.1 (List.all_eq_true.1 (ctl_all _ (by omega)) _ (List.mem_range.2 (by omega))) _ (List.mem_range.2 hs)
theorem toN_tk (l : B) : toN (l.take (l.length - 3)) = toN l / 8 ∧ toN (l.drop (l.length - 3)) = toN l % 8 := by
  have a := toN_app (l.take (l.length - 3)) (l.drop (l.length - 3)); have b := toN_lt (l.drop (l.length - 3))
  rw [List.take_append_drop] at a; rw [List.length_drop] at a b
  by_cases c : 3 ≤ l.length
  · rw [show l.length - (l.length - 3) = 3 by omega] at a b; omega
  · have d := Nat.pow_le_pow_right (n := 2) (by omega) (show l.length - (l.length - 3) ≤ 3 by omega)
    have e : toN (l.take (l.length - 3)) = 0 := by rw [show l.length - 3 = 0 by omega]; rfl
    rw [e] at a ⊢; omega
theorem toN_drop (l : B) (k n) (e : l.length = k + n) : toN (l.drop k) = toN l % 2 ^ n := by
  have a := toN_app (l.take k) (l.drop k); have b := toN_lt (l.drop k)
  rw [List.take_append_drop] at a; rw [List.length_drop, e, Nat.add_sub_cancel_left] at a b; rw [a, Nat.mul_add_mod_of_lt b]
theorem b2_bits (a b) : bitsL (evs w [a, b]) = b2 w a b := by simp [bitsL, b2]
theorem item_m (d i j k : Nat) (x : K) (e : x.toNat = d) (hd : d < 16) (hi : i < 64) (hj : j < 32) (hk : k < 8) :
    (x ^^^ (BitVec.ofNat 64 (16 * i + 1024 * j) ^^^ (kmul 32768#64 (BitVec.ofNat 64 k) ^^^ 0#64))).toNat = d + 16 * i + 1024 * j + 32768 * k := by
  have : x = BitVec.ofNat 64 d := by rw [← e]; simp
  rw [this, BitVec.xor_zero, k15 k hk, BitVec.xor_comm (BitVec.ofNat 64 (16 * i + _)), xor_add _ _ _ (by omega), BitVec.xor_comm, show 2 ^ 15 * k + (16 * i + 1024 * j) = 2 ^ 4 * (2048 * k + i + 64 * j) by omega, xor_add _ _ _ (by omega), BitVec.toNat_ofNat]; omega
theorem ev3_a3 (a b) : ev3 w (a3 a b) = fadd (ev3 w a) (ev3 w b) := by simp [ev3, a3, fadd, ev_app]
theorem ev3_ext {a b : L3} (e0 : ev w a.1 = ev w b.1) (e1 : ev w a.2.1 = ev w b.2.1) (e2 : ev w a.2.2 = ev w b.2.2) : ev3 w a = ev3 w b := T.ext e0 e1 e2
theorem fadd_z {a b : T} (h : fadd a b = T.zero) : a = b := by
  simp only [fadd, T.zero, T.mk.injEq, BitVec.xor_eq_zero_iff] at h; exact T.ext h.1 h.2.1 h.2.2
/-- the switch -/
theorem switch {a b p q : T} (m : fmul (fadd a p) (fadd b p) = T.zero) (s : fadd a b = fadd p q) : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  simp only [fadd, T.mk.injEq] at s
  rcases (fmul_eq_zero _ _).1 m with e | e <;> obtain rfl := fadd_z e
  · simp only [BitVec.xor_right_inj] at s; exact .inl ⟨rfl, (T.ext s.1 s.2.1 s.2.2).symm⟩
  · simp only [BitVec.xor_comm a.c0, BitVec.xor_comm a.c1, BitVec.xor_comm a.c2, BitVec.xor_right_inj] at s; exact .inr ⟨rfl, (T.ext s.1 s.2.1 s.2.2).symm⟩
theorem getD_set {α} (x : Array α) (i k a d) (h : i < x.size) : (x.setIfInBounds i a).getD k d = if i = k then a else x.getD k d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]; split <;> simp [*]
theorem route_ok (S : S0' E w) (sw) : ∀ o x, OK (route E sw o x) fun z => ∀ k < x.size, ∃ j < z.size, ev3 w (z.getD j z3) = ev3 w (x.getD k z3) := by
  induction sw with
  | nil => intro o x; exact .pure fun k h => ⟨k, h, rfl⟩
  | cons s t ih =>
    intro o x
    refine .bind need_ok fun _ n => .bind (mulR_ok S) fun _ m => .bind (eqk_ok S) fun _ e0 => .bind (eqk_ok S) fun _ e1 => .bind (eqk_ok S) fun _ e2 => (ih _ _).imp fun z g k hk => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at n
    have e := ev3_ext e0 e1 e2
    rw [ev3_a3, ev3_a3] at e m
    simp only [Array.size_setIfInBounds, getD_set _ _ _ _ _ n.1.2, getD_set (x.setIfInBounds _ _) s.2 _ _ _ (by simpa using n.2)] at g
    have g1 := g s.1 n.1.2; have g2 := g s.2 n.2; have g3 := g k hk
    rw [if_neg n.1.1.symm, if_pos rfl] at g1; rw [if_pos rfl] at g2
    by_cases c2 : s.2 = k
    · subst c2; rcases switch m e with u | u
      · exact u.2 ▸ g2
      · exact u.1 ▸ g1
    by_cases c1 : s.1 = k
    · subst c1; rcases switch m e with u | u
      · exact u.1 ▸ g1
      · exact u.2 ▸ g2
    rwa [if_neg c2, if_neg c1] at g3
theorem items_ok (Z : S0' E w) {j T k} (hj : j < 22) (hk : k < 8) (ek : w (ad E j 2) = BitVec.ofNat 64 k) (eT : T = tree.toNat / 2 ^ (3 * j)) (hd : ∀ i < 35, (w (col E j (6 + (2 + i)))).toNat < 16) (n) :
    ∀ i t, t.length = 2 * n → i + n ≤ 35 → (items E j n i t).length = n ∧ ((∀ x ∈ items E j n i t, Lg seed tree (ev3 w x) (R x)) →
      ends seed j T k i ((List.range' i n).map fun i => (w (col E j (6 + (2 + i)))).toNat) ((items E j n i t).map R) = bitsL (evs w t)) := by
  induction n with
  | zero => intro i t e _; rw [List.length_eq_zero_iff.1 e]; exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    intro i t e c
    match t, e with
    | a :: b :: t, e =>
      have := ih (i + 1) t (by simp at e; omega) (by omega)
      rw [items]; refine ⟨congrArg (· + 1) this.1, fun g => ?_⟩
      have u := g _ List.mem_cons_self
      have d := hd i (by omega)
      rw [List.range'_succ, List.map_cons, List.map_cons, ends, this.2 fun x m => g x (List.mem_cons_of_mem _ m), evs, evs, List.map_cons, List.map_cons, bitsL_cons, bitsL_cons, ← List.append_assoc (b64 _)]; congr 1
      simp only [Lg, ev3, CH, ev_app, ev_var, ev_ck Z, ev, ek, item_m _ i j k _ rfl d (by omega) (by omega) hk] at u
      generalize (w (col E j (6 + (2 + i)))).toNat = v at *
      rw [show (v + 16 * i + 1024 * j + 32768 * k) / 1024 % 32 = j by omega, show (v + 16 * i + 1024 * j + 32768 * k) / 32768 % 8 = k by omega, show (v + 16 * i + 1024 * j + 32768 * k) / 16 % 64 = i by omega, show (v + 16 * i + 1024 * j + 32768 * k) % 16 = v by omega] at u
      rw [u, eT]
    | [_], e => simp at e; omega
variable (S : SS E w) (M : Mid seed (stE w h))
include S M
theorem climbG_ok {L T ty a v0 v1} (A : AD w L T ty a v0 v1) (n) : ∀ z r x, Bits w r → OK (climbG E h v0 v1 n z r x) fun o =>
    o.1.length = n ∧ b2 w o.2.1 o.2.2 = climb seed (adr L T ty a) z (toN (vb w r.reverse)) (b2 w x.1 x.2) (o.1.map (rd w R)) := by
  have Z := S.toS0'
  induction n with
  | zero => intro z r x _; exact .pure ⟨rfl, rfl⟩
  | succ n ih =>
    intro z r x hb; cases r with
    | nil => exact fail_ok
    | cons t r =>
      have hr : Bits w r := fun x m => hb x (List.mem_cons_of_mem _ m)
      refine .bind need_ok fun _ c => .bind (thG_ok S M A (w2_ev Z _ hr.rev (by simpa using c)) _) fun y g => ?_
      split
      · next a b c d e =>
        refine .bind (mulR_ok Z) fun _ m => .bind (ih _ _ _ hr) fun o k => .pure ⟨congrArg (· + 1) k.1, ?_⟩
        have i : toN (vb w (t :: r).reverse) = toN (vb w r.reverse) * 2 + (bv w t).toNat := by
          rw [List.reverse_cons, vb, List.map_append, toN_app]; simp [toN]
        simp only [ev3, ev_app, tm_ev Z _ (hb t List.mem_cons_self), ev, fmul, TowerField.T.mk.injEq] at m
        rw [k.2, g.2, e, List.map_cons, climb, i, rd]
        generalize bv w t = v at *; cases v
        · simp only [Bool.false_eq_true, if_false, zero_kmul, BitVec.xor_zero, eq_comm (a := 0#64), BitVec.xor_eq_zero_iff] at m
          rw [show (toN (vb w r.reverse) * 2 + false.toNat) / 2 = toN (vb w r.reverse) by simp, if_pos (by simp)]; simp [b2, bitsL, m.1, m.2.1]
        · simp only [if_true, zero_kmul, one_kmul, BitVec.xor_zero, BitVec.xor_comm (ev w a), BitVec.xor_comm (ev w b), BitVec.xor_left_inj] at m
          rw [show (toN (vb w r.reverse) * 2 + true.toNat) / 2 = toN (vb w r.reverse) by simp; omega, if_neg (by simp)]; simp [b2, bitsL, m.1, m.2.1]
      · exact fail_ok
theorem forsG_ok {T lf v0 v1} (A : AD w 0 T 3 lf v0 v1) (n) : ∀ i md, Bits w md → OK (forsG E h v0 v1 n i md) fun o =>
    ∀ g, bitsL (evs w o.2) = fors seed T lf i (base2b 6 n (vb w md)) (o.1.map (rd w R) ++ g) := by
  have Z := S.toS0'
  induction n with
  | zero => intro i md _; exact .pure fun _ => rfl
  | succ n ih =>
    intro i md hb
    have hc := (Bits.kb (nb 6 i)).app (hb.take 6)
    refine .bind need_ok fun _ c => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    refine .bind (thG_ok S M A (w2_ev Z _ hc (by omega)) _) fun y g => ?_
    split
    · next a d e =>
      refine .bind (climbG_ok R S M A _ _ _ _ hc.rev) fun o k => .bind (ih _ _ (hb.drop 6)) fun r q => .pure fun u => ?_
      have v : toN (vb w (kb (nb 6 i) ++ md.take 6)) = i * 64 + toN ((vb w md).take 6) := by
        have := c.2; rw [List.length_append, kb_len, nb_len] at this
        rw [vb, List.map_append, vb_kb, toN_app, toN_nb, List.length_map, show (md.take 6).length = 6 by omega, Nat.mod_eq_of_lt (b := 2 ^ 6) c.1, List.map_take]; rfl
      have l : (o.1.map (rd w R)).length = 6 := by simpa using k.1
      rw [List.reverse_reverse, g.2, e, v, b2_bits] at k
      rw [base2b, fors, List.map_cons, List.map_append, List.cons_append, List.append_assoc, List.headD_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left' l, List.drop_left' l, ← List.map_drop, ← q u, rd, ← k.2]
      simp [b2, bitsL]
    · exact fail_ok
theorem layers_ok (n) : ∀ j tb lb x, Bits w tb → Bits w lb → toN (vb w tb) = tree.toNat / 2 ^ (3 * j) → OK (layers E h n j tb lb x) fun o =>
    (∀ i ∈ o.2.1, Lg seed tree (ev3 w i) (R i)) → b2 w o.2.2.1 o.2.2.2 = ht seed n j (toN (vb w tb)) (toN (vb w lb)) (b2 w x.1 x.2) (o.1.map (rd w R)) := by
  have Z := S.toS0'
  induction n with
  | zero => intro j tb lb x _ _ _; exact .pure fun _ => rfl
  | succ n ih =>
    intro j tb lb x ht' hl eT
    have tk := toN_tk (vb w tb); rw [List.length_map, ← List.map_take, ← List.map_drop] at tk
    refine .bind need_ok fun _ c => .bind (eqk_ok Z) fun _ x0 => .bind (eqk_ok Z) fun _ x1 => .bind (addr_ok Z _ _ ht' hl) fun e A => .bind (thG_ok S M A.1 (w2_ev Z 0 Bits.nil (by simp)) _) fun y g => ?_
    refine .bind (addr_ok Z _ _ ht' hl) fun e2 A2 => .bind (climbG_ok R S M A2.1 _ _ _ _ hl.rev) fun o k => .bind (ih _ _ _ _ (ht'.take _) (ht'.drop _) (by rw [tk.1, eT, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add])) fun r q => .pure fun G => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c; obtain ⟨c, c'⟩ := c
    have d := dig_eq (S.rf j c').d
    have lk : toN (vb w lb) < 8 := Nat.lt_of_lt_of_le (toN_lt _) (Nat.pow_le_pow_right (n := 2) (j := 3) (by omega) (by simpa using A.2.2))
    have it := items_ok (seed := seed) R Z c lk A.2.1 eT d.2 35 0 y.1 (by simpa using g.1.length_eq) (by omega)
    have l1 : ((items E j 35 0 y.1).map R).length = 35 := by simpa using it.1
    have l2 : (o.1.map (rd w R)).length = 3 := by simpa using k.1
    rw [ev_var] at x0 x1
    rw [q fun i m => G i (List.mem_append_right _ m), ht, xmss, List.map_append, List.map_append, List.map_map, show rd w R ∘ Pc.lane = R from rfl, List.take_left' l1, List.drop_left' l1, List.take_left' l2, ← List.append_assoc, List.drop_left' (by rw [List.length_append, l1, l2]), tk.1, tk.2, k.2, g.2, List.reverse_reverse, ← it.2 fun i m => G i (List.mem_append_left _ m), b2, ← x0, ← x1, d.1, List.range_eq_range']
    rfl
variable (HT : ∀ q < E.nc, stW (fun i => w (col E q (1 + i))) = stE w h ∧ w (col E q 5) = tree)
include HT
theorem runs_ok {pb : Nat → Nat} {hp l X} (hl : l = 0 ∨ l = 32) (P : PF hp tree (fun i => w (pb i)) l) (e : stW hp = stE w h) (r) : ∀ s x,
    b64 (w (x (l / 16))) ++ b64 (w (x (l / 16 + 1))) = CH seed tree (if l = 0 then w (pb 0) else w (pb 1)) s X →
    OK (runs E pb r s x) fun y => b64 (w (y (l / 16))) ++ b64 (w (y (l / 16 + 1))) = CH seed tree (if l = 0 then w (pb 0) else w (pb 1)) 15 X := by
  have Z := S.toS0'
  induction r with
  | nil => intro s x g; exact .bind need_ok fun _ c => .pure (of_decide_eq_true c ▸ g)
  | cons r t ih =>
    obtain ⟨q, a, n⟩ := r; intro s x g
    refine .bind need_ok fun _ c => .bind (each_ok (fun _ => eqk_ok Z) _) fun _ e1 => .bind (each_ok (fun _ => eqk_ok Z) _) fun _ e2 => .bind (each_ok (fun _ => eqk_ok Z) _) fun _ e3 => ih _ _ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ev_var, List.mem_range, ev, ev_ck Z] at c e1 e2 e3
    have F := (S.rf q c.1.1).f _ c.1.2
    have H := (HT q c.1.1).1
    obtain ⟨P1, P2, _⟩ := P
    have : ∀ j ≤ n, b64 (w (col E q (a + 17 + 5 * j + l / 16))) ++ b64 (w (col E q (a + 17 + 5 * j + (l / 16 + 1)))) = CH seed tree (if l = 0 then w (pb 0) else w (pb 1)) (s + j) X := by
      intro j; induction j with
      | zero => intro _; rw [Nat.mul_zero, Nat.add_zero, e2 _ (by omega), e2 _ (by omega)]; exact g
      | succ j ij =>
        intro hj
        have f : FF' (fun i => w (col E q i)) a j l := hl.elim (· ▸ (F j (List.mem_range.2 hj)).1) (· ▸ (F j (List.mem_range.2 hj)).2)
        have k := ctl_ok (w (pb 0)) (w (pb 1)) (s + j) (by omega)
        have ec : w (col E q (a + 17 + 5 * j + 4)) = ctlK ((w (pb 0)).toNat % 16) ((w (pb 1)).toNat % 16) (s + j) := by rw [e3 j hj, ctlK, ← thK_eq]; exact congrArg (kmul _ · ^^^ _) P2
        simp only [ctlB, Bool.and_eq_true, beq_iff_eq, ← ec] at k
        have := lane_step (seed := seed) (H ▸ M) ((List.map_congr_left fun i m => congrArg (hf · l) (e1 i (List.mem_range.1 m))).trans (P1.trans (by rw [e, H]))) k.1.1.1 (by omega) f
        rw [show a + 17 + 5 * (j + 1) + l / 16 = a + 17 + 5 * j + 5 + l / 16 by omega, show a + 17 + 5 * (j + 1) + (l / 16 + 1) = a + 17 + 5 * j + 6 + l / 16 by omega, ← Nat.add_assoc s, CH_step, ← ij (by omega)]
        refine this.trans ?_
        rcases hl with rfl | rfl
        · rw [show 24 + 0 / 2 = 24 from rfl, k.1.1.2]; simp only [decide_eq_true_eq, if_true, Nat.add_assoc]
        · rw [show 24 + 32 / 2 = 40 from rfl, k.1.2]; simp only [decide_eq_true_eq, Nat.add_assoc, show ¬ 32 = 0 by omega, if_false]
    exact this n (Nat.le_refl _)
theorem pairs_ok (x pl) : ∀ p, OK (pairs E x pl p) fun ln => ∀ l ∈ ln, Lg seed tree (ev3 w l.i) (b64 (w l.a) ++ b64 (w l.b)) := by
  have Z := S.toS0'
  induction pl with
  | nil => intro p; exact .pure fun _ m => by cases m
  | cons r t ih =>
    intro p
    refine .bind need_ok fun _ c => .bind (eqk_ok Z) fun _ m0 => .bind (eqk_ok Z) fun _ m1 => .bind (eqk_ok Z) fun _ m2 => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ev_var, ev_ck Z] at c m0 m1 m2
    have P := (S.rf (p / 16) (by omega)).p (p % 16) (List.mem_range.2 (by omega))
    have H := HT (p / 16) (by omega)
    rw [H.2] at P
    have k := ctl_ok (w (col E (p / 16) (417 + 21 * (p % 16) + 0))) (w (col E (p / 16) (417 + 21 * (p % 16) + 1))) _ c.2
    have z := P.1.2.2; rw [P.1.2.1, thK_eq] at z; beta_reduce at z; rw [m2] at z
    simp only [ctlB, Bool.and_eq_true, z, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at k
    refine .bind ((runs_ok S M HT (.inl rfl) P.1 H.1 _ _ _ (CH_zero _ k.2.1)).and (runs_ok S M HT (.inr rfl) P.2 H.1 _ _ _ (CH_zero _ k.2.2))) fun y g => ?_
    refine .bind (eqk_ok Z) fun _ y0 => .bind (eqk_ok Z) fun _ y1 => .bind (eqk_ok Z) fun _ y2 => .bind (eqk_ok Z) fun _ y3 => .bind (ih _) fun o q => .pure ?_
    rw [ev_var] at y0 y1 y2 y3
    simp only [List.mem_cons, forall_eq_or_imp, Lg, ev3, ← y0, ← y1, ← y2, ← y3, ← m0, ← m1]
    exact ⟨g.1, g.2, q⟩
end SlhRows
