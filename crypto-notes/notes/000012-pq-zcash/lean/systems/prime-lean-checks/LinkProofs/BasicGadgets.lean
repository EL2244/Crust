import LinkProofs.NormalForms
/-! Basic gadgets. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab}
theorem ev_col (i : Nat) : ev y (col i) = y i := by rw [col, ev_cons, one_kmul, ev_nil, xz]
theorem w4_xor (a b c d e f g h : K) : w4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) = w4 a b c d ^^^ w4 e f g h := by
  have : (d ++ c ++ b ++ a) ^^^ (h ++ g ++ f ++ e) = (d ^^^ h) ++ (c ^^^ g) ++ (b ^^^ f) ++ (a ^^^ e) := by rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_append]
  exact this.symm
theorem w4_zero : w4 0 0 0 0 = 0 := by decide
theorem w4_nat (a b c d : K) : (w4 a b c d).toNat = a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat := by
  have e : ∀ {n} (x : BitVec n) (u : K), (x ++ u).toNat = x.toNat * 2 ^ 64 + u.toNat := fun x u => by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt u.isLt, Nat.shiftLeft_eq]
  show (d ++ c ++ b ++ a).toNat = _
  rw [e, e, e]; omega
theorem w4_inj {a b c d e f g h : K} (u : w4 a b c d = w4 e f g h) : a = e ∧ b = f ∧ c = g ∧ d = h := by
  have u := congrArg BitVec.toNat u; rw [w4_nat, w4_nat] at u
  have := a.isLt; have := b.isLt; have := c.isLt; have := e.isLt; have := f.isLt; have := g.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> omega
theorem w4_ext (w : W) : w4 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (w.extractLsb' 128 64) (w.extractLsb' 192 64) = w := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [w4_nat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
theorem val_add (x u : Dv) : (x.add u).val y = x.val y ^^^ u.val y := by simp only [Dv.val, Dv.add, ev_add, w4_xor]
theorem val_d0 : d0.val y = 0 := w4_zero
theorem val_dAt (i) : (dAt i).val y = wAt y i := by simp only [Dv.val, dAt, ev_col, wAt]
theorem val_int (a) : (int a).val y = num (ev y a).toNat := by
  apply BitVec.eq_of_toNat_eq; have := (ev y a).isLt
  rw [Dv.val, w4_nat, num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
def Un (y : Tab) (u : List Form) (n j : Nat) : Prop := j ≤ n ∧ u.map (ev y) = List.replicate j 0 ++ List.replicate (n + 1 - j) 1
theorem hot_ok {u n j} (h : Un y u n j) : (hot u).map (ev y) = List.replicate j 0 ++ 1 :: List.replicate (n - j) 0 := by
  have e : ∀ (u v : List Form), (List.zipWith add u v).map (ev y) = List.zipWith (· ^^^ ·) (u.map (ev y)) (v.map (ev y)) := fun u v => by
    simp only [List.map_zipWith, List.zipWith_map, ev_add]
  have a : ∀ m, List.zipWith (· ^^^ ·) (List.replicate m (1 : K)) (1 :: List.replicate m 1) = List.replicate m 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.zipWith_cons_cons, ih, xs]; rfl
  have b : ∀ m j, List.zipWith (· ^^^ ·) (List.replicate j (0 : K) ++ 1 :: List.replicate m 1) (0 :: (List.replicate j 0 ++ 1 :: List.replicate m 1)) = List.replicate j 0 ++ 1 :: List.replicate m 0 := fun m j => by
    induction j with
    | zero => simp only [List.replicate_zero, List.nil_append, List.zipWith_cons_cons, a, xz]
    | succ j ih => simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, ih, xz]
  rw [hot, e, List.map_cons, h.2, show n + 1 - j = n - j + 1 by have := h.1; omega, List.replicate_succ, ev_nil, b]
theorem ksum_hot : ∀ (j m) (l : List (Form × Form)), l.map (ev y ·.1) = List.replicate j 0 ++ 1 :: List.replicate m 0 → ksum y l = ev y l[j]!.2 := by
  have z : ∀ (m) (l : List (Form × Form)), l.map (ev y ·.1) = List.replicate m 0 → ksum y l = 0 := fun m l => by
    induction l generalizing m with
    | nil => intro; rfl
    | cons p l ih =>
      intro h
      cases m with
      | zero => cases h
      | succ m => obtain ⟨h1, h2⟩ := List.cons.inj h; rw [ksum_cons, ih _ h2, show ev y p.1 = _ from h1, zero_kmul, xz]
  intro j m l
  induction j generalizing l with
  | zero =>
    intro h
    cases l with
    | nil => cases h
    | cons p l => obtain ⟨h1, h2⟩ := List.cons.inj h; rw [ksum_cons, z _ _ h2, show ev y p.1 = _ from h1, one_kmul, xz]; rfl
  | succ j ih =>
    intro h
    cases l with
    | nil => cases h
    | cons p l => obtain ⟨h1, h2⟩ := List.cons.inj h; rw [ksum_cons, ih _ h2, show ev y p.1 = _ from h1, zero_kmul, zx]; rfl
theorem ksum_app (l m) : ksum y (l ++ m) = ksum y l ^^^ ksum y m := by
  induction l with
  | nil => exact (zx _).symm
  | cons p l ih => rw [List.cons_append, ksum_cons, ksum_cons, ih, BitVec.xor_assoc]
theorem eights_sum {α} (f : α → Form × Form) : ∀ n (l : List α), l.length ≤ n → (∀ g ∈ eights n l, ksum y (g.map f) = 0) → ksum y (l.map f) = 0
  | 0, [], _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | n + 1, a :: l, h1, h2 => by
    simp only [eights, List.forall_mem_cons] at h2
    rw [← List.take_append_drop 8 (a :: l), List.map_append, ksum_app, h2.1, eights_sum f n _ (by simp at h1 ⊢; omega) h2.2, xz]
def Path (X : Ctx) (y : Tab) (t : Tag) : W → List (Form × Dv × Dv × Dv) → Prop
  | _, [] => True
  | x, p :: l => ((ev y p.1 = 0 ∧ p.2.1.val y = x) ∨ (ev y p.1 = 1 ∧ p.2.2.1.val y = x)) ∧ Cl X y t [p.2.1.val y, p.2.2.1.val y] (p.2.2.2.val y) ∧ Path X y t (p.2.2.2.val y) l
def Lv (X : Ctx) (y : Tab) (u : W × W × W × K) : Prop := ∃ q < X.nb, let b := 256 * q
  (y (b + 167)).getLsbD 56 ∧ y (b + 166) = 0 ∧ u = (wAt y (b + 176), wAt y (b + 168), wAt y (b + 172), y (b + 167) &&& 0xff000000ff)
theorem fill_one (a : Option Dv) (d : Dv) {l t} (h : Fill l t) : Fill (a :: l) (a.getD d :: t) := by cases a; exacts [⟨_, _, rfl, h⟩, ⟨_, rfl, h⟩]
theorem fill_len : ∀ {l t}, Fill l t → t.length = l.length
  | [], _, h => by cases h; rfl
  | some _ :: _, _, ⟨_, e, h⟩ => by rw [e, List.length_cons, fill_len h]; rfl
  | none :: _, _, ⟨_, _, e, h⟩ => by rw [e, List.length_cons, fill_len h]; rfl
variable (o : X.Ok y)
include o
theorem ev_k (c : K) : ev y (X.k c) = c := by rw [Ctx.k, ev_cons, o.one, kmul_one, ev_nil, xz]
theorem val_cw (w : W) : (X.cw w).val y = w := by simp only [Dv.val, Ctx.cw, ev_k o, w4_ext]
theorem rows_ok {i a r} (h : r ∈ X.rows i a) : r.Holds y := let ⟨_, _, e⟩ := List.mem_filterMap.mp h; o.kq r (Array.mem_of_getElem? e)
theorem e_ok {a b : Form} (h : X.e a b = true) : ev y a = ev y b := xeq (by
  rw [← ev_add, ← o.m]
  exact (Bool.or_eq_true_iff.mp h).elim (fun e => by rw [of_decide_eq_true e, ev_nil]) fun e => (rows_ok o (List.contains_iff_mem.mp e)).symm)
theorem nf_ok (b f) : ev y (X.nf b f) = ev y f := by
  simp only [Ctx.nf]; split
  · cases e : List.find? _ _ with
    | none => exact o.m f
    | some g =>
      obtain ⟨r, h1, h2⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some e)
      split at h2
      · rename_i u; cases h2
        have := rows_ok o h1; rw [KR.Holds, u] at this
        rw [Option.getD_some, ev_add, ← this, o.m]; exact zx _
      · cases h2
  · exact o.m f
theorem ed_ok {a b : Dv} (h : X.ed a b = true) : a.val y = b.val y := by
  simp only [Ctx.ed, Bool.and_eq_true] at h; rw [Dv.val, Dv.val, e_ok o h.1.1.1, e_ok o h.1.1.2, e_ok o h.1.2, e_ok o h.2]
theorem eq1_ok {a b} : Sp (eq1 X a b) fun _ => ev y a = ev y b := Sp.chk.mono fun _ => e_ok o
theorem eqd_ok {a b} : Sp (eqd X a b) fun _ => a.val y = b.val y := Sp.chk.mono fun _ => ed_ok o
theorem dot_ok {ps c g} (h : g ∈ X.dot ps c) : ev y g = ksum y ps ^^^ ev y c := by
  rw [← canon_ok o.one o.m ⟨ps, c⟩]
  simp only [Ctx.dot] at h; split at h
  · rename_i e; rw [List.mem_singleton.mp h, e]; exact (zx _).symm
  · obtain ⟨r, h1, h2⟩ := List.mem_filterMap.mp h
    split at h2
    · rename_i e; cases h2; rw [ev_add, ← e, show ksum y r.ps = _ from rows_ok o h1]
    · cases h2
theorem has_ok {ps c} (h : X.has ps c = true) : ksum y ps = ev y c := xeq (dot_ok o (List.contains_iff_mem.mp h)).symm
theorem bit_ok {b} (h : X.bit b = true) : Bit (ev y b) := bit_of ((xz _).symm.trans (has_ok o h))
theorem val_nf (x : Dv) (b) : (x.nf X b).val y = x.val y := by simp only [Dv.nf, Dv.val, nf_ok o]
theorem kdot_ok {ps} : Sp (kdot X ps) fun c => KR.Holds y ⟨ps, c⟩ := Sp.any.mono fun c ⟨_, h1, h2⟩ => by cases h2; exact ((dot_ok o h1).trans (xz _)).symm
theorem kdot1 {a b} : Sp (kdot X [(a, b)]) fun c => ev y c = kmul (ev y a) (ev y b) := (kdot_ok o).mono fun _ h => h.symm.trans (xz _)
/-- With bits as first factors: the xor of the chosen words is 0. -/
theorem dot0_ok {ps} : Sp (dot0 X ps) fun _ => (∀ p ∈ ps, Bit (ev y p.1)) → ps.foldr (fun p s => (if ev y p.1 = 1 then p.2.val y else 0) ^^^ s) 0 = 0 := Sp.chk.mono fun _ h hb => by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at h
  have e : ps.foldr (fun p s => (if ev y p.1 = 1 then p.2.val y else 0) ^^^ s) 0 = w4 (ksum y (ps.map fun p => (p.1, p.2.a))) (ksum y (ps.map fun p => (p.1, p.2.b)))
      (ksum y (ps.map fun p => (p.1, p.2.c))) (ksum y (ps.map fun p => (p.1, p.2.d))) := by
    clear h
    induction ps with
    | nil => exact w4_zero.symm
    | cons p l ih =>
      simp only [List.foldr_cons, List.map_cons, ksum_cons, w4_xor, ih fun q hq => hb q (List.mem_cons_of_mem _ hq)]
      rcases hb p List.mem_cons_self with u | u <;> rw [u]
      · simp only [zero_kmul, w4_zero]; rfl
      · simp only [one_kmul]; rfl
  rw [e, has_ok o h.1, has_ok o h.2.1, has_ok o h.2.2.1, has_ok o h.2.2.2.1]; exact w4_zero
theorem nz_ok {r : KR} {x : Dv} (h1 : r.Holds y) (h2 : r.ps.map (·.2) = x.l.map (N X.m)) (e : x.val y = 0) : ev y r.c = 0 := by
  have z : ∀ l : List (Form × Form), (∀ p ∈ l.map (·.2), ev y p = 0) → ksum y l = 0 := fun l => by
    induction l with
    | nil => intro; rfl
    | cons p l ih => intro h; rw [List.map_cons, List.forall_mem_cons] at h; rw [ksum_cons, ih h.2, h.1, kmul_zero, xz]
  have := w4_inj (e.trans w4_zero.symm)
  refine h1.symm.trans (z _ ?_)
  simp only [h2, Dv.l, List.map_cons, List.map_nil, List.forall_mem_cons, o.m, this, true_and]; simp
theorem nzIf_ok {x b} : Sp (nzIf X x b) fun _ => x.val y = 0 → ev y b = 0 := Sp.chk.mono fun _ h e => by
  obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp h
  have h2 := of_decide_eq_true h2
  exact (e_ok o h2.2).symm.trans (nz_ok o (rows_ok o h1) h2.1 e)
theorem nzd_ok {x} : Sp (nzd X x) fun _ => x.val y ≠ 0 := (nzIf_ok o).mono fun _ h e => by have := h e; rw [ev_k o] at this; cases this
theorem by1_ok {b x} (hb : Bit (ev y b)) : Sp (by1 X b x) fun r => r.val y = if ev y b = 1 then x.val y else 0 :=
  (kdot1 o).bind fun _ h1 => (kdot1 o).bind fun _ h2 => (kdot1 o).bind fun _ h3 => (kdot1 o).bind fun _ h4 => .pure <| by
    simp only [Dv.val, h1, h2, h3, h4]
    rcases hb with u | u <;> simp only [u, zero_kmul, one_kmul, w4_zero] <;> rfl
theorem bitOn_ok {a} : Sp (bitOn X a) fun b => Bit (ev y b) := Sp.any.mono fun b ⟨_, _, h⟩ => by
  split at h
  · rename_i e; cases h; exact bit_ok o e
  · cases h
theorem gate_ok {x} : Sp (gate X x) fun r => (ev y r.1 = 0 ∧ r.2.val y = 0) ∨ (ev y r.1 = 1 ∧ r.2.val y = x.val y) :=
  (bitOn_ok o).bind fun b hb => (by1_ok o hb).bind fun _ h => .pure (hb.imp (fun u => ⟨u, by rw [h, u]; rfl⟩) fun u => ⟨u, by rw [h, u]; rfl⟩)
theorem rising_ok : ∀ {u : List Form} {n}, u.length = n + 1 → rising X u = true → ∃ j, Un y u n j
  | [a], 0, _, h => ⟨0, Nat.le_refl _, by rw [List.map_singleton, e_ok o h, ev_k o]; rfl⟩
  | a :: b :: l, n + 1, e, h => by
    simp only [rising, Bool.and_eq_true] at h
    obtain ⟨j, h1, h2⟩ := rising_ok (Nat.succ.inj e) h.2
    have := And.intro (bit_ok o h.1.1) ((xz _).symm.trans (has_ok o h.1.2))
    simp only [ev_add, ev_k o] at this
    rcases this.1 with u | u
    · exact ⟨j + 1, by omega, by rw [List.map_cons, h2, u, Nat.add_sub_add_right]; rfl⟩
    · cases j with
      | zero => exact ⟨0, by omega, by rw [List.map_cons, h2, u]; rfl⟩
      | succ j => injection h2 with h2; have := this.2; rw [u, h2, one_kmul] at this; cases this
theorem unary_ok {n} : Sp (unary X n) fun u => ∃ j, Un y u n j := Sp.any.mono fun u ⟨_, _, h⟩ => by
  split at h
  · rename_i e; cases h; exact rising_ok o e.1 e.2
  · cases h
theorem numF_ok {u n j} (h : Un y u n j) : ev y (numF (hot u)) = .ofNat 64 j := by
  have e : ∀ l : List (Form × Nat), ev y (l.foldr (fun x s => add (scl (.ofNat 64 x.2) x.1) s) []) = ksum y (l.map fun x => (x.1, X.k (.ofNat 64 x.2))) := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldr_cons, ev_add, ev_scl, ih, List.map_cons, ksum_cons, ev_k o, kmul_comm]
  have hl : j < (hot u).length := by have := congrArg List.length (hot_ok h); simp at this; omega
  rw [numF, e, ksum_hot j (n - j) _ (by rw [List.map_map, ← hot_ok h]; conv => rhs; rw [← List.zipIdx_map_fst 0 (hot u), List.map_map]
                                        rfl)]
  simp [hl, ev_k o]
theorem pick1_ok {l j m} (h : l.map (ev y ·.1) = List.replicate j 0 ++ 1 :: List.replicate m 0) : Sp (pick1 X l) fun t => ev y t = ev y l[j]!.2 :=
  Sp.any.mono fun t ⟨_, h1, e⟩ => by
    cases e
    have h1 := List.find?_some (Option.mem_toList.mp h1)
    have hl : j < l.length := by have := congrArg List.length h; simp at this; omega
    have := eights_sum (y := y) (fun p => (p.1, add p.2 t)) _ l (Nat.le_refl _) fun g hg => has_ok o (List.all_eq_true.mp h1 g hg)
    rw [ksum_hot j m _ (by rw [List.map_map]; exact h)] at this
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, ev_add] at this ⊢
    exact (xeq this).symm
theorem pickz_ok {u : List Form} {it : List Form} {n j} (h : Un y u n j) (hl : it.length = n + 1) : Sp (pick1 X ((hot u).zip it)) fun t => ev y t = ev y it[j]! := by
  have l1 : (hot u).length = n + 1 := by have := congrArg List.length (hot_ok h); have := h.1; simp at *; omega
  refine (pick1_ok o (j := j) (m := n - j) ?_).mono fun t e => e.trans ?_
  · rw [← hot_ok h]; conv => rhs; rw [← List.map_fst_zip (l₁ := hot u) (l₂ := it) (by omega), List.map_map]
    rfl
  · have := h.1
    rw [getElem!_pos _ j (by simp; omega), getElem!_pos it j (by omega), List.getElem_zip]
theorem pick_ok {u it n j} (h : Un y u n j) (hl : it.length = n + 1) : Sp (pick X u it) fun t => t.val y = it[j]!.val y :=
  have k := fun f : Dv → Form => pickz_ok o (it := it.map f) h (by rw [List.length_map, hl])
  (k _).bind fun _ h1 => (k _).bind fun _ h2 => (k _).bind fun _ h3 => (k _).bind fun _ h4 => .pure <| by
    have : j < it.length := by have := h.1; omega
    simp only [Dv.val, h1, h2, h3, h4, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]
theorem call_ok {key g m0 m1} {lf : K} (hg : [g, g ^^^ 0x7800000000000000].all fun b => b.getLsbD 56 ∧ b &&& 0xff000000ff = lf) : Sp (call X key g m0 m1) fun r =>
    Lv X y (key.val y, (m0.getD (dAt (r.1 + 168))).val y, (m1.getD (dAt (r.1 + 172))).val y, lf) ∧
    (dAt (r.1 + 184)).val y = X.z.cmp (key.val y) ((m0.getD (dAt (r.1 + 168))).val y) ((m1.getD (dAt (r.1 + 172))).val y) 0 lf ∧ Blk X.z y r.1 ∧
    ((ev y r.2 = 0 ∧ y (r.1 + 167) = g) ∨ (ev y r.2 = 1 ∧ y (r.1 + 167) = g ^^^ 0x7800000000000000)) := Sp.next.mono fun r ⟨q, hq, h⟩ => by
  simp only at h; split at h
  · rename_i h1; split at h
    · rename_i h2; cases h
      simp only [Bool.and_eq_true] at h1
      have g0 : ∀ (m : Option Dv) i, m.all (X.ed · (dAt i)) = true → (m.getD (dAt i)).val y = wAt y i := fun m i h => by
        cases m; exacts [val_dAt _, (ed_ok o h).trans (val_dAt _)]
      generalize scl ikap _ = b at h2
      have hb : Bit (ev y b) := bit_ok o h2.2
      have hc := congrArg (ev y) h2.1
      rw [o.m, ev_add, ev_col, ev_k o, ev_scl] at hc
      have hc : (ev y b = 0 ∧ y (256 * q + 167) = g) ∨ (ev y b = 1 ∧ y (256 * q + 167) = g ^^^ 0x7800000000000000) := hb.imp
        (fun u => ⟨u, xeq (by rw [hc, u, kmul_zero])⟩) fun u => ⟨u, xeq (by rw [← BitVec.xor_assoc, hc, u, kmul_one, xs])⟩
      have hy := of_decide_eq_true <| List.all_eq_true.mp hg (y (256 * q + 167)) (by rcases hc with u | u <;> simp only [u.2, List.mem_cons, true_or, or_true])
      have t0 : y (256 * q + 166) = 0 := (ev_col _).symm.trans (e_ok o h1.1.1.2)
      have B := (o.blk q hq (of_decide_eq_true h1.1.1.1.1)).1
      simp only [g0 _ _ h1.1.2, g0 _ _ h1.2, (ed_ok o h1.1.1.1.2).trans (val_dAt _), val_dAt]
      exact ⟨⟨q, hq, hy.1, t0, by rw [hy.2]⟩, by rw [B.1 hy.1, t0, hy.2], B, hc⟩
    · cases h
  · cases h
theorem hs_ok : ∀ {l s}, Sp (hs X s l) fun r => Fill l r.1 ∧ (∀ u ∈ (md X.z (s.val y) (r.1.map (·.val y))).1, Lv X y u) ∧ r.2.val y = (md X.z (s.val y) (r.1.map (·.val y))).2
  | [], _ => .pure ⟨rfl, by simp [md], rfl⟩
  | [a], _ => (call_ok o (lf := 0xa00000020) (by decide)).bind fun r h => .pure ⟨fill_one _ _ rfl, by simpa only [md, List.map_cons, List.map_nil, List.forall_mem_singleton, Option.getD_some, val_d0] using And.intro h.1 h.2.1⟩
  | [a, b], _ => (call_ok o (lf := 0xa00000040) (by decide)).bind fun r h => .pure ⟨fill_one _ _ (fill_one _ _ rfl), by simpa only [md, List.map_cons, List.map_nil, List.forall_mem_singleton] using And.intro h.1 h.2.1⟩
  | a :: b :: c :: l, _ => (call_ok o (lf := 64) (by decide)).bind fun r h => (hs_ok (l := c :: l)).bind fun ⟨t, v⟩ k => .pure ⟨fill_one _ _ (fill_one _ _ k.1), by
      cases t with
      | nil => cases fill_len k.1
      | cons t u => rw [h.2.1] at k; simp only [md, List.map_cons, List.forall_mem_cons] at k ⊢; exact ⟨⟨h.1, k.2.1⟩, k.2.2⟩⟩
theorem hh_ok {t l} : Sp (hh X t l) fun r => Fill l r.1 ∧ Cl X y t (r.1.map (·.val y)) (r.2.val y) := (hs_ok o).mono fun _ h => by rw [val_cw o] at h; exact h
theorem chunk_ok : Sp (chunk X) fun r => r.1.length = 16 ∧ Cl X y .ch (r.1.map (·.val y)) (r.2.val y) := (hh_ok o).mono fun _ h => ⟨fill_len h.1, h.2⟩
theorem climb_ok {t x n} : Sp (climb X t x n) fun l => l.length = n ∧ Path X y t (x.val y) l := by
  induction n generalizing x with
  | zero => exact .pure ⟨rfl, trivial⟩
  | succ n ih =>
    refine (call_ok o (lf := 0xa00000040) (by decide)).bind fun r h => (eqd_ok o).bind fun _ e => ih.bind fun l k => .pure ⟨congrArg (· + 1) k.1, ?_, ?_, k.2⟩
    · simp only [e, val_dAt]
      exact h.2.2.2.imp (fun u => ⟨u.1, h.2.2.1.2.1 (by rw [u.2]; decide)⟩) fun u => ⟨u.1, h.2.2.1.2.2 (by rw [u.2]; decide)⟩
    · rw [val_cw o] at h; exact ⟨List.forall_mem_singleton.mpr h.1, h.2.1⟩
theorem out_ok {a b : HF} : Sp (out X a b) fun _ => a.val y = b.val y := Sp.chk.mono fun _ h => by
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [HF.val, HF.val, e_ok o h1, e_ok o h2, e_ok o h3, e_ok o h4, ed_ok o h5, ed_ok o h6, ed_ok o h7, ed_ok o h8, ed_ok o h9]
end PrimeDesign.CircuitLink
