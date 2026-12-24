import LinkProofs.SignerArithmetic
import LinkProofs.LoadTest
import Proofs.Lists
/-! The signer's rows imply the verifier. -/
namespace PrimeDesign.CircuitLink.HashSigner
variable {X : Ctx} {y : Tab} {P : Par} {k : Dv}
/-- c agrees with the table's live blocks. -/
def Ag (X : Ctx) (y : Tab) (c : Cmp) : Prop := ∀ q < X.nb, X.one / 256 ≤ q → let b := 256 * q
  let o := c (wAt y (b + 176), wAt y (b + 168), wAt y (b + 172), y (b + 166), y (b + 167) &&& 0xff000000ff)
  (y (b + 167)).getLsbD 56 → wAt y (b + 184) = o.1 ∧ (X.ad → (y (b + 167)).getLsbD 63 → wAt y (b + 180) = o.2)
abbrev V (y : Tab) (l : List Form) : List K := l.map (ev y)
def hv (y : Tab) (x : VF) : Val := (ev y x.1, ev y x.2.1, ev y x.2.2)
theorem hv_l (x : VF) : V y x.l = (hv y x).l := rfl
theorem ctl : ∀ n ≤ 8, ∀ f ≤ 10, ∀ e ∈ [(0x100000000000000 : K), 0x8100000000000000], (BitVec.ofNat 64 (8 * n + 2 ^ 32 * f) ^^^ e).getLsbD 56 ∧
    (BitVec.ofNat 64 (8 * n + 2 ^ 32 * f) ^^^ e) &&& 0xff000000ff = .ofNat 64 (8 * n + 2 ^ 32 * f) ∧ (BitVec.ofNat 64 (8 * n + 2 ^ 32 * f) ^^^ e).getLsbD 63 = e.getLsbD 63 :=
  fun n hn f hf => by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; revert f; revert n; decide +kernel
theorem lbs_val (x : Dv) : lbs (x.val y) = V y x.l := by
  have := w4_inj (w4_ext (x.val y)); simp only [lbs, lb, Dv.l, List.map, this]
theorem lb_val (x : Dv) : lb (x.val y) 0 = ev y x.a ∧ lb (x.val y) 1 = ev y x.b ∧ lb (x.val y) 2 = ev y x.c ∧ lb (x.val y) 3 = ev y x.d := by
  simpa only [lbs, Dv.l, List.map, List.cons.injEq, and_true] using lbs_val (y := y) x
theorem th_cut {c s l} {d : Dv} (h : d.val y = (hash c s l).1) : hv y (cut d) = th c s l := by
  rw [th, ← h, (lb_val _).1, (lb_val _).2.1, (lb_val _).2.2.1]; rfl
theorem climb_cons {c s a h j x z} : ∀ {l : List Val} {u}, climb c s a h j x (z :: l ++ [u]) = climb c s a (h + 1) (j / 2) (th c s (a (h + 1) (j / 2) ++ pair j x z)) (l ++ [u])
  | [], _ => rfl
  | _ :: _, _ => rfl
attribute [local irreducible] Dv.val ev call
variable (o : X.Ok y)
include o
theorem cpG_ok {n f e} (h : n ≤ 8 ∧ f ≤ 10) (he : e ∈ [(0x100000000000000 : K), 0x8100000000000000]) : Sp (cpG X k n f e) fun i => ∀ c, Ag X y c →
    wAt y (i + 184) = (call c (k.val y) (V y (msg i n)) f).1 ∧ (X.ad → e.getLsbD 63 → wAt y (i + 180) = (call c (k.val y) (V y (msg i n)) f).2) :=
  Sp.next.mono fun r ⟨q, hq, h0⟩ => by
  simp only at h0; split at h0
  · rename_i h1; cases h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have g := e_ok o h1.1.2
    rw [ev_col, ev_k o] at g
    have u := ctl n h.1 f h.2 e he
    simp only [← g] at u
    intro c a
    have m : ∀ j < 8, (V y (msg (256 * q) n)).getD j 0 = y (256 * q + (168 + j)) := fun j hj => by
      by_cases t : j < n
      · simp [msg, t, ev_col]
      · rw [← ev_col (y := y), e_ok o (List.all_eq_true.mp h1.2 j (List.mem_range'_1.mpr (by omega))), ev_nil]; simp [msg, t]
    have a := a q hq h1.1.1.1.1 u.1
    rw [u.2.1, u.2.2, ← ev_col (y := y) (256 * q + 166), e_ok o h1.1.1.2, ev_nil] at a
    have w : ∀ j ≤ 4, wd (V y (msg (256 * q) n)) j = wAt y (256 * q + (168 + j)) := fun j _ => by
      simp (disch := omega) only [wd, wAt, m, Nat.add_assoc]
    rw [call, w 0 (by decide), w 4 (by decide),
      ed_ok o h1.1.1.1.2, val_dAt, List.length_map, msg, List.length_map, List.length_range]
    exact a
  · cases h0
theorem eqs_ok : ∀ {a b}, Sp (eqs X a b) fun _ => V y a = V y b
  | [], [] => .pure rfl
  | _ :: _, _ :: _ => (eq1_ok o).bind fun _ e => eqs_ok.mono fun _ h => List.cons_eq_cons.mpr ⟨e, h⟩
  | [], _ :: _ => Sp.chk.mono fun _ h => by cases h
  | _ :: _, [] => Sp.chk.mono fun _ h => by cases h
theorem plainG_ok {n f} (h : n ≤ 8 ∧ f ≤ 10) : Sp (plainG X k n f) fun r => r.1.length = n ∧ ∀ c, Ag X y c → r.2.val y = (call c (k.val y) (V y r.1) f).1 :=
  (cpG_ok o h List.mem_cons_self).bind fun _ g => .pure ⟨by simp [msg], fun c a => (val_dAt _).trans (g c a).1⟩
theorem hashG_ok {s n} : Sp (hashG X s n) fun r => r.1.length = n ∧ ∀ c, Ag X y c → r.2.val y = (hash c (s.val y) (V y r.1)).1 := by
  unfold hashG; split
  · rename_i h; exact (plainG_ok o ⟨h, by decide⟩).mono fun r g => ⟨g.1, fun c a => by rw [hash, if_pos (by rwa [List.length_map, g.1]), g.2 c a]⟩
  · refine (plainG_ok o (by decide)).bind fun a ha => hashG_ok.bind fun b hb => .pure ⟨by rw [List.length_append]; omega, fun c g => ?_⟩
    have l : (V y a.1).length = 8 := by rw [List.length_map, ha.1]
    rw [hash, V, List.map_append, if_neg (by rw [List.length_append, l, List.length_map]; omega), List.take_left' l, List.drop_left' l, ← ha.2 c g, hb.2 c g]
termination_by n
theorem freeG_ok {l n} : Sp (freeG X k l n) fun r => r.1.length = n ∧ ∀ c, Ag X y c → hv y (cut r.2) = th c (k.val y) (V y l ++ V y r.1) :=
  (hashG_ok o).bind fun r h => (eqs_ok o).bind fun _ e => .pure ⟨by rw [List.length_drop, h.1]; omega, fun c g => by
    rw [← e, ← List.map_append, List.take_append_drop]; exact th_cut (h.2 c g)⟩
theorem upG_ok {j x w} : Sp (upG X j x w) fun u => ∃ z, nt y u < 2 ^ 63 → nt y u = nt y j / 2 ∧ V y w = pair (nt y j) (hv y x) z := by
  unfold upG; split
  · rename_i p q r s t u
    refine (bitOn_ok o).bind fun b hb => Sp.chk.bind fun _ g => (quoG_ok o).mono fun j' e =>
      ⟨if ev y b = 0 then hv y (s, t, u) else hv y (p, q, r), fun h => ?_⟩
    simp only [Bool.and_eq_true] at g
    have w : ∀ {a c d}, X.has [(b, add a c)] (add a d) = true → kmul (ev y b) (ev y a ^^^ ev y c) = ev y a ^^^ ev y d := fun h => by
      rw [← ev_add, ← ev_add]; exact (xz _).symm.trans (has_ok o h)
    have g1 := w g.1.1; have g2 := w g.1.2; have g3 := w g.2
    have z : ev y b = 0 ∧ nt y b = 0 ∨ ev y b = 1 ∧ nt y b = 1 := hb.imp (fun e => ⟨e, by rw [nt, e]; rfl⟩) fun e => ⟨e, by rw [nt, e]; rfl⟩
    have e1 : nt y j = nt y b + 2 ^ 1 * nt y j' := (congrArg BitVec.toNat e).trans (nt_dig (by decide) (by omega) (by omega))
    refine ⟨by omega, ?_⟩
    rcases z with z | z <;> rw [z.1] at g1 g2 g3 ⊢
    · rw [zero_kmul] at g1 g2 g3
      rw [pair, if_pos (by omega), if_pos rfl, hv, ← xeq g1.symm, ← xeq g2.symm, ← xeq g3.symm]; rfl
    · rw [one_kmul, BitVec.xor_right_inj] at g1 g2 g3
      rw [pair, if_neg (by omega), if_neg (by decide), hv, hv, ← g1, ← g2, ← g3]; rfl
  · exact Sp.chk.bind fun _ h => by cases h
theorem climbG_ok {a} : ∀ {n h j x}, Sp (climbG X k a h j x n) fun t => ∃ zs : List Val, zs.length = n ∧ ∀ m, nt y t.2 < 2 ^ m → m + n ≤ 64 →
    nt y j < 2 ^ (m + n) ∧ nt y t.2 = nt y j / 2 ^ n ∧ ∀ A, (∀ i u, i ≤ h + n → nt y u < 2 ^ (m + n) → V y (a i u) = A i (nt y u)) → ∀ c, Ag X y c →
    ∀ z, pair (nt y t.2) (hv y t.1) z = climb c (k.val y) A h (nt y j) (hv y x) (zs ++ [z])
  | 0, _, _, _ => .pure ⟨[], rfl, fun _ h _ => ⟨h, (Nat.div_one _).symm, fun _ _ _ _ _ => rfl⟩⟩
  | n + 1, h, j, x => (hashG_ok o).bind fun r ⟨_, hc⟩ => (upG_ok o).bind fun j' ⟨z, e1⟩ => (eqs_ok o).bind fun _ e2 => climbG_ok.mono fun t ⟨zs, t2, t3⟩ =>
      ⟨z :: zs, congrArg (· + 1) t2, fun m h1 h2 => by
    obtain ⟨k1, k2, k4⟩ := t3 m h1 (by omega)
    have p : 2 ^ (m + n) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨d, e3⟩ := e1 (by omega)
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ 2 n, Nat.mul_comm (2 ^ n), ← Nat.div_div_eq_div_mul, ← d]
    refine ⟨by omega, k2, fun A hA c a u => ?_⟩
    rw [climb_cons, ← d, k4 A (fun i u a b => hA i u (by omega) (by omega)) c a, ← hA _ _ (by omega) (by omega), ← e2, ← e3, ← List.map_append, List.take_append_drop,
      th_cut (hc c a)]⟩
omit o
def Hn.Ok (y : Tab) (n : Hn) : Prop := (Bit (ev y n.b0) ∧ Bit (ev y n.b1) ∧ Bit (ev y n.b2) ∧ Bit (ev y n.b3)) ∧ kmul (ev y n.b0) (ev y n.b1) = ev y n.m01 ∧
  kmul (ev y n.b0) (ev y n.b2) = ev y n.m02 ∧ kmul (ev y n.b1) (ev y n.b2) = ev y n.m12 ∧ kmul (ev y n.b1) (ev y n.m02) = ev y n.m7
def ix (a b c : K) : Nat := 1 * a.toNat + 2 * b.toNat + 4 * c.toNat
theorem mob_ok {n : Hn} (h : n.Ok y) (f : Nat → Form) : ksum y (mob n f) ^^^ ev y (f 0) = ev y (f (ix (ev y n.b0) (ev y n.b1) (ev y n.b2))) := by
  obtain ⟨⟨b0, b1, b2, _⟩, h1, h2, h3, h4⟩ := h
  simp only [mob, ksum_cons, ev_add, ← h4, ← h1, ← h2, ← h3]
  refine (mob_id ..).trans ?_
  have m := fun {b} (h : Bit b) => mux_bit h fun i => ev y (f i)
  rw [m b0 0 1, m b0 2 1, m b0 4 1, m b0 6 1, Nat.zero_add, Nat.add_comm 2, m b1, Nat.add_comm 4, Nat.add_comm 6, m b1 (_ + 4) 2, Nat.add_right_comm, m b2, ix]
theorem selG_ok (o : X.Ok y) {n : Hn} (h : n.Ok y) {f ex u} : Sp (selG X n f ex u) fun _ =>
    ev y u = ev y (f (ix (ev y n.b0) (ev y n.b1) (ev y n.b2) + 8 * nt y n.b3)) ^^^ ksum y ex :=
  (kdot_ok o).bind fun d (e : ksum y _ = ev y d) => Sp.chk.mono fun _ q => by
    have q := has_ok o q
    rw [ksum_app, ksum_cons, ev_add, ← e, mob_ok h fun x => add (f x) (f (x + 8)), ev_add, ev_add] at q
    rw [← mux_bit h.1.2.2.2 fun i => ev y (f i), mux]
    conv => rhs; lhs; lhs; rw [← mob_ok h]
    rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm (ev y (f 0)), ← BitVec.xor_assoc, q, BitVec.xor_assoc, xs, xz]
theorem go15 {a b c d : K} (ha : Bit a) (hb : Bit b) (hc : Bit c) (hd : Bit d) : ix a b c + 8 * d.toNat ≤ 15 ∧ kmul d (kmul b (kmul a c)) = if ix a b c + 8 * d.toNat = 15 then 1 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp only [zero_kmul, one_kmul] <;> decide
theorem ut {u t : K} {p : Prop} [Decidable p] (h : Bit u) (h1 : (if p then 1 else 0) = u ^^^ t) (h2 : kmul u t = 0) :
    ∃ q ≤ 2, (u = if q = 1 then 1 else 0) ∧ (t = if q = 2 then 1 else 0) ∧ (q ≠ 0 ↔ p) ∧ u.toNat + 2 ^ 1 * t.toNat = q ∧ u.toNat < 2 := by
  rcases h with rfl | rfl
  · rw [zx] at h1; subst h1; by_cases z : p
    · exact ⟨2, by simp [z]⟩
    · exact ⟨0, by simp [z]⟩
  · rw [one_kmul] at h2; subst h2; by_cases z : p
    · exact ⟨1, by simp [z]⟩
    · rw [if_neg z] at h1; cases h1
def Rel (y : Tab) (r : Rw) (x : Rv) : Prop := (x.i < 77 ∧ ∀ h < 2, ev y (r.c h) = .ofNat 64 (2 ^ x.i / 2 ^ (64 * h))) ∧ hv y r.v = x.v ∧ x.p ≤ 2 ∧
  (ev y r.u = if x.p = 1 then 1 else 0) ∧ ev y r.t = if x.p = 2 then 1 else 0
def En (y : Tab) (e : List Form) (i : Nat) : Val := (ev y e[3 * i]!, ev y e[3 * i + 1]!, ev y e[3 * i + 2]!)
def Inv (X : Ctx) (y : Tab) (k : Dv) (a : Form) (l : Nat) (e : List Form) (R : List Rw) : Prop := ∃ L, All2 (Rel y) R L ∧ Lk (En y e) L ∧
  ∀ x ∈ L, ∀ c, Ag X y c → x.o = th c (k.val y) ([ev y a, ad 1 l x.p] ++ x.v.l ++ [.ofNat 64 (2 ^ x.i), .ofNat 64 (2 ^ x.i / 2 ^ 64)])
theorem rowsG_ok (o : X.Ok y) {a l e} (hl : l < 15) : ∀ {j R}, Inv X y k a l e R → Sp (rowsG X k a l e R j) fun r => Inv X y k a l e r ∧ r.length = R.length + j
  | 0, _, i => .pure ⟨i, rfl⟩
  | j + 1, R, ⟨L, i1, i2, i3⟩ => by
    refine Sp.bind (P := fun r => (R = [] → ev y r.u = ev y r.t) → Inv X y k a l e (r :: R)) ((freeG_ok o).bind ?_) fun r g => Sp.chk.bind fun _ q =>
      (rowsG_ok o hl (g fun z => by subst z; exact e_ok o q)).mono fun _ w => ⟨w.1, by rw [w.2, List.length_cons]; omega⟩
    rintro ⟨_ | ⟨w0, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨m0, _ | ⟨m1, _ | _⟩⟩⟩⟩⟩⟩, d⟩ ⟨t1, t2⟩ <;> cases t1
    refine Sp.bind (P := fun _ => True) (Sp.any.mono fun _ _ => trivial) fun n _ => (kdot1 o).bind fun s hs => ?_
    dsimp only
    generalize N X.m _ = u
    refine (eq1_ok o).bind fun _ (e0 : ev y w0 = _) => Sp.chk.bind fun _ q => ?_
    have w : ∀ {a b c}, X.has [(a, b)] c = true → kmul (ev y a) (ev y b) = ev y c := fun h => (xz _).symm.trans (has_ok o h)
    simp only [List.all_cons, Bool.and_eq_true] at q
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, qa, qb, _⟩ := q
    have hn : n.Ok y := ⟨⟨bit_ok o q0, bit_ok o q1, bit_ok o q2, bit_ok o q3⟩, w q5, w q6, w q7, w q8⟩
    refine (selG_ok o hn).bind fun _ s1 => (selG_ok o hn).bind fun _ s2 => (selG_ok o hn).bind fun _ s3 => (selG_ok o hn).bind fun _ (s4 : ev y m0 = _) =>
      (selG_ok o hn).bind fun _ (s5 : ev y m1 = _) => .pure fun (z : R = [] → ev y u = ev y (add s u)) => ?_
    obtain ⟨g1, g2⟩ := go15 hn.1.1 hn.1.2.1 hn.1.2.2.1 hn.1.2.2.2
    rw [w q6, w q8, ← hs] at g2
    have su : ev y s = ev y u ^^^ ev y (add s u) := by rw [ev_add, BitVec.xor_comm (ev y s), ← BitVec.xor_assoc, xs, zx]
    generalize add s u = t at *
    obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := ut (bit_ok o q4) (g2.symm.trans su) ((w qa).trans ev_nil)
    have dg : nt y (dig u 1 t) = p := (nt_dig (by decide) p6 (by unfold nt; omega)).trans p5
    rw [show ksum y [] = 0 from rfl, xz] at s1 s2 s3
    rw [ksum_cons, show ksum y [] = 0 from rfl, xz, g2] at s4 s5
    generalize ix _ _ _ + _ = x at *
    suffices ∃ i < 77, (ev y m0 = .ofNat 64 (2 ^ i) ∧ ev y m1 = .ofNat 64 (2 ^ i / 2 ^ 64)) ∧
        (p = 0 ∧ hv y (cut d) = En y e i ∨ ∃ s, L[0]? = some s ∧ p ≠ 0 ∧ (p = 1 → s.p ≠ 2) ∧ s.i = i ∧ hv y (cut d) = s.v) by
      obtain ⟨i, a1, a2, a3⟩ := this
      refine ⟨⟨i, p, hv y (v0, v1, v2), hv y (cut d)⟩ :: L, .cons ⟨⟨a1, fun h hh => ?_⟩, rfl, p1, p2, p3⟩ i1, fun j x g => ?_, List.forall_mem_cons.mpr ⟨fun c g => ?_, i3⟩⟩
      · rcases show h = 0 ∨ h = 1 by omega with rfl | rfl
        · exact a2.1.trans (congrArg _ (Nat.div_one _).symm)
        · exact a2.2
      · cases j with
        | zero => cases g; exact ⟨p1, a3⟩
        | succ j => exact i2 j x g
      · have := t2 c g
        simp only [List.map, e0, ev_adF o (show 1 + 16 * l < 2 ^ 14 by omega) (show nt y (dig u 1 t) < _ by omega), dg, a2] at this
        exact this
    by_cases c : x = 15
    · rw [if_pos c] at s1 s2 s3 s4 s5 g2
      rw [if_pos c, ev_nil, zx, one_kmul] at s4 s5
      cases i1 with
      | nil => rw [su, z rfl, xs] at g2; cases g2
      | cons r _ =>
        refine ⟨_, r.1.1, ⟨s4.trans ((r.1.2 0 (by decide)).trans (congrArg _ (Nat.div_one _))), s5.trans (r.1.2 1 (by decide))⟩,
          .inr ⟨_, rfl, p4.mpr c, fun a b => ?_, rfl, by rw [← r.2.1, hv, cut, s1, s2, s3]; rfl⟩⟩
        have := w qb
        rw [p2, if_pos a, one_kmul, ev_nil, List.headD_cons, r.2.2.2.2, if_pos b] at this; cases this
    · rw [if_neg c] at s1 s2 s3 s4 s5
      rw [if_neg c, zero_kmul, xz, kn, ev_k o] at s4 s5
      exact ⟨bas j + x, by unfold bas; omega, ⟨s4, s5⟩, .inl ⟨Decidable.not_not.mp (mt p4.mp c), by rw [hv, cut, s1, s2, s3]; rfl⟩⟩
theorem covG_ok (o : X.Ok y) {h f} : ∀ {g}, Sp (covG X h f g) fun w => ev y w = ksum y (g.flatten.map fun r => (r.c h, f r))
  | [] => .pure ev_nil
  | _ :: _ => (kdot_ok o).bind fun d (e : ksum y _ = ev y d) => (covG_ok o).bind fun _ h => .pure <| by
    rw [List.flatten_cons, List.map_append, ksum_app, ← h, e, ev_add]
theorem par_bit {f : Rw → Form} {q h i} (hh : h < 2) (hi : i < 64) (hf : ∀ r x, Rel y r x → ev y (f r) = if x.p = q then 1 else 0) : ∀ {R L}, All2 (Rel y) R L →
    ((ksum y (R.map fun r => (r.c h, f r))).getLsbD i = true ↔ (L.map tg).count (i + 64 * h, q) % 2 = 1)
  | _, _, .nil => by simp [ksum]
  | _, _, .cons (b := x) g t => by
    have := par_bit hh hi hf t
    have u : (kmul (.ofNat 64 (2 ^ x.i / 2 ^ (64 * h))) (if x.p = q then 1 else 0)).getLsbD i = (tg x == (i + 64 * h, q)) := by
      split <;> rename_i z
      · rw [kmul_one, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.testBit_two_pow]; exact Bool.eq_iff_iff.mpr (by simp [tg, hi, z])
      · rw [kmul_zero]; simp [tg, z]
    rw [List.map_cons, List.map_cons, ksum_cons, BitVec.getLsbD_xor, g.1.2 h hh, hf _ _ g, u, List.count_cons]
    cases tg x == (i + 64 * h, q) <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, this] <;> simp <;> omega
theorem bitsG_ok (o : X.Ok y) {h R L} (hh : h < 2) (r : R.length = 84) (i1 : All2 (Rel y) R L) : Sp (bitsG X h (eights 84 R.reverse)) fun p => ∀ i < 64, ∀ q < 3,
    q < ((ev y p.1).getLsbD i).toNat + 2 * ((ev y p.2).getLsbD i).toNat ↔ (L.map tg).count (i + 64 * h, q) % 2 = 1 :=
  (covG_ok o).bind fun a c0 => (covG_ok o).bind fun b c1 => (covG_ok o).bind fun c c2 => (band_ok o).bind fun _ e1 => (eq1_ok o).bind fun _ e2 => .pure fun i hi q hq => by
    rw [eights_flat _ _ (by rw [List.length_reverse, r]), List.map_reverse, ksum_rev] at c0 c1 c2
    have b0 := par_bit (q := 0) (f := fun r => add (add r.u r.t) (X.k 1)) hh hi (fun r x h => by
      have := h.2.2.1; rw [ev_add, ev_add, ev_k o, h.2.2.2.1, h.2.2.2.2]; rcases show x.p = 0 ∨ x.p = 1 ∨ x.p = 2 by omega with e | e | e <;> rw [e] <;> decide) i1
    have b1 := par_bit (f := (·.u)) hh hi (fun _ _ h => h.2.2.2.1) i1
    have b2 := par_bit (f := (·.t)) hh hi (fun _ _ h => h.2.2.2.2) i1
    rw [← c0] at b0; rw [← c1] at b1; rw [← c2] at b2
    have e := congrArg (·.getLsbD i) (e1.symm.trans e2)
    simp only [ev_add, BitVec.getLsbD_xor, BitVec.getLsbD_and] at e ⊢
    revert e
    rcases show q = 0 ∨ q = 1 ∨ q = 2 by omega with rfl | rfl | rfl <;> simp only [← b0, ← b1, ← b2] <;>
      cases (ev y a).getLsbD i <;> cases (ev y b).getLsbD i <;> cases (ev y c).getLsbD i <;> decide
theorem leafG_ok (o : X.Ok y) {l a u} (hl : l < 15) : Sp (leafG X k l a u) fun x => let d := (List.range 76).map (digit (hv y (cut u)))
    (81 ≤ d.sum ∧ d.sum ≤ 84) ∧ ∃ vs : List Val, vs.length = 77 ∧ ∀ c, Ag X y c → hv y x = leaf c (k.val y) l (nt y a) (d ++ [84 - d.sum]) vs := by
  refine (freeG_ok o).bind fun e ⟨e1, e2⟩ => (freeG_ok o).bind fun f ⟨f1, f2⟩ =>
    (rowsG_ok o hl ⟨[], .nil, fun _ _ h => (by cases h), fun _ h => by cases h⟩).bind fun R ⟨⟨L, i1, i2, i3⟩, r⟩ => (bitsG_ok o (by decide) r i1).bind fun p hp =>
    (bitsG_ok o (by decide) r i1).bind fun q hq => (eq1_ok o).bind fun _ pa => (eq1_ok o).bind fun _ pb => (band_ok o).bind fun lo l1 => (band_ok o).bind fun mi l2 =>
    (quoG_ok o).bind fun hi l3 => (quoG_ok o).bind fun s s1 => Sp.chk.bind fun _ s2 => (quoG_ok o).bind fun t t1 => Sp.chk.bind fun _ t2 =>
    (sumG_ok o).bind fun _ hs => .pure ?_
  have bt : ∀ {b}, X.bit b = true → nt y b < 2 := fun h => by rcases bit_ok o h with e | e <;> rw [nt, e] <;> decide
  have s2 := bt s2; have t2 := bt t2
  have l1 : nt y lo = nt y u.c % 2 ^ 12 := by rw [nt, l1, ev_k o, BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  have l3 : nt y hi = nt y u.c / 2 ^ 12 % 2 ^ 12 := quo_eq (by decide) l3 (by
    rw [nt_nil, Nat.xor_zero, nt, l2, ev_k o, BitVec.toNat_and, show (0xfff000 : K).toNat = 0 + 2 ^ 12 * (2 ^ 12 - 1) from rfl]
    conv => lhs; rw [← Nat.mod_add_div (ev y u.c).toNat (2 ^ 12)]
    rw [and_dig (Nat.mod_lt _ (by decide)) (by decide), Nat.and_zero, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod])
  have s1 : nt y q.1 = _ := (congrArg BitVec.toNat s1).trans (nt_dig (by decide) (by omega) (by omega))
  have t1 : nt y q.2 = _ := (congrArg BitVec.toNat t1).trans (nt_dig (by decide) (by omega) (by omega))
  have w := nt_dig (y := y) (a := q.2) (b := q.2) (n := 16) (by decide) (by omega) (by omega)
  rw [nt_dig (by decide) (by omega) (by omega), w] at hs
  obtain ⟨d1, d2, d3⟩ := slack (v := hv y (cut u)) s2 t2 (l1 ▸ s1) (l3 ▸ t1) hs
  obtain ⟨vs, hvs⟩ := Classical.axiomOfChoice (i2.vals (d := full (hv y (cut u)) (nt y q.1) (nt y q.2)) (fun x m => let ⟨_, _, h, _⟩ := i1.right x m; h.1.1)
    (by rw [d1, ← i1.len, r]; rfl) (full_le _ _ _) fun i hi z hz => by
      unfold full; split
      · rw [digit, if_pos ‹_›]; have := hp i ‹_› z hz; rw [pa, pb] at this; exact this
      · have := hq (i - 64) (by omega) z hz; rw [show i - 64 + 64 * 1 = i by omega] at this; exact this)
  refine ⟨d3, (List.range 77).map vs, by simp, fun c g => ?_⟩
  have e2 := e2 c g; have f2 := f2 c g
  simp only [V, List.map_append, List.map_cons, List.map_nil, ev_adF o (show 2 + 16 * l < 2 ^ 14 by omega) (r := []) (by rw [nt_nil]; decide),
    ev_adF o (show 2 + 16 * l < 2 ^ 14 by omega) (r := kn X 1) (by rw [nt_kn o (by decide)]; decide), nt_nil, nt_kn o (show 1 < 2 ^ 64 by decide)] at e2 f2
  have z : (((List.range 77).map vs).zip ((List.range 77).map (full (hv y (cut u)) (nt y q.1) (nt y q.2)))).zipIdx =
      (List.range 77).map fun i => ((vs i, full (hv y (cut u)) (nt y q.1) (nt y q.2) i), i) := List.ext_getElem (by simp) (by simp)
  have n : (e.1 ++ f.1).length = 231 := by rw [List.length_append, e1, f1]
  have h : ((List.range 77).flatMap fun i => (chain c (k.val y) (nt y a) l i (full (hv y (cut u)) (nt y q.1) (nt y q.2) i) (vs i)).l) = V y (e.1 ++ f.1) :=
    (List.flatMap_congr fun i m => by
      have := List.mem_range.mp m
      rw [hvs i this (chain c (k.val y) (nt y a) l) (fun _ _ => rfl) fun x m => by rw [chain, i3 x m c g, ← ev_nt]]
      generalize e.1 ++ f.1 = E at n
      simp [En, Val.l, show 3 * i < E.length by omega, show 3 * i + 1 < E.length by omega, show 3 * i + 2 < E.length by omega]).trans
      (triples 77 _ (by rw [List.length_map, n]))
  have l : (e.1.map (ev y)).length = 117 := by rw [List.length_map, e1]
  simp only [leaf, ← d2, z, List.flatMap_map, h, V, List.map_append, List.take_left' l, List.drop_left' l, ← ev_nt, ← e2, f2, ← hv_l]
/-- The call r under key k. -/
def Call (X : Ctx) (y : Tab) (k : Dv) (r : List Form × Dv) : Prop := r.1.length = 8 ∧ ∀ c, Ag X y c → r.2.val y = (hash c (k.val y) (V y r.1)).1
theorem two {α} [Inhabited α] : ∀ {l : List α}, l.length = 8 → l = [l[0]!, l[1]!] ++ l.drop 2
  | _ :: _ :: _, _ => rfl
theorem layersG_ok (o : X.Ok y) : ∀ {hs r}, hs.sum ≤ 64 → hs.length < 14 → (∀ h ∈ hs, 0 < h) → Call X y k r → Sp (layersG X k hs r) fun t => Call X y k t ∧
    (nt y t.1[0]! = 0 → nt y r.1[0]! < 2 ^ hs.sum ∧ ∃ gs, ∀ c, Ag X y c → layers c (k.val y) hs (nt y r.1[0]!) (V y (r.1.drop 2)) gs = some (V y (t.1.drop 2)))
  | [], _, _, _, _, h => .pure ⟨h, fun z => ⟨by rw [z]; decide, [], fun _ _ => rfl⟩⟩
  | h :: hs, r, h1, h2, h3, h4 => by
    rw [List.sum_cons] at h1 ⊢; rw [List.length_cons] at h2
    obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (h3 h List.mem_cons_self))
    refine (ctrG_ok o (by omega)).bind fun _ ⟨n, e1⟩ => (leafG_ok o (by omega)).bind fun x ⟨x1, vs, x2, x3⟩ => (climbG_ok o).bind fun t ⟨zs, z1, z2⟩ =>
      (hashG_ok o).bind fun u hu => (upG_ok o).bind fun j ⟨z, z3⟩ => (eq1_ok o).bind fun _ e2 =>
      (layersG_ok o (by omega) (by omega) (fun h m => h3 h (List.mem_cons_of_mem _ m)) hu).mono fun w ⟨w1, w2⟩ => ⟨w1, fun w0 => ?_⟩
    obtain ⟨r1, gs, r3⟩ := w2 w0
    rw [Nat.succ_sub_one] at z1 z2
    have p : 2 ^ hs.sum ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have e2 : nt y u.1[0]! = nt y j := congrArg BitVec.toNat e2
    obtain ⟨j1, j2⟩ := z3 (by omega)
    obtain ⟨k1, k2, k3⟩ := z2 (hs.sum + 1) (by rw [Nat.pow_succ]; omega) (by omega)
    refine ⟨by rwa [show h.succ + hs.sum = hs.sum + 1 + h by omega], ⟨n, vs, zs ++ [z]⟩ :: gs, fun c a => ?_⟩
    have q := th_cut (h4.2 c a)
    rw [two h4.1, V, List.map_append, List.map_cons, List.map_singleton, e1, ev_nt r.1[0]!] at q
    simp only [layers, layer, ← q, ← x3 c a]
    rw [if_pos ⟨x2, by simp [z1], x1⟩, ← k3 _ (fun i u h _ => ?_) c a, ← j2, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← k2, ← j1, ← e2]
    · exact r3 c a
    · rw [V, List.map_cons, List.map_singleton, ev_adF o (by omega) (by rw [nt_kn o (by omega)]; omega), nt_kn o (by omega), ← ev_nt]
/-- The words w are pairs above the values listed. -/
def Ties (y : Tab) : List (Form × VF × Form) → List Form → Prop
  | [], w => w = []
  | t :: l, w => (nt y t.2.2 < 2 ^ 1 ∧ ∃ z, V y (w.take 6) = pair (nt y t.2.2) (hv y t.2.1) z) ∧ Ties y l (w.drop 6)
theorem tiesG_ok (o : X.Ok y) : ∀ {l w}, Sp (tiesG X l w) fun _ => Ties y l w
  | [], _ => Sp.chk.mono fun _ h => List.isEmpty_iff.mp h
  | _ :: _, _ => (upG_ok o).bind fun j ⟨z, h⟩ => (eq1_ok o).bind fun _ e => (tiesG_ok o).mono fun _ t => by
    have e : nt y j = 0 := (congrArg BitVec.toNat e).trans nt_nil
    have := h (by omega)
    exact ⟨⟨by omega, z, this.2⟩, t⟩
theorem forsG_ok (o : X.Ok y) {a} : ∀ {n i}, i + n ≤ 32 → Sp (forsG X k a i n) fun u => u.length = n ∧ ∀ w, Ties y u w → (∀ j ∈ u.map (·.1), nt y j < 256) ∧
    ∃ fs : List (Val × List Val), fs.length = n ∧ (∀ f ∈ fs, f.2.length = 8) ∧ ∀ D c, Ag X y c → V y w = fors c (k.val y) (ev y a) i (nat y (u.map (·.1)) D) fs
  | 0, _, _ => .pure ⟨rfl, fun _ e => ⟨fun _ h => (by cases h), [], rfl, fun _ h => (by cases h), fun _ _ _ => by cases e; rfl⟩⟩
  | n + 1, i, h => by
    refine (freeG_ok o).bind ?_
    rintro ⟨_ | ⟨r, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩⟩, u⟩ ⟨t1, t2⟩ <;> cases t1
    dsimp only
    generalize N X.m _ = j
    refine (eq1_ok o).bind fun _ (e : ev y r = _) => (climbG_ok o).bind fun t ⟨zs, z1, z2⟩ => (forsG_ok o (by omega)).bind
      fun w ⟨w1, w2⟩ => .pure ⟨congrArg (· + 1) w1, fun x ⟨⟨x1, z, x2⟩, x3⟩ => ?_⟩
    obtain ⟨w2, fs, w3, w4, w5⟩ := w2 _ x3
    obtain ⟨k1, _, k2⟩ := z2 1 x1 (by decide)
    refine ⟨List.forall_mem_cons.mpr ⟨k1, w2⟩, (hv y (v0, v1, v2), zs ++ [z]) :: fs, congrArg (· + 1) w3, List.forall_mem_cons.mpr ⟨by simp [z1], w4⟩, fun D c g => ?_⟩
    have ad' : ∀ t l u, t + 16 * l < 2 ^ 14 → nt y u < 2 ^ 8 → ev y (adF X t l (dig u 10 (kn X i))) = ad t l (nt y u + 1024 * i) := fun t l u p q => by
      have := nt_dig (y := y) (a := u) (b := kn X i) (n := 10) (by decide) (by omega) (by rw [nt_kn o (by omega)]; omega)
      rw [nt_kn o (by omega)] at this; rw [ev_adF o p (by omega), this]; rfl
    have t2 : hv y (cut u) = th c (k.val y) ([ev y a, ev y r] ++ (hv y (v0, v1, v2)).l) := t2 c g
    rw [e, ad' _ _ _ (by decide) k1] at t2
    rw [fors, List.map_cons, show ∀ l, nat y (j :: l) D = nt y j + 256 * nat y l D from fun _ => rfl, show ∀ m, (nt y j + 256 * m) % 256 = nt y j by omega,
      show ∀ m, (nt y j + 256 * m) / 256 = m by omega, ← t2, ← w5 D c g,
      ← k2 _ (fun l u p q => by rw [V, List.map_cons, List.map_singleton, ad' _ _ _ (by omega) q]) c g, ← x2, ← List.map_append, List.take_append_drop]
theorem digest_ok {J : List Form} {d e : Dv} (f1 : J.length = 26) (f2 : ∀ j ∈ J, nt y j < 256) (b1 : ev y d.b = ev y (byt (J.take 8)))
    (b2 : ev y d.c = ev y (byt ((J.drop 8).take 8))) (b3 : ev y d.d = ev y (byt ((J.drop 16).take 8))) (b4 : ev y e.a &&& 0x7ffffff = ev y (byt (J.drop 24))) :
    let D := ((d.val y).toNat + 2 ^ 256 * (e.val y).toNat) / 2 ^ 64; nat y J (D / 256 ^ 26) = D ∧ D / 256 ^ 26 % 2 ^ 11 = 0 := by
  have y1 := byt_ok (y := y) (l := J.take 8) (by simp) fun j m => f2 j (List.mem_of_mem_take m)
  have y2 := byt_ok (y := y) (l := (J.drop 8).take 8) (by simp) fun j m => f2 j (List.mem_of_mem_drop (List.mem_of_mem_take m))
  have y3 := byt_ok (y := y) (l := (J.drop 16).take 8) (by simp) fun j m => f2 j (List.mem_of_mem_drop (List.mem_of_mem_take m))
  have y4 := byt_ok (y := y) (l := J.drop 24) (by simp [f1]) fun j m => f2 j (List.mem_of_mem_drop m)
  have b4 := congrArg BitVec.toNat b4
  rw [BitVec.toNat_and, show (0x7ffffff : K).toNat = 2 ^ 27 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at b4
  have s : ∀ D, nat y J D = nat y (J.take 8) (nat y ((J.drop 8).take 8) (nat y ((J.drop 16).take 8) (nat y (J.drop 24) D))) := fun D => by
    simp only [nat, ← List.foldr_append]
    rw [show J.drop 24 = (J.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop, show J.drop 16 = (J.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [show (J.take 8).length = 8 by simp [f1]] at y1; rw [show ((J.drop 8).take 8).length = 8 by simp [f1]] at y2
  rw [show ((J.drop 16).take 8).length = 8 by simp [f1]] at y3; rw [show (J.drop 24).length = 2 by simp [f1]] at y4
  have := (ev y d.a).isLt; have := y1.1; have := y2.1; have := y3.1; have := y4.1
  rw [Dv.val, Dv.val, w4_nat, w4_nat, b1, b2, b3]
  simp only [s, y1.2, y2.2, y3.2, y4.2]
  unfold nt at *; omega
theorem sigP_ok (o : X.Ok y) {vk m} : Sp (sigP X P vk m) fun _ => ∃ g, ∀ c, Ag X y c → verify c P (vk.val y) (m.val y) g := by
  refine Sp.chk.bind fun _ had => (plainG_ok o (by decide)).bind ?_
  rintro ⟨_ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, p⟩⟩⟩⟩, k⟩ ⟨q0, q1⟩ <;> try cases q0
  dsimp only at q1 ⊢
  refine (eqs_ok o).bind fun _ (q2 : V y p = _) => (cpG_ok o (by decide) (by simp)).bind fun i d2 => (eqs_ok o).bind fun _ d3 => (ctrG_ok o (s := 8) (l := 0) (by decide)).bind fun _ ⟨n, d4⟩ =>
    (forsG_ok o (by decide)).bind fun f ⟨f1, f2⟩ => (eq1_ok o).bind fun _ b1 => (eq1_ok o).bind fun _ b2 => (eq1_ok o).bind fun _ b3 => (band_ok o).bind fun _ b4 =>
    (eq1_ok o).bind fun _ b5 => (freeG_ok o).bind fun u ⟨u1, u2⟩ => (freeG_ok o).bind fun v ⟨v1, v2⟩ => (tiesG_ok o).bind fun _ ht => (hashG_ok o).bind fun r hr =>
    (eq1_ok o).bind fun _ r1 => (eqs_ok o).bind fun _ r2 => (layersG_ok o (by decide) (by decide) (by decide) hr).bind fun t ⟨t1, t2⟩ => (eqs_ok o).bind fun _ t3 =>
    (eqd_ok o).mono fun _ t4 => ?_
  obtain ⟨f2, fs, f3, f4, f5⟩ := f2 _ ht
  have t5 : V y [t.1[0]!, t.1[1]!] = V y [[], adF X 3 0 (kn X 5)] := by
    rw [← t3]; conv => rhs; rw [two t1.1]
    rfl
  obtain ⟨_, gs, x2⟩ := t2 ((congrArg BitVec.toNat (List.cons.inj t5).1).trans nt_nil)
  refine ⟨⟨Dv.val y ⟨p0, p1, p2, p3⟩, (ev y (col (i + 168)), ev y (col (i + 170)), ev y (col (i + 171))), n, fs, gs⟩, fun c g => ?_⟩
  have q1 : (call c P.iv (lbs (Dv.val y ⟨p0, p1, p2, p3⟩) ++ lbs P.id) 1).1 = k.val y := by
    rw [q1 c g, val_cw o, ← val_cw o P.id, lbs_val, lbs_val, ← q2]; rfl
  have w : V y (msg i 8) = [ev y (col (i + 168)), ctr 8 0 n, ev y (col (i + 170)), ev y (col (i + 171))] ++ lbs (m.val y) := by rw [lbs_val, ← d3, ← d4]; rfl
  obtain ⟨d1, d2⟩ := d2 c g
  have hh : hash c (k.val y) (V y (msg i 8)) = ((dAt (i + 184)).val y, (dAt (i + 180)).val y) := by
    rw [hash, if_pos (by simp [msg]), val_dAt, val_dAt, d1, d2 had (by decide)]
  rw [ev_k o] at b4
  obtain ⟨D1, D2⟩ := digest_ok (e := dAt (i + 180)) (by rw [List.length_map, f1]) f2 b1 b2 b3 (b4.symm.trans b5)
  have f5 := f5 (((Dv.val y (dAt (i + 184))).toNat + 2 ^ 256 * (Dv.val y (dAt (i + 180))).toNat) / 2 ^ 64 / 256 ^ 26) c g
  have u2 := u2 c g; have v2 := v2 c g; have x2 := x2 c g; have t6 := t1.2 c g
  have l : (u.1.map (ev y)).length = 78 := by rw [List.length_map, u1]
  rw [two t1.1, V, List.map_append, show List.map _ _ = _ from t5, t4] at t6
  rw [D1] at f5; rw [r2, nt, r1] at x2; rw [w] at hh
  have a := fun t n (h : t < 2 ^ 14 ∧ n < 2 ^ 20) => (ev_adF o (t := t) (l := 0) (r := kn X n) (by omega) (by rw [nt_kn o (by omega)]; omega)).trans (by rw [nt_kn o (by omega)])
  simp only [V, List.map_append, List.map_cons, List.map_nil, ev_adF o (t := 7) (l := 0) (r := []) (by decide) (by rw [nt_nil]; decide), nt_nil, ev_nil,
    a 7 1 (by decide), a 3 5 (by decide)] at u2 v2 f5 x2 t6
  simp only [verify, q1, hh, (lb_val _).1, ← f5, List.take_left' l, List.drop_left' l, ← u2, ← v2, ← hv_l, V, x2, Option.map_some, ← t6]
  exact decide_eq_true ⟨f3, f4, D2, trivial⟩
end PrimeDesign.CircuitLink.HashSigner
