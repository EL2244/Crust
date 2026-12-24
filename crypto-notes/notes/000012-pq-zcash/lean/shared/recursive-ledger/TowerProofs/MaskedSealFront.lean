import TowerProofs.PaddedRounds
/-! The masked small seal, front: with the pinned pads a false slot leaves a false claim on the table. -/
open Finset
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.Vs
open IP IndexMaps VP VO Vk Cx Fmt
attribute [local irreducible] instFintypeQ
variable (s : Vs)
def Wg (x : List Q × Array Q) (i : ℕ) : Q := if ¬ (x.1.length = s.ub ∧ x.2.size ≤ 2 ^ (s.k.f.LN + 16 - s.ub)) then 0 else eqT x.1 (i % 2 ^ s.ub) * gd x.2 (i / 2 ^ s.ub)
def AwM (o : ResM) (i : ℕ) : Q := (o.t.map fun x => ∑ j ∈ range 32, gd o.sg j * s.Wg x i ^ 2 ^ j).sum
/-- wires, In, Out and constants of a client are multiplied by lv -/
def lv (J : ℕ) : Q := if J / 2 ^ 7 < s.blk then 1 else 0
def WJ (B : T2 Q) (J i : ℕ) : Q := s.lv J * s.Wb B J i
def XJ (B : T2 Q) (l m x : ℕ) : Q := if m / 2 ^ s.LN / 64 < s.k.f.neu then s.lv (m % 2 ^ s.LN) * bt ((s.st B (m % 2 ^ s.LN) (m / 2 ^ s.LN) l).getD (x / 64) 0) (x % 64) else 0
def NumJ : Prop := (s.sY.Perm (List.range (s.LN + (s.k.LC + 6))) ∧ pick 0 s.sX s.sY = List.range (s.LN + (s.k.LC + 6)) ∧ s.τ.Perm (List.range (11 + s.hb + 7))) ∧
  (∀ t ∈ s.τ.drop (5 + s.ub), 11 + s.hb + s.LN ≤ t) ∧ 5 + s.hb ≤ s.PB ∧ s.NU ≤ 2 ^ (s.PB - 5 - s.hb) ∧ 0 < s.NU ∧ s.ub ≤ s.k.f.LN + 16 ∧ (s.blk ≤ 2 ^ (s.LN - 7) ∧ s.MU + s.blk * s.NU ≤ 2 ^ (s.k.f.LN + 16 - s.ub)) ∧ s.k.f.neu ≤ 2 ^ s.k.LC
/-- the place in the table of a symbol of a full unit -/
def ix (i : ℕ) : ℕ := i % 2 ^ (13 + s.hb) + 2 ^ s.ub * (i / 2 ^ (13 + s.hb))
structure CoreJ : Prop where
  k : s.k.GoodH
  num : s.NumJ
  bd : s.Bd
  ps : ∀ i, ∀ y ∈ s.PS i, y < 2 ^ s.PB
theorem lv01 (J) : s.lv J = 0 ∨ s.lv J = 1 := by unfold lv; split <;> simp
variable {s} {B : T2 Q}
theorem mle_prod (r : List Q) {n} (h : n ≤ r.length) (F G : ℕ → Q) : (mle r fun m => F (m % 2 ^ n) * G (m / 2 ^ n)) = mle (r.take n) F * mle (r.drop n) G := by
  rw [mle_sp r h, ← mle_cmul]; exact mle_congr fun y _ => by rw [mul_comm _ (G y), ← mle_cmul]; exact mle_congr fun x a => by rw [List.length_take_of_le h] at a; rw [(dm a y).1, (dm a y).2, mul_comm]
theorem pre_lt {r : List Q} {a n} (h : a ≤ r.length) (u : n ≤ 2 ^ (r.length - a)) : (mle r fun J => if J / 2 ^ a < n then 1 else 0) = sm n (gd (eqA (r.drop a))) := by
  have := mle_prod r h (fun _ => 1) fun y => if y < n then 1 else 0
  simp only [one_mul, mle_one] at this; rw [this, mle_lt (by rwa [List.length_drop]) fun _ => 1]; simp only [VP.sm_eq, gd_eq, mul_one]
theorem XJ_step (k) (h : k < 24) (m x) (l : x < 1600) : let b := fun x => ((src x).map (s.XJ B k m)).sum
    s.XJ B (k + 1) m x = b x + (b (nb 1 x) + 1) * b (nb 2 x) + if x < 64 ∧ (KeccakPerm.RC.getD k 0).testBit x then s.lv (m % 2 ^ s.LN) * (if m / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0) else 0 := by
  have := X_step (s := s) (B := B) k h m x l; unfold Xn at this; unfold XJ
  rcases s.lv01 (m % 2 ^ s.LN) with e | e <;> simp only [e, one_mul, zero_mul, ite_self]; simp; exact this
theorem laneJ (hB : ∀ i c, Bit (B i c)) (c : List Q) (i) (g : ℕ → Q) : (mle c fun J => ∑ z ∈ range 64, g z * (s.lv J * bt (s.inL B J i) z)) = mle c s.lv * s.kb i g + (s.PS i).elim 0 fun p => ∑ z ∈ range 64, g z * mle c (s.WJ B · (z + 64 * p)) := by
  have k : s.kb i g = ∑ z ∈ range 64, g z * bt (s.KA i) z := by unfold kb; dsimp only; split <;> simp [*, bt, toK, VP.sm_eq]
  rw [k, mle_sum, mul_sum]; unfold inL; cases s.PS i
  · simp [mul_comm (s.lv _), mle_cmul, mul_comm (mle c _), mul_assoc]
  · rw [Option.elim_some, ← sum_add_distrib]
    refine sum_congr rfl fun z m => ?_
    rw [mul_left_comm, ← mul_add, mul_comm (mle c _), ← mle_cmul c (bt _ z), mle, mle, mle, ← mle_add]; congr; funext J
    rw [WJ, mul_comm (bt _ _), ← mul_add, bt, BitVec.getLsbD_xor, Option.elim_some, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ (mem_range.mp m), decide_eq_true (mem_range.mp m), Bool.true_and]
    exact congrArg _ ((toK_add _ _).trans (congrArg _ (toK_dec (by unfold Wb; dsimp only; split; exacts [hB _ _, .inl rfl]))))
variable (h : s.NumJ)
include h
theorem wtM_rep (o) : Rep (s.k.f.LN + 16) (s.AwM o) (s.wtM o) := fun z D m l => by
  have tp : ∀ j (t : List Q) i, ten (eqL (t.map (sq j))) i = eqT t (i % 2 ^ t.length) ^ 2 ^ j := fun j t => by
    induction t with
    | nil => simp [eqL, ten, eqT, Nat.mod_one]
    | cons x t ih => intro i; rw [List.length_cons, pow_succ', eqT, mul_pow, Nat.mod_mul_right_div_self, ← ih, Nat.mod_mul_right_mod]; simp only [eqL, List.map_cons, ten]; split <;> simp [Cx.sq_eq, CharTwo.sub_eq_add, add_pow_char_pow]
  have hb := h.2.2.2.2.2.1
  have k : ∀ x : List Q × Array Q, (if ¬ (x.1.length = s.ub ∧ x.2.size ≤ 2 ^ (s.k.f.LN + 16 - s.ub)) then 0 else sm 32 fun j => gd o.sg j * (p2 (eqL (x.1.map (sq j))) z * sm x.2.size fun i => sq j (gd x.2 i) * (gd (eqA (z.drop s.ub)) (i % (eqA (z.drop s.ub)).size) *
      gd (fT ((eqL (x.1.map (sq j))).drop z.length) D) (i / (eqA (z.drop s.ub)).size)))) = ∑ j ∈ range 32, gd o.sg j * TowerProofs.ip m (folds z fun i => s.Wg x i ^ 2 ^ j) (gd D) := fun x => by
    unfold Wg; split; simp [TowerProofs.ip, folds_eq]
    obtain ⟨l2, e⟩ := not_not.mp ‹_›
    refine (VP.sm_eq ..).trans (sum_congr rfl fun j _ => congrArg _ ?_)
    have l3 : (eqL (x.1.map (sq j))).length = s.ub := by simpa [eqL] using l2
    have := ten_ip (fun i => sq j (gd x.2 i)) (s.k.f.LN + 16 - s.ub) _ z D m (by rw [l3]; omega)
    simp only [tp, l2, l3] at this
    simp only [mul_pow, ← Cx.sq_eq j (gd _ _), this, VP.sm_eq, (eqA_ok _).1, gd_eq, List.length_drop]
    exact congrArg _ (sum_subset (range_mono e) fun i _ n => by simp [gd_out (not_lt.1 (mt mem_range.2 n)), Cx.sq_eq])
  unfold wtM AwM; simp only [k, ls_eq]; generalize o.t = t
  induction t with
  | nil => simp [TowerProofs.ip, folds_eq]
  | cons x t i =>
    rw [List.map_cons, List.sum_cons, i]; simp only [List.map_cons, List.sum_cons, TowerProofs.ip, folds_eq, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    exact congrArg₂ _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))) rfl
theorem ptl (xr c : List Q) : (s.pt xr c).length = 5 + (13 + s.hb) := by have := h.1.2.2.length_eq; simp only [List.length_range] at this; simp only [pt, pick, List.length_map]; omega
omit h in
theorem mle_pad (c : List Q) (F) : ∀ j, mle (c ++ .replicate j 0) F = mle c F
  | 0 => by rw [List.replicate_zero, List.append_nil]
  | j + 1 => by rw [List.replicate_succ', ← List.append_assoc, mle, folds_snoc, fold_zero]; exact mle_pad c F j
omit h in
theorem pad_drop {c : List Q} (l : c.length = s.LN) : (c ++ .replicate s.jj 0).drop 7 = c.drop 7 := by rw [List.drop_append, l, List.drop_replicate, jj, Nat.sub_self, List.replicate_zero, List.append_nil]
theorem pul (xr c : List Q) : (s.pu xr c).length = s.ub := List.length_take_of_le (by rw [List.length_drop, ptl h, ub]; omega)
theorem liv_eq {c : List Q} (l : c.length = s.LN) : s.liv c = mle c s.lv := by
  rw [← mle_pad c _ s.jj, liv, ← pad_drop l]; exact (pre_lt (by simp [l, jj]; omega) (by rw [← List.length_drop, pad_drop l, List.length_drop, l]; exact h.2.2.2.2.2.2.1.1)).symm
theorem SJ0 {xr c : List Q} (x : xr.length = s.PB + 6) (n1 : 7 ≤ c.length) (l : c.length - 7 = s.LN - 7) : (mle xr fun i => mle c (s.WJ B · i)) =
    ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * ∑ y ∈ range (s.blk * s.NU), gd (s.hj xr c) y * ∑ x ∈ range (2 ^ (13 + s.hb)), eqT ((s.pt xr c).drop 5) x * B (x + 2 ^ (13 + s.hb) * y) e := by
  obtain ⟨p, -, n2, n3, n4, n5, n6, -⟩ := id h
  have l1 : (xr.take (11 + s.hb)).length = 11 + s.hb := List.length_take_of_le (by omega)
  have l2 : (c.take 7).length = 7 := List.length_take_of_le (by omega)
  have l3 := ptl h xr c
  have a : ∀ u a, (mle (xr.take (11 + s.hb)) fun i => mle (c.take 7) fun j => s.WJ B (j + 2 ^ 7 * a) (i + 2 ^ (11 + s.hb) * u)) = if a < s.blk then
      if u < s.NU then ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * mle ((s.pt xr c).drop 5) fun g => B (g + 2 ^ (13 + s.hb) * (u + s.NU * a)) e else 0 else 0 := fun u a => by
    rw [mle_comm, mle_congr fun j m => mle_congr fun i n => by rw [WJ, lv, Wb, (dm (l1 ▸ n) u).1, (dm (l1 ▸ n) u).2, (dm (l2 ▸ m) a).1, (dm (l2 ▸ m) a).2]]
    split; swap; simp only [zero_mul, mle_c]
    simp only [one_mul]; split; swap; simp only [mle_c]
    have := mle_perm (τ := s.τ) (P := xr.take (11 + s.hb) ++ c.take 7) (by rw [List.length_append, l1, l2]; exact p.2.2) fun I => B (I / 2 ^ 5 + 2 ^ (13 + s.hb) * (u + s.NU * a)) (I % 2 ^ 5)
    rw [mle_app, l1] at this
    rw [this, ← pt, mle_sp _ (show 5 ≤ _ by omega), mle_comm, mle_eq, List.length_take_of_le (by omega)]
    refine sum_congr rfl fun e m => ?_
    have : e < 32 := mem_range.mp m
    simp only [show ∀ g, (e + 2 ^ 5 * g) / 2 ^ 5 = g by omega, show ∀ g, (e + 2 ^ 5 * g) % 2 ^ 5 = e by omega]
  rw [mle_sp xr (show 11 + s.hb ≤ _ by omega)]
  simp only [mle_sp c (show 7 ≤ _ by omega), mle_comm (xr.take _) (c.drop 7), a, mle_lt (show s.blk ≤ 2 ^ (c.drop 7).length by rw [List.length_drop, l]; exact n6.1), mle_sum,
    mle_lt (show s.NU ≤ 2 ^ (xr.drop (11 + s.hb)).length by rwa [List.length_drop, show xr.length - (11 + s.hb) = s.PB - 5 - s.hb by omega]), mul_comm s.blk, sum_split s.NU, mul_sum (range 32), mul_sum (range s.NU), mul_sum (range s.blk)]
  rw [sum_comm (s := range 32)]; refine sum_congr rfl fun a n => ?_
  rw [sum_comm (s := range 32)]; refine sum_congr rfl fun u m => sum_congr rfl fun e _ => ?_
  have := mem_range.mp m; have := Nat.mul_le_mul_left s.NU (Nat.succ_le_of_lt (mem_range.mp n))
  rw [hj, gd_mk, if_pos (by linarith [Nat.mul_succ s.NU a]), (dm (mem_range.mp m) a).1, (dm (mem_range.mp m) a).2, gd_eq, gd_eq, mle_eq, List.length_drop, l3, Nat.add_sub_cancel_left, TowerProofs.ip]; ring
theorem SJ_split {A : T2 Q} (b : B = fun i => A (s.ix i)) {xr c : List Q} (x : xr.length = s.PB + 6) (l : c.length = s.LN) : (mle xr fun i => mle c (s.WJ B · i)) =
    ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * ∑ y ∈ range (s.blk * s.NU), gd (s.hj xr c) y * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu xr c) x * A (x + 2 ^ s.ub * y) e := by
  have := SJ0 h (B := B) x (c := c ++ .replicate s.jj 0) (by simp [l, jj]; omega) (by simp [l, jj]; omega)
  have g : ∀ (u : List Q) n t, (u ++ .replicate n 0).getD t 0 = u.getD t 0 := fun u n t => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]; split; rfl; rw [List.getElem?_eq_none (by omega)]; split <;> rfl
  rw [show s.pt xr (c ++ .replicate s.jj 0) = s.pt xr c by simp only [pt, pick, List.take_append, List.take_replicate, ← List.append_assoc, g], show s.hj xr (c ++ .replicate s.jj 0) = s.hj xr c by simp only [hj, pad_drop l]] at this
  simp only [mle_pad] at this; rw [this]
  refine sum_congr rfl fun e _ => congrArg _ (sum_congr rfl fun y _ => congrArg _ ?_)
  have z := mle_pad (s.pu xr c) (fun x => B (x + 2 ^ (13 + s.hb) * y) e) (((s.pt xr c).drop 5).drop s.ub).length
  rw [← List.eq_replicate_iff.2 ⟨rfl, by
    rw [List.drop_drop, pt, pick, ← List.map_drop]; exact List.forall_mem_map.2 fun t m => List.getD_eq_default _ _ (by have := h.2.1 t m; simp; omega)⟩, pu, List.take_append_drop, mle_eq, mle_eq, List.length_drop, ptl h, Nat.add_sub_cancel_left, ← pu, pul h] at z
  refine z.trans (sum_congr rfl fun i m => ?_)
  have := (mem_range.1 m).trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le (13 + s.hb) s.jj)); rw [b]; dsimp only; rw [ix, (dm this y).1, (dm this y).2]
theorem hM_sum (xr c : List Q) (n a) (G : ℕ → Q) : ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), s.Wg (s.pu xr c, s.hM n a (s.hj xr c)) i * G i =
    a * ∑ y ∈ range (s.blk * s.NU), gd (s.hj xr c) y * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu xr c) x * G (2 ^ s.ub * s.MU + (x + 2 ^ s.ub * y)) + n * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu xr c) x * G (x + 2 ^ s.ub * (s.MU - 1)) := by
  have hb := h.2.2.2.2.2.1; have mu := h.2.2.2.2.2.2.1.2; have z : (s.hj xr c).size = s.blk * s.NU := Array.size_ofFn; have m0 : 0 < s.MU := Nat.succ_pos _
  have sp : ∀ (H G : ℕ → Q), ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), eqT (s.pu xr c) (i % 2 ^ s.ub) * H (i / 2 ^ s.ub) * G i =
      ∑ y ∈ range (2 ^ (s.k.f.LN + 16 - s.ub)), H y * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu xr c) x * G (x + 2 ^ s.ub * y) := fun H G => by
    rw [show 2 ^ (s.k.f.LN + 16) = 2 ^ s.ub * 2 ^ (s.k.f.LN + 16 - s.ub) by rw [← pow_add, Nat.add_sub_cancel' hb], sum_split]
    exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun x m => by rw [(dm (mem_range.1 m) y).1, (dm (mem_range.1 m) y).2]; ring
  simp only [Wg, pul h, show (s.hM n a (s.hj xr c)).size ≤ 2 ^ (s.k.f.LN + 16 - s.ub) by simpa [hM, VP.tb, z] using mu, and_self, not_true, if_false, sp _ G]
  rw [← z, ← sum_subset (range_mono (z ▸ mu)) fun i _ n => by rw [hM, gd_mk, if_neg (mt mem_range.2 n), zero_mul], sum_range_add, add_comm, mul_sum, sum_eq_single (s := range s.MU) (s.MU - 1) (fun i m e => by
    have := mem_range.1 m; rw [hM, gd_mk, if_pos (by omega), if_pos this, if_neg (by omega), zero_mul]) fun n => (n (mem_range.2 (by omega))).elim]
  refine congrArg₂ _ (sum_congr rfl fun i m => ?_) (by rw [hM, gd_mk, if_pos (by omega), if_pos (by omega), if_pos (by omega)])
  rw [hM, gd_mk, if_pos (by have := mem_range.1 m; omega), if_neg (by omega), Nat.add_sub_cancel_left, mul_assoc]; simp only [mul_add, add_left_comm]
variable {Msg Cell : Type} [Fintype Cell] (dK : Msg → ℕ → Q) (d : ℕ → Q) {r : Src Q Cell} {ε : ℝ}
set_option maxHeartbeats 400000 in
theorem backM_safe (hs : r.OK ε) (hT : ∀ i < 32, s.k.f.TF i = tfQ i) {C : T2 Q} (hC : ∀ i c, Bit (C i c)) (eB : B = fun i => C (2 ^ s.ub * s.MU + s.ix i)) {f : ℕ → Q} (hf : ∀ i, f i = ∑ c ∈ range 32, tfQ c * C i c) (hP : ∀ i, ∀ p ∈ s.PS i, p < 2 ^ s.PB)
    {E : En} (hE : ∀ x ∈ E, x.2.1 < s.nm ∧ x.2.2 / 50 < 2 ^ (s.k.LC + 6)) {c} {v : PX} (l : c.length = s.LN) (n : v.ev d ≠ mle c fun J => (E.map fun x => x.1 * ∑ z ∈ range 64, s.mp x.2.1 z * (s.lv J * bt (s.ln B J x.2.2) z)).sum) :
    Safe ε (fun o => o.v.ev d ≠ TowerProofs.ip (s.k.f.LN + 16) (s.AwM o) f) (VP.ip dK r (s.backM c E v)) := fun m => by
  have hB : ∀ i c, Bit (B i c) := eB ▸ fun _ _ => hC _ _
  obtain ⟨⟨p1, p2, -⟩, n1, n2, -, -, -, -, n7⟩ := id h
  have pκ : s.κ.Perm (List.range (s.PB + 6)) := by rw [add_comm, List.range_add, ← List.range'_eq_map_range]; exact (List.reverse_perm _).append (List.reverse_perm _)
  have lσ : s.sY.length = s.LN + (s.k.LC + 6) := by simpa using p1.length_eq
  have pm : ∀ ρ : List Q, ρ.length = s.LN + (s.k.LC + 6) → ∀ Y, (mle ρ fun I => Y (gath s.sY I)) = mle (pick 0 ρ s.sY) Y := fun ρ e => mle_perm (e ▸ p1)
  dsimp only; generalize (if 0 < 1 then dK m 0 else 0) = w1
  obtain ⟨v1, hv⟩ : ∃ x, w1 + d v.j = x := ⟨_, rfl⟩
  set t1 := (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * mle c fun J => ∑ z ∈ range 64, s.mp x.2.1 z * (s.lv J * bt (s.inL B J (x.2.2 / 2)) z)).sum with ht
  refine sb dK (φ := fun b => v1 = t1 → b.1.length = s.k.LC + 6 ∧ b.2.ev d ≠ mle (c ++ b.1) fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.XJ B 24 m x) ?_ fun b y =>
    sb dK (φ := fun o => v1 = t1 → o.2.2.ev d ≠ mle (pick 0 o.1 s.sY) fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) ?_ fun o y => ?_
  · by_cases e : v1 = t1; swap; exact safe_true hs.1 _ fun _ t => absurd t e
    refine (qrM_safe dK d hs (univ : Finset (Fin E.length)) (fun i t => if E[i.1].2.2 / 50 = t then (if E[i.1].2.2 % 2 = 1 then E[i.1].1 else 0) else 0)
      (fun i t => mle c fun J => ∑ z ∈ range 64, s.mp E[i.1].2.1 z * s.XJ B 24 (J + 2 ^ s.LN * t) (z + 64 * (E[i.1].2.2 / 2 % 25))) _ _ _ fun z => n ?_).mono fun b z _ => ⟨by simpa using z.1, fun t => z.2 (t.trans ?_)⟩
    · rw [PX.ev_tk, one_mul, hv] at z
      rw [Vk.mle_ls, ← Fin.sum_univ_fun_getElem, ← CharTwo.add_cancel_right (v.ev d) v1, z, e, ht, ← Fin.sum_univ_fun_getElem, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [folds_nil, TowerProofs.ip, ite_mul, zero_mul, sum_ite_eq, mem_range, (hE _ (List.getElem_mem i.2)).2, if_true, mle_cmul, ln, st_24]
      rcases Nat.mod_two_eq_zero_or_one E[i.1].2.2 with u | u <;> simp only [u, if_true, zero_ne_one, one_ne_zero, if_false, zero_add, add_zero]
      exact congrArg _ (mle_congr fun J a => sum_congr rfl fun z b => by rw [XJ, (dm (l ▸ a) _).1, (dm (l ▸ a) _).2, (dm (mem_range.mp b) _).1, (dm (mem_range.mp b) _).2]; split <;> simp [bt, toK])
    · rw [mle_sum, mkU_dot fun x m => (hE x m).1, ← Fin.sum_univ_fun_getElem]
      refine sum_congr rfl fun i _ => congrArg₂ _ ?_ (by simp only [mle_sum, mle_app, l])
      have := (hE _ (List.getElem_mem i.2)).2
      simp only [mle_eq, TowerProofs.ip, z.1, List.length_nil, zero_add, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_range, this, if_true, gd_eq, mul_comm]
  · by_cases e : v1 = t1; swap; exact safe_true hs.1 _ fun _ t => absurd t e
    have lp : (pick 0 (c ++ b.1) s.sX).length = s.LN + (s.k.LC + 6) := by simpa [pick, sY] using lσ
    refine (layM_safe dK d hs (X := fun l I => s.XJ B l (gath s.sY I)) (lv := fun I => s.lv (gath s.sY I % 2 ^ s.LN) * if gath s.sY I / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0) (fun ρ e => ?_) 24 (fun k a I => XJ_step k a _) _ _ _ lp fun z => (y e).2 (z.trans ?_)).mono
      fun o z _ => pm _ z.1 (fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) ▸ z.2
    · have lq : (pick 0 ρ s.sY).length = s.LN + (s.k.LC + 6) := by simpa [pick] using lσ
      rw [pm ρ e fun m => s.lv (m % 2 ^ s.LN) * if m / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0, mle_prod _ (show s.LN ≤ _ by omega) s.lv fun t => if t / 64 < s.k.f.neu then 1 else 0, liv_eq h (List.length_take_of_le (by omega)), prX, ← List.drop_drop]
      exact congrArg _ (pre_lt (a := 6) (by rw [List.length_drop]; omega) (by rwa [List.length_drop, lq, show s.LN + (s.k.LC + 6) - s.LN - 6 = s.k.LC by omega])).symm
    · rw [pm _ lp fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.XJ B 24 m x]; congr
      conv_rhs => rw [← pick_id (c ++ b.1), List.length_append, l, (y e).1, ← p2]
      simp only [pick, List.length_map, List.map_map] at lp ⊢
      exact List.map_congr_left fun t u => by have := List.mem_range.mp (p1.mem_iff.mp u); simp [lp, this]
  clear n; generalize hp : pick 0 o.1 s.sY = p at y ⊢
  have lp : p.length = s.LN + (s.k.LC + 6) := by simpa [← hp, pick] using lσ
  have l1 : (p.take s.LN).length = s.LN := List.length_take_of_le (by omega)
  have t2 : (mle p fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) = ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * (s.lv J * bt (s.inL B J i) z) := by
    rw [mle_sp p (show s.LN ≤ _ by omega), mle_congr (g := fun t => if t < 64 * s.k.f.neu then ∑ i ∈ range 25, 1 * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * i + z) * (s.lv J * bt (s.inL B J (i + 25 * t)) z) else 0) fun t _ => by
      rw [mle_congr fun J a => by simp only [XJ, dm (l1 ▸ a), show t / 64 < s.k.f.neu ↔ t < 64 * s.k.f.neu by omega]; rfl]; split; swap; simp [mle_c]
      rw [← mle_sum]; congr; funext J; rw [sum_split 64 25]
      exact sum_congr rfl fun i a => by rw [one_mul]; exact sum_congr rfl fun z b => by rw [(dm (mem_range.mp b) i).1, (dm (mem_range.mp b) i).2, add_comm z, add_comm i]; exact congrArg (fun y => _ * (_ * bt y z)) (KeccakPerm.gm (fun i => s.inL B J (25 * t + i)) (mem_range.mp a)),
      mle_lt (by rw [List.length_drop, lp, Nat.add_sub_cancel_left, pow_add]; omega), show 1600 * s.k.f.neu = 25 * (64 * s.k.f.neu) by omega, sum_split 25]
    exact sum_congr rfl fun t _ => by rw [mul_sum]; exact sum_congr rfl fun i a => by rw [(dm (mem_range.mp a) t).1, (dm (mem_range.mp a) t).2, one_mul]
  rw [t2] at y
  refine safe_chal (hs.d 0) _ (pow_ne (n := 2) (a := ([v1, o.2.2.ev d].getD · 0)) (b := ([t1, ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * (s.lv J * bt (s.inL B J i) z)].getD · 0)) (m := 1) ((em (v1 = t1)).elim (fun e => ⟨1, one_lt_two, y e⟩) fun e => ⟨0, two_pos, e⟩) (by norm_num)) fun mu y => ?_
  have a0 : ∀ F, TowerProofs.ip (s.PB + 6) (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) F =
      (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * (s.PS (x.2.2 / 2)).elim 0 fun p => ∑ z ∈ range 64, s.mp x.2.1 z * F (z + 64 * p)).sum := fun F => by
    simp only [← pw_dot (hP _), TowerProofs.ip, ← List.sum_map_mul_right, Vk.ls_comm, mul_sum, mul_assoc]
  have a1 : ∀ F, TowerProofs.ip (s.PB + 6) (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) F =
      mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * (s.PS i).elim 0 fun q => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * F (z + 64 * q) := fun F => by
    simp only [← pw_dot (hP _) fun z => gd o.2.1 (64 * (_ % 25) + z), TowerProofs.ip, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  generalize (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) = A0 at a0
  generalize (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) = A1 at a1
  refine sb dK (qrM_safe dK d hs univ (fun (b : Bool) i => cond b A1 A0 (gath s.κ i)) (fun b i => mle (cond b (p.take s.LN) c) (s.WJ B · (gath s.κ i))) _ _ _ fun z => y ?_) fun xi z a => ?_
  · have br := fun A S : ℕ → Q => sum_gath pκ fun i => A i * S i
    simp only [Fintype.sum_bool, folds_nil, cond, TowerProofs.ip] at z a0 a1
    rw [br A0 fun i => mle c (s.WJ B · i), br A1 fun i => mle (p.take s.LN) (s.WJ B · i)] at z
    simp only [a0, a1, ls_eq, VP.sm_eq, gd_eq, ← ite_zero_mul, PX.ev_ad, PX.ev_on, PX.ev_sc] at z
    simp only [sum_range_succ _ 1, sum_range_one, List.getD_cons_zero, List.getD_cons_succ, ht, laneJ hB, mul_add, sum_add_distrib, List.sum_map_add, ← liv_eq h l, ← liv_eq h l1, mul_left_comm _ (s.liv _), List.sum_map_mul_left, ← mul_sum] at z ⊢
    linear_combination z - hv - (s.liv c * (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * s.kb (x.2.2 / 2) (s.mp x.2.1)).sum + mu * s.liv (p.take s.LN) * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * s.kb i fun z => gd o.2.1 (64 * (i % 25) + z)) * two0 (K := Q)
  have lx : (pick 0 xi.1 s.κ).length = s.PB + 6 := by simpa [pick] using pκ.length_eq
  have rv := mle_perm (τ := s.κ) (P := xi.1) (by rw [z.1]; simpa using pκ)
  have z2 := z.2
  simp only [Fintype.sum_bool, cond, rv] at z2
  rw [rv fun i => mle c (s.WJ B · i), rv fun i => mle (p.take s.LN) (s.WJ B · i)] at z2
  dsimp only; generalize pick 0 xi.1 s.κ = xr at *
  have ev : ∀ (A : ℕ → Q), mle xr A = TowerProofs.ip (s.PB + 6) A fun i => eqT (xr.drop 6) (i / 64) * eqT (xr.take 6) (i % 64) := fun A => by
    have := fun i => eqT_app (xr.take 6) (xr.drop 6) i
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at this
    rw [mle_eq, lx]; exact sum_congr rfl fun i _ => by rw [this]; ring
  have el : ∀ (o : Option ℕ) (g : ℕ → Q), (o.elim 0 fun q => ∑ z ∈ range 64, g z * (eqT (xr.drop 6) ((z + 64 * q) / 64) * eqT (xr.take 6) ((z + 64 * q) % 64))) = o.elim 0 (gd (eqA (xr.drop 6))) * sm 64 fun z => gd (eqA (xr.take 6)) z * g z := fun o g => by
    cases o; simp; simp only [Option.elim_some, VP.sm_eq, gd_eq, mul_sum]; exact sum_congr rfl fun z m => by rw [(dm (mem_range.mp m) _).1, (dm (mem_range.mp m) _).2]; ring
  rw [SJ_split h (A := fun i => C (2 ^ s.ub * s.MU + i)) eB lx l, SJ_split h (A := fun i => C (2 ^ s.ub * s.MU + i)) eB lx l1, show (s.pt xr (p.take s.LN)).take 5 = (s.pt xr c).take 5 by simp [pt, τ, pick, List.getElem?_append_left, show ∀ i < 11, i < min (11 + s.hb) xr.length by omega], ev A0, ev A1, a0, a1] at z2
  simp only [el] at z2
  simp only [VP.ip]
  generalize h0 : ls E _ = c0; generalize h1 : mu * sm _ _ = c1
  rw [show (List.map _ E).sum = c0 by rw [← h0, ls_eq]; exact congrArg _ (List.map_congr_left fun x m => by rw [gd_mk, if_pos (hE x m).1, ite_zero_mul]),
    show mu * ∑ _ ∈ _, _ = c1 by rw [← h1, VP.sm_eq]; exact congrArg _ (sum_congr rfl fun i _ => by rw [gd_mk, if_pos (by omega), gd_eq])] at z2
  let Y := fun e => ∑ x ∈ range (2 ^ s.ub), eqT (s.pu xr c) x * C (x + 2 ^ s.ub * (s.MU - 1)) e
  refine safe_chal (hs.d 0) _ (pow_ne (n := 2) (a := ([xi.2.ev d, dK a 0 + d xi.2.j].getD · 0)) (b := ([_, ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * Y e].getD · 0)) (m := 1) ⟨0, two_pos, z2⟩ (by norm_num)) fun n3 y w => ?_
  have a0 := hM_sum h xr c n3 c0; have a1 := hM_sum h xr (p.take s.LN) 0 c1
  generalize (s.pu xr c, s.hM n3 c0 (s.hj xr c)) = x0, (s.pu xr (p.take s.LN), s.hM 0 c1 _) = x1 at a0 a1 ⊢
  let t := fun e => ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), (s.Wg x0 i + s.Wg x1 i) * C i e
  let W := fun i => if i < 32 then dK w i else 0
  generalize hu : xi.2.tk n3 _ = u
  have y : u.ev d ≠ ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * t e := fun e => y (by
    rw [← hu, PX.ev_tk] at e
    simp only [t, add_mul, sum_add_distrib, a0, a1, mul_add, zero_mul, add_zero, mul_left_comm _ c0, mul_left_comm _ c1, mul_left_comm _ n3, ← mul_sum, Nat.one_pos, if_true] at e
    simp only [sum_range_succ _ 1, sum_range_one, List.getD_cons_zero, List.getD_cons_succ, Y]; linear_combination e)
  refine safe_chal (hs.v 0 (by norm_num) le_rfl) _ (by simpa using (aff_pr 33 0 (fun j => if j < 32 then ∑ e ∈ range 32, tfQ e * (W e - t e) ^ 2 ^ j else u.ev d + ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * W e)
    (.inr ((em (∃ e < 32, W e - t e ≠ 0)).elim (fun x => (moore tfQ_indep x).imp fun j y => ⟨by omega, by rw [if_pos y.1]; exact y.2⟩) fun x => ⟨32, by omega, fun e => y ((CharTwo.add_eq_zero.1 e).trans
      (sum_congr rfl fun i m => congrArg _ (sub_eq_zero.1 (by_contra fun n => x ⟨i, mem_range.1 m, n⟩))))⟩)))) fun sg x e => x ?_
  have k : ∀ j, ∑ e ∈ range 32, tfQ e * (W e - t e) ^ 2 ^ j = (sm 32 fun i => gd (tb 32 s.k.f.TF) i * sq j (W i)) - ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), (s.Wg x0 i + s.Wg x1 i) ^ 2 ^ j * f i := fun j => by
    simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, VP.sm_eq]
    refine congrArg₂ (· - ·) (sum_congr rfl fun i m => by rw [gd_mk, if_pos (mem_range.mp m), hT i (mem_range.mp m), Cx.sq_eq]) ?_
    simp only [t, fr_sum, mul_pow _ (C _ _), (hC _ _).pow, mul_sum, hf]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [PX.ev_ad, PX.ev_sc, TowerProofs.ip, AwM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← sum_add_distrib, ← mul_add, ← add_pow_char_pow, sum_mul, gd_eq] at e
  rw [sum_comm (t := range 32), VP.sm_eq, VP.sm_eq, sum_range (n := 32) fun j => gd _ j * _, sum_range (n := 32) fun j => ∑ _ ∈ _, _] at e
  simp only [Fin.sum_univ_castSucc (n := 32), Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false, k, mul_sub, sum_sub_distrib, W]
  simp only [show ∀ j : Fin 32, gd (Array.ofFn sg) j = sg j.castSucc from fun j => by simp [gd, show j.1 < 33 by omega]; rfl, show gd (Array.ofFn sg) 32 = sg (Fin.last 32) by simp [gd], mul_assoc, ← mul_sum] at e
  linear_combination e
omit h
variable (s) (c : Coin Cell) in
noncomputable def frM (x : ℕ → Q) : IP Msg Cell ResM := chal (s.k.rk c id).cg fun y => VP.ip dK (c.src s.k.f.X) ((s.headY x (List.ofFn y)).bind fun g => s.backM g.1 g.2.1 g.2.2)
theorem frM_safe {c : Coin Cell} (h : s.CoreJ) (m : 4096 ≤ c.n) {f : ℕ → Q} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x J} (hL : J < 128 * s.blk) (hJ : J < 2 ^ s.LN)
    (n : let ln := s.ln (fun i => Coin.cdQ (f (2 ^ s.ub * s.MU + s.ix i))) J; ¬ s.k.P.Sat ln (pubK x (s.k.ni * J)) (s.k.wval ln (pubK x (s.k.ni * J)))) :
    Safe (1 / 2 ^ (128 + s.k.f.X)) (fun b => b.v.ev d ≠ TowerProofs.ip (s.k.f.LN + 16) (s.AwM b) f) (s.frM dK c x) := by
  have hs := c.src_ok h.k.num.1 (by omega); have H := h.k.sch
  replace hL : s.lv J = 1 := if_pos (by omega)
  have lu : ∀ c : List Q, c.length = s.k.f.gg + 3 → s.liv (s.k.unp c) = mle c fun j => s.lv (s.k.nat j) := fun c l => by rw [nat_mle l, liv_eq h.num (by simp [unp, l, LN]; omega)]
  generalize hl : s.ln (fun i => Coin.cdQ (f (2 ^ s.ub * s.MU + s.ix i))) = ln at n
  obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (s.k.f.gg + 3), J = s.k.nat j := by
    have : J / 8 < 2 ^ s.k.f.gg := by rw [LN, pow_add] at hJ; omega
    exact ⟨J / 8 + 2 ^ s.k.f.gg * brev 3 (J % 8), by have := Nat.mul_le_mul_left (2 ^ s.k.f.gg) (Nat.succ_le_of_lt (brev_lt 3 (J % 8))); rw [pow_add, Nat.mul_succ] at *; omega,
      by rw [nat, (dm this _).1, (dm this _).2, brev_brev (by omega)]; omega⟩
  obtain ⟨i, hi, n⟩ : ∃ i < 2 ^ s.k.NRB, TowerProofs.dot (s.k.rk c id).nt ((s.k.rk c id).Rw i) (s.k.tabl (ln (s.k.nat j)) (pubK x (s.k.ni * s.k.nat j)) (s.k.rk c id).st.length) ≠ 0 := by
    by_contra y; push Not at y
    exact n (sat_of H fun i u t v e => by have := y i u; simp only [rk, e, TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, v, if_true, R, List.length_map, List.length_range] at this; exact this)
  have nm := h.k.num
  have cg := c.draw (g := 5 + s.k.f.X) (π := fun w (i : Fin (s.k.f.gg + 3 + s.k.NRB)) => w (if i < s.k.f.gg then s.k.f.gg - 1 - i else i)) (fun i : Fin (s.k.f.gg + 3 + s.k.NRB) => if i < s.k.f.gg then s.k.f.gg - 1 - i else i) (Equiv.refl _) (fun _ => rfl)
    (fun a b e => Fin.ext (by dsimp only at e; split_ifs at e <;> omega)) (fun i => by split_ifs <;> omega) (by omega) (by positivity) (Coin.dd 5 _ (a := (s.k.f.gg + 3 + s.k.NRB : ℕ)) (by exact_mod_cast nm.2.1))
  have E : ∀ j w, TowerProofs.dot (s.k.P.w.size + s.k.P.fx.length) w (s.k.tabl (ln (s.k.nat j)) (pubK x (s.k.ni * s.k.nat j)) 0) = (s.k.rk c id).pub x w j + ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw w L z * bt (ln (s.k.nat j) L) z := fun j w => by
    have ha := fun (b s' : ℕ) (y : Ix) => toK_bit (K := Q) ((ln (s.k.nat j) (50 * s' + 2 * y.1 + b)).getLsbD (brev 6 y.2))
    have := end_ok (c := c) id H (ha 0) (ha 1) x j w
    simp only [rk, id] at this ⊢
    rwa [reix (ha 0) (ha 1) _ (s.k.vw w), show lnOf _ _ = ln (s.k.nat j) from funext fun L => BitVec.eq_of_getLsbD_eq fun z v => by
      have e := lnOf_bit (ha 0) (ha 1) L v
      refine (show ∀ x y : Bool, (toK x : Q) = toK y → x = y from fun x y => by cases x <;> cases y <;> simp [toK]) _ _ (e.trans ?_)
      split <;> dsimp only <;> rw [brev_brev (n := 6) v] <;> congr <;> omega] at this
  refine safe_chal (π := (s.k.rk c id).cg) cg _ (prs_nz _ 1 (s.k.f.gg + 3) (fun y => TowerProofs.dot (s.k.rk c (id : (ℕ → Q) → _)).nt ((s.k.rk c id).Rw (y / 2 ^ (s.k.f.gg + 3))) fun t => s.lv (s.k.nat (y % 2 ^ (s.k.f.gg + 3))) * s.k.tabl (ln (s.k.nat (y % 2 ^ (s.k.f.gg + 3)))) (pubK x (s.k.ni * s.k.nat (y % 2 ^ (s.k.f.gg + 3)))) (s.k.rk c (id : (ℕ → Q) → _)).st.length t)
    ⟨j + 2 ^ (s.k.f.gg + 3) * i, by show _ < 2 ^ (s.k.f.gg + 3 + s.k.NRB) * 1; rw [pow_add _ _ s.k.NRB]; nlinarith, by simpa only [dm hj, hL, one_mul] using n⟩) fun y z => ?_
  have l : ((List.ofFn y).take (s.k.f.gg + 3)).length = s.k.f.gg + 3 := by simp [rk]
  refine sb dK (φ := fun g => Safe _ _ (VP.ip dK _ (s.backM g.1 g.2.1 g.2.2))) (sb dK (stM_safe H dK d hs (ln := fun j => ln (s.k.nat j)) (pub := fun j => pubK x (s.k.ni * s.k.nat j)) (fun _ => s.lv01 _) lu _ le_rfl _ _ _ l ((adda_sz ..).trans (Array.size_replicate ..)) fun e => z ?_) fun a y => ?_) fun _ => id
  · have az := H.az; have mo := (monA_ok ((List.ofFn y).drop (s.k.f.gg + 3))).2; rw [show ((List.ofFn y).drop (s.k.f.gg + 3)).length = s.k.NRB by simp [rk]] at mo
    replace e : 0 = mle ((List.ofFn y).take (s.k.f.gg + 3)) fun j => TowerProofs.dot (s.k.rk c id).nt (fun t => ∑ i ∈ range (2 ^ s.k.NRB), ten (mon ((List.ofFn y).drop (s.k.f.gg + 3))) i * (s.k.rk c id).Rw i t)
        (fun t => s.lv (s.k.nat j) * s.k.tabl (ln (s.k.nat j)) (pubK x (s.k.ni * s.k.nat j)) (s.k.rk c id).st.length t) := (add_zero _).symm.trans (e.trans (congrArg _ (funext fun j => by
      have lt : ∀ i < s.k.P.az.length + s.k.P.fx.length, (if i < s.k.P.az.length then s.k.P.az.getD i 0 else s.k.P.w.size + (i - s.k.P.az.length)) < s.k.P.w.size + s.k.P.fx.length := fun i u => by
        split; swap; omega
        rw [List.getD_eq_getElem _ _ ‹_›]; exact (lt_size H (az.1 _ (List.getElem_mem _))).trans_le (by omega)
      rw [TowerProofs.dot, acc_dot _ _ (List.forall_mem_map.2 fun i u => by simpa using lt i (List.mem_range.1 u)), List.map_map]
      simp only [rk, TowerProofs.dot, sum_mul, R, List.length_map, List.length_range, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]; rw [sum_comm]; simp only [sum_ite_eq, mem_range]
      rw [← sum_subset (range_mono az.2.1) fun i _ u => if_neg (by rw [mem_range] at u; rw [if_neg (by omega)]; omega)]
      exact (sum_R _ _).trans (sum_congr rfl fun i u => by have := mem_range.1 u; rw [if_pos (lt i this)]; exact congrArg₂ _ (mo i (by omega)) (by simp)))))
    simp only [Nat.lt_one_iff, exists_eq_left, not_not]
    rw [e, tf_eq, prs_eq, show (eqP ((List.ofFn y).take (s.k.f.gg + 3)) ++ mon ((List.ofFn y).drop (s.k.f.gg + 3))).length = s.k.f.gg + 3 + s.k.NRB by simp [eqP, mon, rk], pow_add, sum_split, sum_comm, mle_eq, TowerProofs.ip, l]
    refine sum_congr rfl fun I m => ?_
    simp only [ten_eq, show ((List.ofFn y).take (s.k.f.gg + 3)).length = _ from l, dm (mem_range.mp m), TowerProofs.dot, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  obtain ⟨p1, p2⟩ := pullA_ok H (s.k.cov 0 0).toList (0, a.2.1) (by simp [y.2.1])
  have q1 : _ = (s.k.fw (gd a.2.1)).1 := congrArg Prod.fst p2; have q2 : gd _ = (s.k.fw (gd a.2.1)).2 := congrArg Prod.snd p2
  refine backM_safe h.num dK d hs (fun i _ => by rw [TF, h.k.cb]; rfl) (C := fun i => Coin.cdQ (f i)) (fun _ _ => Coin.cdQ_ok.1 _ _) rfl (fun i => Coin.cdQ_ok.2 _ (hf i)) h.ps (ents_bd h.bd _ _) (by simp [unp, y.1, LN]; omega) fun e => y.2.2 ?_
  dsimp only at e q1
  rw [hl, ← nat_mle y.1, PX.ev_ad, q1, q2, show _ + ls s.k.ord _ = mle a.1 fun j => (s.k.rk c id).pub x (gd a.2.1) j * s.lv (s.k.nat j) by
    simp only [rk, id, add_mul _ (List.sum _), ← List.sum_map_mul_right]; rw [mle, mle_add, ← mle, ← mle, mle_cmul, Vk.mle_ls, VP.sm_eq, ls_eq, lu _ y.1]
    refine congrArg₂ _ (by simp) (congrArg _ (List.map_congr_left fun i u => ?_))
    obtain ⟨w, e, o⟩ := H.ord.2 i u; rw [e]; cases w <;> dsimp only; exacts [by simp [mle_c], by simp [mle_c], by simp only [mul_assoc]; rw [mle_cmul, gd_mk, if_pos o.2, VP.sm_eq, (eqA_ok _).1, mle_eq]; simp only [gd_eq, lv, TowerProofs.ip, mul_ite, mul_one, mul_zero]]] at e
  rw [mle_congr fun j l => (show _ = (s.k.rk c id).pub x (gd a.2.1) j * s.lv (s.k.nat j) + ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw (gd a.2.1) L z * (s.lv (s.k.nat j) * bt (ln (s.k.nat j) L) z) by
    rcases s.lv01 (s.k.nat j) with u | u <;> simp only [u, one_mul, mul_one, E]; simp [TowerProofs.dot]).trans (congrArg _ (ents_sum h.bd _ fun L z => s.lv (s.k.nat j) * bt (ln (s.k.nat j) L) z)), mle, mle_add, ← mle, ← mle, ← e]
  linear_combination -(mle a.1 fun j => (s.k.rk c id).pub x (gd a.2.1) j * s.lv (s.k.nat j)) * two0 (K := Q)
#print axioms frM_safe
end TowerProofs.ReferenceVerifier.Vs
