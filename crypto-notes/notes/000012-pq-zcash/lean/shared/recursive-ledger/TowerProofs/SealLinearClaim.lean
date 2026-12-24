import TowerProofs.ValueProgramTrees
/-! The seal: a false claim on the lanes leaves a false linear claim on the symbols. -/
open Finset
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier.Vs
open IP IndexMaps VP
attribute [local irreducible] instFintypeQ
variable (s : Vs) (B : T2 Q)
/-- bit i = z + 64 p of client J, in the coordinates B of the symbols -/
def Wb (J i : ℕ) : Q := let I := gath s.τ (i % 2 ^ (11 + s.hb) + 2 ^ (11 + s.hb) * (J % 2 ^ 7)); if i / 2 ^ (11 + s.hb) < s.NU then B (I / 2 ^ 5 + 2 ^ (13 + s.hb) * (i / 2 ^ (11 + s.hb) + s.NU * (J / 2 ^ 7))) (I % 2 ^ 5) else 0
def inL (J i : ℕ) : TowerField.K := s.KA i ^^^ (s.PS i).elim 0 fun p => .ofNat 64 (Nat.ofBits fun z : Fin 64 => decide (s.Wb B J (z + 64 * p) = 1))
def st (J t l : ℕ) : List TowerField.K := (KeccakPerm.RC.take l).foldl (fun a c => KeccakPerm.chi c (KeccakPerm.lin a)) ((List.range 25).map fun i => s.inL B J (25 * t + i))
/-- the lanes of client J -/
def ln (J L : ℕ) : TowerField.K := if L % 2 = 0 then s.inL B J (L / 2) else if L / 50 / 64 < s.k.f.neu then (KeccakPerm.fL ((List.range 25).map fun i => s.inL B J (25 * (L / 50) + i))).getD (L / 2 % 25) 0 else 0
theorem st_24 (J t : ℕ) : KeccakPerm.fL ((List.range 25).map fun i => s.inL B J (25 * t + i)) = s.st B J t 24 := by rw [KeccakPerm.fL_eq_fast]; rfl
def bt (a : TowerField.K) (z : ℕ) : Q := toK (a.getLsbD z)
def Xn (l m x : ℕ) : Q := if m / 2 ^ s.LN / 64 < s.k.f.neu then bt ((s.st B (m % 2 ^ s.LN) (m / 2 ^ s.LN) l).getD (x / 64) 0) (x % 64) else 0
def Wt (xr c : List Q) (i : ℕ) : Q := eqT ((s.pt xr c).drop 5) (i % 2 ^ (13 + s.hb)) * gd (s.hi xr c) (i / 2 ^ (13 + s.hb))
def Aw (o : Res) (i : ℕ) : Q := if ¬ (o.r0.length = s.LN ∧ o.r1.length = s.LN) then 0 else ∑ j ∈ range 32, gd o.sg j * (o.c0 * s.Wt o.xr o.r0 i + o.c1 * s.Wt o.xr o.r1 i) ^ 2 ^ j
def Num : Prop := (s.σ'.Perm (List.range (s.LN + (s.k.LC + 6))) ∧ pick 0 s.σ s.σ' = List.range (s.LN + (s.k.LC + 6)) ∧ s.τ.Perm (List.range (11 + s.hb + 7))) ∧
  7 ≤ s.LN ∧ 5 + s.hb ≤ s.PB ∧ s.NU ≤ 2 ^ (s.PB - 5 - s.hb) ∧ 0 < s.NU ∧ s.hb ≤ s.k.f.LN + 3 ∧ 2 ^ (s.LN - 7) * s.NU ≤ 2 ^ (s.k.f.LN + 3 - s.hb) ∧ s.k.f.neu ≤ 2 ^ s.k.LC
variable {s B}
theorem mle_comm (a b : List Q) (F : T2 Q) : (mle a fun i => mle b (F i)) = mle b fun j => mle a (F · j) := by
  simp only [mle_eq, TowerProofs.ip, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem mle_c (r : List Q) (a : Q) : (mle r fun _ => a) = a := by simpa [mle_one] using mle_cmul r a fun _ => 1
theorem mle_sp (r : List Q) {n} (h : n ≤ r.length) (F) : mle r F = mle (r.drop n) fun y => mle (r.take n) fun x => F (x + 2 ^ n * y) := by
  conv_lhs => rw [← List.take_append_drop n r, mle_app, List.length_take_of_le h]
theorem mle_lt {r : List Q} {n} (h : n ≤ 2 ^ r.length) (F : ℕ → Q) : (mle r fun i => if i < n then F i else 0) = ∑ i ∈ range n, eqT r i * F i := by
  rw [mle_eq, TowerProofs.ip, ← sum_subset (range_mono h) fun i _ m => by rw [if_neg (mt mem_range.mpr m), mul_zero]]; exact sum_congr rfl fun i m => by rw [if_pos (mem_range.mp m)]
theorem X_step (k) (h : k < 24) (m x) (l : x < 1600) : let b := fun x => ((src x).map (s.Xn B k m)).sum
    s.Xn B (k + 1) m x = b x + (b (nb 1 x) + 1) * b (nb 2 x) + if x < 64 ∧ (KeccakPerm.RC.getD k 0).testBit x then (if m / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0) else 0 := by
  unfold Xn; split; swap; simp
  have e : ∀ J t, s.st B J t (k + 1) = KeccakPerm.chi (KeccakPerm.RC.getD k 0) (KeccakPerm.lin (s.st B J t k)) := fun J t => by
    rw [st, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; rfl
  rw [e]; generalize s.st B _ _ k = a
  have b : ∀ j, ∀ z < 64, ((src (64 * j + z)).map fun x => bt (a.getD (x / 64) 0) (x % 64)).sum = toK (@KeccakPerm.linB Bool ⟨xor⟩ (fun j z => (a.getD j 0).getLsbD z) j z) := fun j z u => by
    have q : ∀ j u, (64 * j + u % 64) / 64 = j ∧ (64 * j + u % 64) % 64 = u % 64 := by omega
    rw [src, show (64 * j + z) / 64 = j by omega, show (64 * j + z) % 64 = z by omega, ← @KeccakPerm.linB_map _ _ ⟨xor⟩ _ toK toK_add,
      ← @KeccakPerm.linB_map _ Q ⟨(· ++ ·)⟩ _ (fun l : List ℕ => (l.map fun x => bt (a.getD (x / 64) 0) (x % 64)).sum) fun x y => by show (List.map _ (x ++ y)).sum = _; rw [List.map_append, List.sum_append]]
    simp only [KeccakPerm.linB, KeccakPerm.colB, List.map_singleton, List.sum_singleton, q, bt]
  have z := Nat.mod_lt x (show 0 < 64 by omega)
  have := b (x / 64) _ z; rw [Nat.div_add_mod] at this
  dsimp only; rw [this, nb, nb, b _ _ z, b _ _ z]
  rw [bt, ← KeccakPerm.lay_rep (a := fun j z => (a.getD j 0).getLsbD z) (fun _ _ _ _ => rfl) _ _ (by omega) _ z]
  refine (toK_add _ _).trans (congrArg₂ _ ((toK_add _ _).trans (congrArg _ ((toK_mul _ _).trans (congrArg (· * _) (toK_add _ _))))) ?_)
  by_cases c : x < 64
  · simp [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, c, toK]
  · simp [c, show x / 64 ≠ 0 by omega, toK]
theorem mkU_dot {E : En} (hE : ∀ x ∈ E, x.2.1 < s.nm) (e) (G : ℕ → Q) : ∑ x ∈ range 1600, gd (s.mkU E e) x * G x =
    (E.map fun x => (if x.2.2 % 2 = 1 then x.1 * gd e (x.2.2 / 50) else 0) * ∑ z ∈ range 64, s.mp x.2.1 z * G (z + 64 * (x.2.2 / 2 % 25))).sum := by
  refine Eq.trans ?_ ((acc_dot (n := 25 * s.nm) (fun i => ∑ z ∈ range 64, s.mp (i / 25) z * G (z + 64 * (i % 25))) (E.map fun x => (25 * x.2.1 + x.2.2 / 2 % 25, if x.2.2 % 2 = 1 then x.1 * gd e (x.2.2 / 50) else 0))
    (List.forall_mem_map.2 fun x m => by have := hE x m; dsimp only; omega)).trans (by rw [List.map_map]; exact congrArg _ (List.map_congr_left fun x _ => by
      simp only [Function.comp, show (25 * x.2.1 + x.2.2 / 2 % 25) / 25 = x.2.1 by omega, show (25 * x.2.1 + x.2.2 / 2 % 25) % 25 = x.2.2 / 2 % 25 by omega])))
  rw [mkU, sum_split 64 25, sum_split, sum_comm (s := range s.nm)]
  refine sum_congr rfl fun l a => ?_
  simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun z b => ?_
  have := mem_range.mp a; have := mem_range.mp b
  rw [gd_mk, if_pos (by omega), VP.sm_eq, sum_mul]
  exact sum_congr rfl fun m _ => by rw [(dm this l).1, (dm this l).2, (dm (mem_range.mp a) m).1, (dm (mem_range.mp a) m).2, add_comm l]; split <;> simp [*, mul_assoc]
theorem lane (hB : ∀ i c, Bit (B i c)) (c : List Q) (i) (g : ℕ → Q) : (mle c fun J => ∑ z ∈ range 64, g z * bt (s.inL B J i) z) = s.kb i g + (s.PS i).elim 0 fun p => ∑ z ∈ range 64, g z * mle c (s.Wb B · (z + 64 * p)) := by
  have k : s.kb i g = ∑ z ∈ range 64, g z * bt (s.KA i) z := by unfold kb; dsimp only; split <;> simp [*, bt, toK, VP.sm_eq]
  rw [k, mle_sum]; unfold inL; cases s.PS i
  · simp [mle_c]
  · rw [Option.elim_some, ← sum_add_distrib]
    refine sum_congr rfl fun z m => ?_
    rw [← mul_add, ← mle_c c (bt _ z), mle, mle, mle, ← mle_add]; congr; funext J
    rw [bt, BitVec.getLsbD_xor, Option.elim_some, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ (mem_range.mp m), decide_eq_true (mem_range.mp m), Bool.true_and]
    exact (toK_add _ _).trans (congrArg _ (toK_dec (by unfold Wb; dsimp only; split; exacts [hB _ _, .inl rfl])))
theorem pw_dot {n} {o : Option ℕ} (h : ∀ p ∈ o, p < 2 ^ n) (g F : ℕ → Q) : TowerProofs.ip (n + 6) (fun i => if o = some (i / 64) then g (i % 64) else 0) F = o.elim 0 fun p => ∑ z ∈ range 64, g z * F (z + 64 * p) := by
  rw [TowerProofs.ip, add_comm, pow_add, sum_split]; cases o with
  | none => simp
  | some p =>
    rw [sum_eq_single p (fun q _ e => sum_eq_zero fun z m => by rw [if_neg (by have := mem_range.mp m; simp; omega), zero_mul]) fun m => absurd (mem_range.mpr (h p rfl)) m]
    exact sum_congr rfl fun z m => by have := mem_range.mp m; rw [if_pos (by congr; omega), show (z + 2 ^ 6 * p) % 64 = z by omega]; rfl
variable (h : s.Num)
include h
theorem hi_ok (xr : List Q) {c : List Q} (l : c.length = s.LN) : (s.hi xr c).size = 2 ^ (s.LN - 7) * s.NU ∧ ∀ F : ℕ → Q → Q, (∀ i, F i 0 = 0) → ∑ i ∈ range (2 ^ (s.k.f.LN + 3 - s.hb)), F i (gd (s.hi xr c) i) = ∑ i ∈ range (s.hi xr c).size, F i (gd (s.hi xr c) i) := by
  have e : (s.hi xr c).size = 2 ^ (s.LN - 7) * s.NU := by simp [hi, tb, (eqA_ok _).1, l]
  exact ⟨e, fun F z => (sum_subset (range_mono (e ▸ h.2.2.2.2.2.2.1)) fun i _ m => by rw [gd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using m)]; exact z i).symm⟩
theorem pt_len (xr c : List Q) : (s.pt xr c).length = 5 + (13 + s.hb) := by have := h.1.2.2.length_eq; simp only [List.length_range] at this; simp only [pt, pick, List.length_map]; omega
theorem S_split {xr c : List Q} (x : xr.length = s.PB + 6) (l : c.length = s.LN) : (mle xr fun i => mle c (s.Wb B · i)) =
    ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), s.Wt xr c i * B i e := by
  obtain ⟨p, n1, n2, n3, n4, n5, -⟩ := id h
  have l1 : (xr.take (11 + s.hb)).length = 11 + s.hb := List.length_take_of_le (by omega)
  have l2 : (c.take 7).length = 7 := List.length_take_of_le (by omega)
  have l3 := pt_len h xr c
  have a : ∀ u a, (mle (xr.take (11 + s.hb)) fun i => mle (c.take 7) fun j => s.Wb B (j + 2 ^ 7 * a) (i + 2 ^ (11 + s.hb) * u)) =
      if u < s.NU then ∑ e ∈ range 32, eqT ((s.pt xr c).take 5) e * mle ((s.pt xr c).drop 5) fun g => B (g + 2 ^ (13 + s.hb) * (u + s.NU * a)) e else 0 := fun u a => by
    rw [mle_comm, mle_congr fun j m => mle_congr fun i n => by rw [Wb, (dm (l1 ▸ n) u).1, (dm (l1 ▸ n) u).2, (dm (l2 ▸ m) a).1, (dm (l2 ▸ m) a).2]]
    split; swap; simp only [mle_c]
    have := mle_perm (τ := s.τ) (P := xr.take (11 + s.hb) ++ c.take 7) (by rw [List.length_append, l1, l2]; exact p.2.2) fun I => B (I / 2 ^ 5 + 2 ^ (13 + s.hb) * (u + s.NU * a)) (I % 2 ^ 5)
    rw [mle_app, l1] at this
    rw [this, ← pt, mle_sp _ (show 5 ≤ _ by omega), mle_comm, mle_eq, List.length_take_of_le (by omega)]
    refine sum_congr rfl fun e m => ?_
    have : e < 32 := mem_range.mp m
    simp only [show ∀ g, (e + 2 ^ 5 * g) / 2 ^ 5 = g by omega, show ∀ g, (e + 2 ^ 5 * g) % 2 ^ 5 = e by omega]
  rw [mle_sp xr (show 11 + s.hb ≤ _ by omega)]
  simp only [mle_sp c (show 7 ≤ _ by omega), mle_comm (xr.take _) (c.drop 7), a]
  rw [mle_comm]; simp only [mle_lt (show s.NU ≤ 2 ^ (xr.drop (11 + s.hb)).length by rwa [List.length_drop, show xr.length - (11 + s.hb) = s.PB - 5 - s.hb by omega])]
  simp only [mul_sum (range 32), sum_comm (s := range s.NU), mul_left_comm (eqT (xr.drop _) _), ← mul_sum (range s.NU), mle_sum]
  refine sum_congr rfl fun e _ => congrArg _ ?_
  rw [show s.k.f.LN + 16 = 13 + s.hb + (s.k.f.LN + 3 - s.hb) by omega, pow_add 2 (13 + s.hb), sum_split, sum_congr rfl (s₁ := range (2 ^ (s.k.f.LN + 3 - s.hb))) (g := fun i => gd (s.hi xr c) i * mle ((s.pt xr c).drop 5) fun g => B (g + 2 ^ (13 + s.hb) * i) e) fun i _ => by
    rw [mle_eq, List.length_drop, l3, Nat.add_sub_cancel_left, TowerProofs.ip, mul_sum]; exact sum_congr rfl fun g m => by rw [Wt, (dm (mem_range.mp m) i).1, (dm (mem_range.mp m) i).2]; ring,
    (hi_ok h xr l).2 (fun i y => y * mle _ fun g => B (g + 2 ^ (13 + s.hb) * i) e) (fun _ => zero_mul _), (hi_ok h xr l).1, mul_comm, sum_split, sum_comm]
  refine sum_congr rfl fun u m => ?_
  rw [mle_eq (c.drop 7), List.length_drop, l, TowerProofs.ip, mul_sum]
  refine sum_congr rfl fun a n => ?_
  have := mem_range.mp m; have := Nat.mul_le_mul_left s.NU (Nat.succ_le_of_lt (mem_range.mp n))
  rw [hi, gd_mk, if_pos (by rw [(eqA_ok _).1, List.length_drop, l]; linarith [Nat.mul_succ s.NU a]), (dm (mem_range.mp m) a).1, (dm (mem_range.mp m) a).2, gd_eq, gd_eq]; ring
theorem wt_ext (o) : Ext (s.k.f.LN + 16) (s.wt o) (s.Aw o) := fun GV l => by
  unfold wt Aw; dsimp only; split; exact (mle_c _ _).symm
  have k : ∀ c j, c.length = s.LN → prd j ((s.pt o.xr c).drop 5) GV * (sm (s.hi o.xr c).size fun i => sq j (gd (s.hi o.xr c) i) * gd (eqA (GV.drop (13 + s.hb))) i) = mle GV fun i => s.Wt o.xr c i ^ 2 ^ j := fun c j e => by
    have := h.2.2.2.2.2.1; have l1 : (GV.take (13 + s.hb)).length = 13 + s.hb := List.length_take_of_le (by omega)
    have l2 : ((s.pt o.xr c).drop 5).length = 13 + s.hb := by simp [pt_len h]
    rw [mle_sp GV (show 13 + s.hb ≤ _ by omega), mle_congr fun y _ => mle_congr fun x m => by rw [Wt, (dm (l1 ▸ m) y).1, (dm (l1 ▸ m) y).2, mul_pow, mul_comm], prd_eq, ← WeightExact.ee_take j _ _ l2.le, ee, ← eq_dot j (l1.trans l2.symm), VP.sm_eq,
      ← (hi_ok h o.xr e).2 (fun i y => sq j y * gd (eqA (GV.drop (13 + s.hb))) i) fun _ => by simp [Cx.sq_eq]]
    simp only [mle_cmul]; simp only [mle_eq, TowerProofs.ip, l1, l2, List.length_drop, l, Cx.sq_eq, gd_eq, show s.k.f.LN + 16 - (13 + s.hb) = s.k.f.LN + 3 - s.hb by omega, mul_sum _ _ (∑ _ ∈ _, _), mul_comm (eqT (GV.take _) _)]
    exact sum_congr rfl fun _ _ => by ring
  have e := not_not.mp ‹_›
  simp only [ls_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k _ _ e.1, k _ _ e.2]
  rw [mle_sum]; simp only [VP.sm_eq, add_pow_char_pow, mul_pow, mle_lin, Cx.sq_eq, mul_add, sum_add_distrib]
variable {Msg Cell : Type} [Fintype Cell] (dK : Msg → ℕ → Q) {r : Src Q Cell} {ε : ℝ}
set_option maxHeartbeats 400000 in
theorem back_safe (hs : r.OK ε) (hT : ∀ i < 32, s.k.f.TF i = tfQ i) (hB : ∀ i c, Bit (B i c)) {f : ℕ → Q} (hf : ∀ i, f i = ∑ c ∈ range 32, tfQ c * B i c) (hP : ∀ i, ∀ p ∈ s.PS i, p < 2 ^ s.PB)
    {E : En} (hE : ∀ x ∈ E, x.2.1 < s.nm ∧ x.2.2 / 50 < 2 ^ (s.k.LC + 6)) {c v} (l : c.length = s.LN) (n : v ≠ mle c fun J => (E.map fun x => x.1 * ∑ z ∈ range 64, s.mp x.2.1 z * bt (s.ln B J x.2.2) z).sum) :
    Safe ε (fun o => o.v ≠ TowerProofs.ip (s.k.f.LN + 16) (s.Aw o) f) (VP.ip dK r (s.back c E v)) := fun m => by
  obtain ⟨⟨p1, p2, -⟩, n1, n2, -, -, -, -, n7⟩ := id h
  have pκ : s.κ.Perm (List.range (s.PB + 6)) := by rw [add_comm, List.range_add, ← List.range'_eq_map_range]; exact (List.reverse_perm _).append (List.reverse_perm _)
  have lσ : s.σ'.length = s.LN + (s.k.LC + 6) := by simpa using p1.length_eq
  have pm : ∀ ρ : List Q, ρ.length = s.LN + (s.k.LC + 6) → ∀ Y, (mle ρ fun I => Y (gath s.σ' I)) = mle (pick 0 ρ s.σ') Y := fun ρ e => mle_perm (e ▸ p1)
  dsimp only; generalize (if 0 < 1 then dK m 0 else 0) = v1
  set t1 := (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * mle c fun J => ∑ z ∈ range 64, s.mp x.2.1 z * bt (s.inL B J (x.2.2 / 2)) z).sum with ht
  refine sb dK (φ := fun b => v1 = t1 → b.1.length = s.k.LC + 6 ∧ b.2 ≠ mle (c ++ b.1) fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.Xn B 24 m x) ?_ fun b y =>
    sb dK (φ := fun o => v1 = t1 → o.2.2 ≠ mle (pick 0 o.1 s.σ') fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.Xn B 0 m x) ?_ fun o y => ?_
  · by_cases e : v1 = t1; swap; exact safe_true hs.1 _ fun _ t => absurd t e
    refine (qrs_safe dK hs (univ : Finset (Fin E.length)) (fun i t => if E[i.1].2.2 / 50 = t then (if E[i.1].2.2 % 2 = 1 then E[i.1].1 else 0) else 0)
      (fun i t => mle c fun J => ∑ z ∈ range 64, s.mp E[i.1].2.1 z * s.Xn B 24 (J + 2 ^ s.LN * t) (z + 64 * (E[i.1].2.2 / 2 % 25))) _ _ _ fun z => n ?_).mono fun b z _ => ⟨by simpa using z.1, fun t => z.2 (t.trans ?_)⟩
    · rw [Vk.mle_ls, ← Fin.sum_univ_fun_getElem, ← CharTwo.add_cancel_right v v1, z, e, ht, ← Fin.sum_univ_fun_getElem, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [folds_nil, TowerProofs.ip, ite_mul, zero_mul, sum_ite_eq, mem_range, (hE _ (List.getElem_mem i.2)).2, if_true, mle_cmul, ln, st_24]
      rcases Nat.mod_two_eq_zero_or_one E[i.1].2.2 with u | u <;> simp only [u, if_true, zero_ne_one, one_ne_zero, if_false, zero_add, add_zero]
      exact congrArg _ (mle_congr fun J a => sum_congr rfl fun z b => by rw [Xn, (dm (l ▸ a) _).1, (dm (l ▸ a) _).2, (dm (mem_range.mp b) _).1, (dm (mem_range.mp b) _).2]; split <;> simp [bt, toK])
    · rw [mle_sum, mkU_dot fun x m => (hE x m).1, ← Fin.sum_univ_fun_getElem]
      refine sum_congr rfl fun i _ => congrArg₂ _ ?_ (by simp only [mle_sum, mle_app, l])
      have := (hE _ (List.getElem_mem i.2)).2
      simp only [mle_eq, TowerProofs.ip, z.1, List.length_nil, zero_add, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_range, this, if_true, gd_eq, mul_comm]
  · by_cases e : v1 = t1; swap; exact safe_true hs.1 _ fun _ t => absurd t e
    have lp : (pick 0 (c ++ b.1) s.σ).length = s.LN + (s.k.LC + 6) := by simpa [pick, σ'] using lσ
    refine (layers_safe dK hs (X := fun l I => s.Xn B l (gath s.σ' I)) (lv := fun I => if gath s.σ' I / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0) (fun ρ e => ?_) 24 (fun k a I => X_step k a _) _ _ _ lp fun z => (y e).2 (z.trans ?_)).mono
      fun o z _ => pm _ z.1 (fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.Xn B 0 m x) ▸ z.2
    · have lq : (pick 0 ρ s.σ').length = s.LN + (s.k.LC + 6) := by simpa [pick] using lσ
      rw [pm ρ e fun m => if m / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0, mle_sp _ (show s.LN + 6 ≤ _ by omega), mle_congr fun y _ => (mle_congr fun x a => by
        rw [List.length_take_of_le (by omega)] at a; rw [Nat.div_div_eq_div_mul, show 2 ^ s.LN * 64 = 2 ^ (s.LN + 6) from (pow_add 2 _ 6).symm, (dm a y).2]).trans (mle_c _ _),
        mle_lt (by rwa [List.length_drop, lq, show s.LN + (s.k.LC + 6) - (s.LN + 6) = s.k.LC by omega]) fun _ => 1]
      simp only [pre, VP.sm_eq, gd_eq, mul_one]
    · rw [pm _ lp fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.Xn B 24 m x]; congr
      conv_rhs => rw [← pick_id (c ++ b.1), List.length_append, l, (y e).1, ← p2]
      simp only [pick, List.length_map, List.map_map] at lp ⊢
      exact List.map_congr_left fun t u => by have := List.mem_range.mp (p1.mem_iff.mp u); simp [lp, this]
  clear n; generalize hp : pick 0 o.1 s.σ' = p at y ⊢
  have lp : p.length = s.LN + (s.k.LC + 6) := by simpa [← hp, pick] using lσ
  have l1 : (p.take s.LN).length = s.LN := List.length_take_of_le (by omega)
  have t2 : (mle p fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.Xn B 0 m x) = ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * bt (s.inL B J i) z := by
    rw [mle_sp p (show s.LN ≤ _ by omega), mle_congr (g := fun t => if t < 64 * s.k.f.neu then ∑ i ∈ range 25, 1 * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * i + z) * bt (s.inL B J (i + 25 * t)) z else 0) fun t _ => by
      rw [mle_congr fun J a => by simp only [Xn, dm (l1 ▸ a), show t / 64 < s.k.f.neu ↔ t < 64 * s.k.f.neu by omega]; rfl]; split; swap; simp [mle_c]
      rw [← mle_sum]; congr; funext J; rw [sum_split 64 25]
      exact sum_congr rfl fun i a => by rw [one_mul]; exact sum_congr rfl fun z b => by rw [(dm (mem_range.mp b) i).1, (dm (mem_range.mp b) i).2, add_comm z, add_comm i]; exact congrArg (_ * bt · z) (KeccakPerm.gm (fun i => s.inL B J (25 * t + i)) (mem_range.mp a)),
      mle_lt (by rw [List.length_drop, lp, Nat.add_sub_cancel_left, pow_add]; omega), show 1600 * s.k.f.neu = 25 * (64 * s.k.f.neu) by omega, sum_split 25]
    exact sum_congr rfl fun t _ => by rw [mul_sum]; exact sum_congr rfl fun i a => by rw [(dm (mem_range.mp a) t).1, (dm (mem_range.mp a) t).2, one_mul]
  rw [t2] at y
  refine safe_chal (hs.d 0) _ (pow_ne (n := 2) (a := ([v1, o.2.2].getD · 0)) (b := ([t1, ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * bt (s.inL B J i) z].getD · 0)) (m := 1) ((em (v1 = t1)).elim (fun e => ⟨1, one_lt_two, y e⟩) fun e => ⟨0, two_pos, e⟩) (by norm_num)) fun mu y => ?_
  have a0 : ∀ F, TowerProofs.ip (s.PB + 6) (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) F =
      (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * (s.PS (x.2.2 / 2)).elim 0 fun p => ∑ z ∈ range 64, s.mp x.2.1 z * F (z + 64 * p)).sum := fun F => by
    simp only [← pw_dot (hP _), TowerProofs.ip, ← List.sum_map_mul_right, Vk.ls_comm, mul_sum, mul_assoc]
  have a1 : ∀ F, TowerProofs.ip (s.PB + 6) (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) F =
      mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * (s.PS i).elim 0 fun q => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * F (z + 64 * q) := fun F => by
    simp only [← pw_dot (hP _) fun z => gd o.2.1 (64 * (_ % 25) + z), TowerProofs.ip, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  generalize (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) = A0 at a0
  generalize (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) = A1 at a1
  refine sb dK (qrs_safe dK hs univ (fun (b : Bool) i => cond b A1 A0 (gath s.κ i)) (fun b i => mle (cond b (p.take s.LN) c) (s.Wb B · (gath s.κ i))) _ _ _ fun z => y ?_) fun xi z w => ?_
  · have br := fun A S : ℕ → Q => sum_gath pκ fun i => A i * S i
    simp only [Fintype.sum_bool, folds_nil, cond, TowerProofs.ip] at z a0 a1
    rw [br A0 fun i => mle c (s.Wb B · i), br A1 fun i => mle (p.take s.LN) (s.Wb B · i)] at z
    simp only [a0, a1, ls_eq, VP.sm_eq, gd_eq, ← ite_zero_mul] at z
    simp only [sum_range_succ _ 1, sum_range_one, List.getD_cons_zero, List.getD_cons_succ, ht, lane hB, mul_add, sum_add_distrib, List.sum_map_add] at z ⊢
    linear_combination z - ((E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * s.kb (x.2.2 / 2) (s.mp x.2.1)).sum + mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * s.kb i fun z => gd o.2.1 (64 * (i % 25) + z)) * two0 (K := Q)
  have lx : (pick 0 xi.1 s.κ).length = s.PB + 6 := by simpa [pick] using pκ.length_eq
  have rv := mle_perm (τ := s.κ) (P := xi.1) (by rw [z.1]; simpa using pκ)
  have z2 := z.2
  simp only [Fintype.sum_bool, cond, rv] at z2
  rw [rv fun i => mle c (s.Wb B · i), rv fun i => mle (p.take s.LN) (s.Wb B · i)] at z2
  dsimp only; generalize pick 0 xi.1 s.κ = xr at *
  have ev : ∀ (A : ℕ → Q), mle xr A = TowerProofs.ip (s.PB + 6) A fun i => eqT (xr.drop 6) (i / 64) * eqT (xr.take 6) (i % 64) := fun A => by
    have := fun i => eqT_app (xr.take 6) (xr.drop 6) i
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at this
    rw [mle_eq, lx]; exact sum_congr rfl fun i _ => by rw [this]; ring
  have el : ∀ (o : Option ℕ) (g : ℕ → Q), (o.elim 0 fun q => ∑ z ∈ range 64, g z * (eqT (xr.drop 6) ((z + 64 * q) / 64) * eqT (xr.take 6) ((z + 64 * q) % 64))) = o.elim 0 (gd (eqA (xr.drop 6))) * sm 64 fun z => gd (eqA (xr.take 6)) z * g z := fun o g => by
    cases o; simp; simp only [Option.elim_some, VP.sm_eq, gd_eq, mul_sum]; exact sum_congr rfl fun z m => by rw [(dm (mem_range.mp m) _).1, (dm (mem_range.mp m) _).2]; ring
  rw [S_split h lx l, S_split h lx l1, show (s.pt xr (p.take s.LN)).take 5 = (s.pt xr c).take 5 by simp [pt, τ, pick, List.getElem?_append_left, show ∀ i < 11, i < min (11 + s.hb) xr.length by omega], ev A0, ev A1, a0, a1] at z2
  simp only [el] at z2
  generalize h0 : ls E _ = c0; generalize h1 : mu * sm _ _ = c1
  rw [show (List.map _ E).sum = c0 by rw [← h0, ls_eq]; exact congrArg _ (List.map_congr_left fun x m => by rw [gd_mk, if_pos (hE x m).1, ite_zero_mul]),
    show mu * ∑ _ ∈ _, _ = c1 by rw [← h1, VP.sm_eq]; exact congrArg _ (sum_congr rfl fun i _ => by rw [gd_mk, if_pos (by omega), gd_eq])] at z2
  split; swap; trivial
  next ck =>
  let t := fun e => ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), (c0 * s.Wt xr c i + c1 * s.Wt xr (p.take s.LN) i) * B i e
  have : ∃ e < 32, (if e < 32 then dK w e else 0) ≠ t e := ex_ne (F := fun e x => eqT ((s.pt xr c).take 5) e * x) fun e => z2 (by
    rw [ck, VP.sm_eq]; simp only [gd_eq, e, t, add_mul, sum_add_distrib, mul_add, mul_assoc, ← mul_sum, mul_left_comm _ c0, mul_left_comm _ c1, add_comm])
  refine safe_chal (hs.v 0 (by norm_num) le_rfl) _ (by simpa using (aff_pr 32 0 (fun j => ∑ e ∈ range 32, tfQ e * ((if e < 32 then dK w e else 0) - t e) ^ 2 ^ j)
    (.inr (moore tfQ_indep (this.imp fun c h => ⟨h.1, sub_ne_zero.mpr h.2⟩))))) fun sg x e => x ?_
  simp only [TowerProofs.ip, Aw, l, l1, and_self, not_true, if_false, VP.sm_eq, sum_mul] at e
  rw [sum_comm (t := range 32), sum_range, sum_range (n := 32), ← sub_eq_zero, ← sum_sub_distrib] at e
  refine Eq.trans (sum_congr rfl fun j _ => ?_) e
  simp only [show gd (Array.ofFn sg) j = sg j by simp [gd], mul_assoc, ← mul_sum, sub_pow_char_pow, mul_sub, sum_sub_distrib]
  refine congrArg₂ (· - ·) (congrArg (sg j * ·) ?_) (congrArg (sg j * ·) ?_)
  · exact sum_congr rfl fun i m => by rw [gd_mk, if_pos (mem_range.mp m), if_pos (mem_range.mp m), hT i (mem_range.mp m), Cx.sq_eq]
  · simp only [t, fr_sum, mul_pow _ (B _ _), (hB _ _).pow, mul_sum, hf]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
#print axioms back_safe
end TowerProofs.ReferenceVerifier.Vs
