import TowerProofs.WeightValues
/-! Exactness half: powers, kappa, public words, cf. -/
open Finset
namespace TowerProofs.ReferenceVerifier.WeightExact
open IndexMaps
variable (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q)
local notation "D" => den tv ρ
theorem d_pwF (x n) (h : 0 < n) : ∀ k, (pwF x n k).map D = (R (min n (2 ^ k))).map (D x ^ ·)
  | 0 => by simp [pwF, R, min_eq_right (show 1 ≤ n from h)]
  | k + 1 => by
    have e := d_pwF x n h k
    have l : (pwF x n k).length = min n (2 ^ k) := by simpa [R] using congrArg List.length e
    rw [pwF, List.map_append, List.map_map, show D ∘ (· * fr x k) = (· * D x ^ 2 ^ k) ∘ D by funext; simp, ← List.map_map, List.map_take, e, l, ← List.map_take, R, List.take_range, List.map_map,
      show min n (2 ^ (k + 1)) = min n (2 ^ k) + min (n - min n (2 ^ k)) (min n (2 ^ k)) by omega, R, List.range_add, List.map_append, List.map_map]
    exact congrArg _ (List.map_congr_left fun i m => by have := List.mem_range.mp m; simp only [Function.comp]; rw [← pow_add, min_eq_right (by omega), add_comm])
theorem d_pw (x) {n} (h : 0 < n) : (pw x n).map D = (R n).map (D x ^ ·) := by rw [pw, d_pwF _ _ _ _ h, min_eq_left Nat.lt_log2_self.le]
theorem et_bits : ∀ (l : List Q) (x), x < 2 ^ l.length → et l x = ∏ i ∈ range l.length, if x.testBit (l.length - 1 - i) then l.getD i 0 else l.getD i 0 + 1
  | [], x, h => by simp_all [et, eqT]
  | y :: l, x, h => by
    have := et_cons y l (Nat.mod_lt x (by positivity)) (x / 2 ^ l.length)
    have b : x / 2 ^ l.length < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using h)
    rw [Nat.mod_add_div, et_bits l _ (Nat.mod_lt _ (by positivity))] at this
    rw [this, List.length_cons, prod_range_succ', Nat.add_sub_cancel, Nat.sub_zero, Nat.testBit_eq_decide_div_mod_eq]
    refine congrArg₂ _ (prod_congr rfl fun i m => ?_) (by interval_cases x / 2 ^ l.length <;> simp [eqT, CharTwo.sub_eq_add, add_comm])
    have := mem_range.mp m
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.sub_sub, add_comm 1]; rfl
theorem d_top {n k off} {r : LV} (h : n ≤ r.length) (o : off < 2 ^ n) (l : k ≤ n) :
    D (prod 1 ((R (n - k)).map fun i => if off.testBit (n - 1 - i) then g r i else g r i + 1)) = et ((r.map D).take (n - k)) (off / 2 ^ k) := by
  have e : ((r.map D).take (n - k)).length = n - k := by simp; omega
  rw [et_bits _ _ (Nat.div_lt_of_lt_mul (by rwa [e, ← pow_add, Nat.add_sub_cancel' l])), e, d_prod, d_1, one_mul, List.map_map]
  refine (pR _ _).trans <| prod_congr rfl fun i m => ?_
  have := mem_range.mp m
  rw [Nat.testBit_div_two_pow, show n - k - 1 - i + k = n - 1 - i by omega, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this, ← List.getD_eq_getElem?_getD]
  simp only [Function.comp]; split_ifs <;> simp
theorem d_Q : ∀ (a b : LV) (k) (x : Tm), k ≤ a.length → k ≤ b.length → D (g ((a.zip b).scanl (fun q y => q * (y.2 + y.1 + 1)) x) k) = D x * ee 0 ((a.map D).take k) ((b.map D).take k)
  | a, b, 0, x, _, _ => by cases a.zip b <;> simp [g, ee, eqP, tenE]
  | u :: a, v :: b, k + 1, x, h, l => by
    rw [List.zip_cons_cons, List.scanl_cons]
    refine (d_Q a b k _ (by simpa using h) (by simpa using l)).trans ?_
    simp only [d_mul, d_add, d_1, ee, List.map_cons, List.take_succ_cons, eqP, tenE, pow_zero, pow_one, ← mul_assoc]
    congr 2; linear_combination -(D u * D v) * two0 (K := Q)
theorem d_Z (l : LV) : ∀ k ≤ l.length, D (g (l.foldl (fun z x => g z 0 * (x + 1) :: z) [1]) k) = et ((l.map D).take (l.length - k)) 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [et, eqT]
  | append_singleton l x ih =>
    intro k h; rw [List.foldl_concat]
    cases k with
    | zero => refine (d_mul tv ρ _ _).trans ?_
              rw [ih 0 (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp [et, eqT, CharTwo.sub_eq_add, mul_comm, add_comm]
    | succ k => refine (ih k (by simpa using h)).trans ?_
                rw [List.map_append, List.take_append_of_le_length (by simp)]; simp
/-- one term of kappa, in the form of run_ext -/
theorem d_kap {n k off} (b : Tm) {c r : LV} (h : r.length = n) (o : off < 2 ^ n) (l : k ≤ n) (m : k ≤ c.length) :
    D (b * prod 1 ((R (n - k)).map fun i => if off.testBit (n - 1 - i) then g r i else g r i + 1)) *
      D (g ((c.reverse.zip r.reverse).scanl (fun q x => q * (x.2 + x.1 + 1)) (1 : Tm)) k * g (c.foldl (fun z x => g z 0 * (x + 1) :: z) [1]) k) =
    D b * (et ((c.map D).take (c.length - k)) 0 * ee 0 ((c.map D).drop (c.length - k)).reverse ((r.map D).drop (n - k)).reverse * et ((r.map D).take (n - k)) (off / 2 ^ k)) := by
  rw [d_mul, d_mul, d_top _ _ h.ge o l, d_Z _ _ _ _ m, d_Q _ _ _ _ _ _ (by simpa) (by simp; omega), List.map_reverse, List.map_reverse, List.take_reverse, List.take_reverse]
  simp only [List.length_map, h, d_1]; ring
theorem zi_sum {α} (d : α) (F : α → ℕ → Q) : ∀ (l : List α) (s), ((l.zipIdx s).map fun x => F x.1 x.2).sum = ∑ i ∈ range l.length, F (l.getD i d) (s + i)
  | [], _ => rfl
  | x :: l, s => by rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zi_sum d F l, List.length_cons, sum_range_succ', add_comm]; simp [add_assoc, add_comm 1]
theorem et_one (r : List Q) : ∑ i ∈ range (2 ^ r.length), et r i = 1 := by simpa [et] using sum_eq1 r.reverse
def pubV (f : Fmt) (S : List Q) (a k : ℕ) : Q := if k ≤ f.nm then S.getD (k - 1) 0 else if k < 1 + f.nm + f.np then S.getD (f.nm + a * f.np + (k - 1 - f.nm)) 0 else 0
theorem d_pubs (f : Fmt) {S rp : LV} (h : f.nm ≤ S.length) : (f.pubs S rp).length = 1 + f.nm + f.np ∧
    ∀ k, D (g (f.pubs S rp) k) = if k = 0 then 1 else ∑ a ∈ range (2 ^ rp.length), et (rp.map D) a * pubV f (S.map D) a k := by
  refine ⟨by simp [Fmt.pubs, R]; omega, fun k => ?_⟩
  obtain _ | k := k; · rfl
  have l : (S.take f.nm).length = f.nm := by simp [h]
  simp only [Fmt.pubs, g, List.cons_append, List.getD_cons_succ, Nat.succ_ne_zero, if_false, pubV, Nat.add_sub_cancel]
  split_ifs with a b
  · have := et_one (rp.map D); rw [List.length_map] at this
    rw [← sum_mul, this, one_mul, List.getD_append _ _ _ _ (by omega), ← d_g, g, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt a, List.getD_eq_getElem?_getD]
  · generalize hl : (rp.length + 1) / 2 = lo
    rw [List.getD_append_right _ _ _ _ (by omega), l, ← g, d_R _ _ _ _ (by omega), d_ip, l_eqt _ (by positivity), min_self, d_0, add_zero, List.length_take_of_le (by omega),
      show 2 ^ rp.length = 2 ^ lo * 2 ^ (rp.length - lo) by rw [← pow_add]; congr; omega, sum_split]
    refine sum_congr rfl fun i m => ?_
    rw [d_R _ _ _ _ (mem_range.mp m), d_dot, List.map_map, d_eqt _ _ _ (mem_range.mp m), d_0, add_zero]
    refine Eq.trans (congrArg _ (zi_sum 0 (fun y j => D y * D (S.toArray.getD (f.nm + (i * 2 ^ lo + j) * f.np + (k - f.nm)) 0)) _ 0)) ?_
    rw [l_eqt _ (by positivity), min_self, mul_sum, show (rp.drop (rp.length - lo)).length = lo by simp; omega]
    refine sum_congr rfl fun j n => ?_
    rw [← g, d_eqt _ _ _ (mem_range.mp n), et_blk (by simp; omega) _ _ (mem_range.mp n), ← d_g, add_comm j, mul_comm _ i]
    simp [g]; ring
  · rw [List.getD_eq_default _ _ (by simp [R]; omega)]; simp
theorem d_pb {PB r : LV} (h : PB.length ≤ 2048) (l : r.length = 11) : D (dot ((R ((PB.length + 63) / 64)).map fun j => (g (eqt (r.take 5)) j, ip (sl PB (64 * j) 64) (eqt (r.drop 5))))) =
    ∑ k ∈ range PB.length, et (r.map D) k * D (g PB k) := by
  rw [d_dot, d_0, add_zero, List.map_map, sum_subset (range_mono (show PB.length ≤ 2 ^ 6 * ((PB.length + 63) / 64) by omega)) fun k _ m => by
    rw [g, List.getD_eq_default _ _ (not_lt.mp (mt mem_range.mpr m)), d_0, mul_zero], sum_split]
  refine (sR _ _).trans <| sum_congr rfl fun j m => ?_
  have m := mem_range.mp m
  simp only [Function.comp]
  rw [d_ip, d_0, add_zero, d_eqt _ _ _ (by simp [l]; omega), sum_subset (range_mono (show (sl PB (64 * j) 64).length ≤ 2 ^ 6 by simp [sl])) fun k _ m => by
    rw [g, List.getD_eq_default _ _ (not_lt.mp (mt mem_range.mpr m))]; simp, mul_sum]
  refine sum_congr rfl fun i n => ?_
  have n := mem_range.mp n
  rw [et_blk (by simp [l]) _ _ n, d_eqt _ _ _ (by simpa [l] using n), show g (sl PB (64 * j) 64) i = g PB (i + 2 ^ 6 * j) by simp [g, sl, List.getElem?_take_of_lt (show i < 64 from n), add_comm]]
  simp [l]; ring
theorem d_sel (n : Bool) : ∀ (o : LV) (w : List Bool), (((o.zip w).filterMap fun x => if x.2 != n then some x.1 else none).map D).sum = ∑ k ∈ range w.length, D (g o k) * (toK (w.getD k false) + toK n)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: o, b :: w => by
    rw [List.length_cons, sum_range_succ', List.zip_cons_cons, List.filterMap_cons]
    have := d_sel n o w
    cases b <;> cases n <;> simp_all [toK, CharTwo.add_self_eq_zero, add_comm]
theorem d_cfv (f : Fmt) {P : SlotProgramsModel.Prog} {l y} (h : y < 128) (c : ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y)
    (eu : LV) {oo : LV} (s : ∑ k ∈ range 64, D (g oo k) = 1) : D (g (f.cfv l eu oo) y) = ∑ t ∈ range f.C, D (g eu t) * ∑ k ∈ range 64, D (g oo k) * KL.cb P l t k y := by
  rw [Fmt.cfv, d_R _ _ _ _ h, d_dot, d_0, add_zero, List.map_map]
  refine (sR _ _).trans <| sum_congr rfl fun t _ => ?_
  simp only [Function.comp]; refine congrArg (D (g eu t) * ·) ?_
  have k : ∀ (n : Bool) (w : List Bool), w.length = 64 → D (sum ((if n then [1] else []) ++ (oo.zip w).filterMap fun x => if x.2 != n then some x.1 else none)) =
      ∑ k ∈ range 64, D (g oo k) * toK (w.getD k false) := fun n w e => by
    rw [d_sum, List.map_append, List.sum_append, d_sel, e]
    simp only [mul_add, sum_add_distrib, ← sum_mul, s]
    cases n <;> simp [toK, add_left_comm (1 : Q), CharTwo.add_self_eq_zero]
  exact (k _ _ (by simp [R])).trans (sum_congr rfl fun k m => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, R, List.getElem?_range (mem_range.mp m), Option.map_some, Option.getD_some, c])
end TowerProofs.ReferenceVerifier.WeightExact
