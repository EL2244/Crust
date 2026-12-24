import TowerProofs.PowerPublicWeights
/-! Exactness half: conj, column weights, the factors of TP. -/
open Finset
namespace TowerProofs.ReferenceVerifier.WeightExact
open IndexMaps
variable (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q)
local notation "D" => den tv ρ
theorem d_T0 {V : LV} {gg k c u} (l : V.length = 11 + gg + k) (h : u < c) : D (g (eql (sl V (11 + gg) k) c) u) = eqT ((V.map D).drop (11 + gg)) u := by
  rw [d_eql _ _ _ h, sl, List.take_of_length_le (by simp; omega)]; simp
/-- the lane's tops -/
theorem d_tp {rc : LV} {ub nu m u} (l : rc.length = 10 + ub) (h : u < m) (k : u / 2 < nu) : D (g ((R m).map fun u => g (eqt (sl rc 9 ub) nu) (u / 2) * (if u % 2 = 0 then g rc (9 + ub) + 1 else g rc (9 + ub))) u) =
    et ((rc.map D).drop 9) u := by
  have := et_blk (r := (rc.map D).drop 9) (s := 1) (by simp; omega) (u % 2) (u / 2) (by omega)
  rw [show u % 2 + 2 ^ 1 * (u / 2) = u by omega, show ((rc.map D).drop 9).length - 1 = ub by simp; omega, List.drop_drop, TowerProofs.Lv.drop_cons (j := 9 + ub) (by simp; omega), List.drop_of_length_le (l := rc.map D) (i := 9 + ub + 1) (by simp; omega)] at this
  rw [d_R _ _ _ _ h, d_mul, d_eqt _ _ _ k, this, mul_comm]
  refine congrArg₂ _ ?_ (by simp [sl]); split_ifs with e
  · simp [e, et, eqT, CharTwo.sub_eq_add, add_comm]
  · simp [show u % 2 = 1 by omega, et, eqT]
theorem d_ic (V : LV) : ([1, 2, 3, 0, 4, 5, 6, 7, 8].map (g V)).map D = ic (V.map D) := by simp only [List.map_map, ic, pick, ← d_g]; rfl
/-- group member, slot and tile of a layer weight -/
theorem d_lay {gg neu k c j} {rl ls eu V : LV} {re b : List Q} (l : V.length = 11 + gg + k ∧ neu ≤ c) (h1 : rl.map D = re.drop (re.length - gg) ∧ gg ≤ re.length)
    (h2 : (b.length = 2 ∧ ls.map D = b) ∨ (b = [] ∧ ls.map D = [0, 0])) (h3 : eu.length = neu ∧ ∀ u < neu, D (g eu u) = et (re.take (re.length - gg)) u) :
    ee j (rl.map D).reverse ((V.drop 9).map D) * ee j (ls.map D).reverse ((V.drop (9 + gg)).map D) * D (ip eu (eql (sl V (11 + gg) k) c) 0 j) = wE gg neu re b j (V.map D) := by
  rw [d_ip, d_0, add_zero, h3.1, wE, ee_take _ _ _ (by simp; omega), h1.1, sum_congr rfl fun u m => by rw [h3.2 u (mem_range.mp m), d_T0 _ _ l.1 ((mem_range.mp m).trans_le l.2)]]
  simp only [List.map_drop]; congr 2
  rcases h2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [y]
  · rw [ee_sum j rfl (by simp [x]; omega), ee_take _ _ _ (by simp [x])]
  · rw [x, TowerProofs.Lv.drop_cons (η := V.map D) (by simp; omega), TowerProofs.Lv.drop_cons (η := V.map D) (j := 9 + gg + 1) (by simp; omega)]; simp [ee, eqP, tenE, et, eqT, CharTwo.sub_eq_add]
theorem d_lane {gg C H ub k c j} {eu V : LV} {x : List Q} (l : V.length = 11 + gg + k ∧ 4 * C + H ≤ 4 * c ∧ 2 * C + H ≤ 2 ^ (ub + 1)) (h : eu.length = 2 * C + H ∧ ∀ u < 2 * C + H, D (g eu u) = et x u) :
    D (ip eu ((R (2 * C + H)).map fun u => g (eql (sl V (11 + gg) k) c) ((if u < 2 * C then 4 * (u / 2) + u % 2 else 4 * C + u - 2 * C) / 4) *
      g (eql (sl V (9 + gg) 2)) ((if u < 2 * C then 4 * (u / 2) + u % 2 else 4 * C + u - 2 * C) % 4)) 0 j) =
      ∑ u ∈ range (2 ^ (ub + 1)), et x u ^ 2 ^ j * (unit C H 0 (4 * C) u).elim 0 (eqT ((V.map D).drop (9 + gg))) := by
  rw [d_ip, d_0, add_zero, h.1, ← sum_subset (range_mono l.2.2) fun u _ m => by have := mt mem_range.mpr m; rw [unit, if_neg (by omega), if_neg this]; simp]
  refine sum_congr rfl fun u m => ?_
  have m := mem_range.mp m
  have l2 : (sl V (9 + gg) 2).length = 2 := by simp [sl]; omega
  rw [h.2 u m, d_R _ _ _ _ m, d_mul, show unit C H 0 (4 * C) u = some (if u < 2 * C then 4 * (u / 2) + u % 2 else 4 * C + u - 2 * C) by unfold unit; split_ifs <;> congr 1 <;> omega,
    d_T0 _ _ l.1 (by split_ifs <;> omega), d_eql _ _ _ (by rw [l2]; omega), Option.elim_some]
  have := eqT_app (((V.map D).drop (9 + gg)).take 2) (((V.map D).drop (9 + gg)).drop 2)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop, show 9 + gg + 2 = 11 + gg by omega] at this
  rw [this (ite _ _ _), mul_comm (eqT _ _)]; simp only [sl, List.map_take, List.map_drop]; rfl
theorem f_om (f : Fmt) (x) : f.om x = om f.CB x := by
  have : ∀ n, (R n).foldl (fun s i => if x.testBit i then s + f.CB i else s) 0 = ∑ i ∈ range n, if x.testBit i then f.CB i else 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [R, List.range_succ, List.foldl_concat, sum_range_succ, ← ih, R]; split_ifs <;> simp
  exact this 32
theorem tenE_range : ∀ (n) (w : ℕ → Q) (r : List Q), r.length = n → tenE 0 ((List.range n).map fun b => (1, w b)) r = ∏ b ∈ range n, (r.getD b 0 * (w b + 1) + 1)
  | 0, _, _, _ => by simp [tenE]
  | n + 1, w, x :: r, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, tenE, prod_range_succ', mul_comm]
    exact congrArg₂ _ (tenE_range n (fun b => w (b + 1)) r (by simpa using h)) (by simp; ring)
/-- the weight of the column at x = stratum j, nb free bits of the word w from bit b0 -/
theorem d_qw (f : Fmt) {V : LV} {r0 n j nb b0 x} (w : Tm) (l : V.length = r0 + n) (h : nb ≤ 32 ∧ b0 ≤ 96) (hx : ∀ i, x.testBit i = if i < nb then (D w).bit (b0 + i) else j.testBit (i - nb)) :
    D (prod 1 ((R n).reverse.map fun t => g V (r0 + t) * (.con (f.om (j * 2 ^ nb / 2 ^ t) + 1) + .view (mat fun i => if b0 + t ≤ i ∧ i < b0 + nb then f.CB (i - b0 - t) else 0) w) + 1)) =
      tenE 0 ((List.range n).map fun b => (1, om f.CB (x / 2 ^ b))) ((V.map D).drop r0) := by
  rw [tenE_range _ _ _ (by simp [l]), d_prod, d_1, one_mul, List.map_map, List.map_reverse, List.prod_reverse]
  refine (pR _ _).trans <| prod_congr rfl fun t _ => ?_
  simp only [Function.comp, d_add, d_mul, d_con, d_1, d_g, f_om, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [add_right_comm]; congr 3
  refine Eq.trans (congrArg _ ((KL.apl_eq _ _ _).trans (sum_congr rfl fun i m => show _ = ∑ k ∈ range 32, if i = b0 + t + k then (if t + k < nb then f.CB k * toK ((D w).bit i) else 0) else 0 from ?_))) ?_
  · rw [show (mat _).getD i 0 = _ by simp [mat, mem_range.mp m]; rfl]
    split_ifs with c
    · rw [sum_eq_single (i - b0 - t) (fun k _ e => if_neg (by omega)) fun e => absurd (mem_range.mpr (by omega)) e, if_pos (by omega), if_pos (by omega)]; rfl
    · rw [zero_mul]; exact (sum_eq_zero fun k _ => by split_ifs <;> first | rfl | omega).symm
  · rw [sum_comm, om, om, ← sum_add_distrib]
    refine sum_congr rfl fun k m => ?_
    have := mem_range.mp m
    simp only [sum_ite_eq', mem_range, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, hx, add_comm k t, add_assoc]
    by_cases c : t + k < nb
    · simp [c, not_le.mpr c, show b0 + (t + k) < 128 by omega, toK]
    · simp [c, not_lt.mp c]
end TowerProofs.ReferenceVerifier.WeightExact
