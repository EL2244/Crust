import TowerProofs.JaggedGateArgument
import StratifiedProduct
/-! Instances: the code in the novel basis, plain and coded pins, both query laws, the split of a block, tensor weights, ground coins. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
section RS
/-- a Cantor basis of GF(2^32) -/
def Cantor (cb : ℕ → K) : Prop := cb 0 = 1 ∧ ∀ i < 31, cb (i + 1) * cb (i + 1) + cb (i + 1) = cb i
def om (cb : ℕ → K) (x : ℕ) : K := ∑ i ∈ range 32, if x.testBit i then cb i else 0
/-- the built code: position x, coefficient I weighs the product of om (x >> b) over the set bits b of I -/
def rs (cb : ℕ → K) (n k nv : ℕ) : Code K := ⟨n, k, fun x I => if x < 2 ^ 32 then ∏ b ∈ range nv, if I.testBit b then om cb (x / 2 ^ b) else 1 else 0⟩
variable {cb : ℕ → K} (hC : Cantor cb)
include hC
theorem om_shift {x : ℕ} (hx : x < 2 ^ 32) : om cb x * om cb x + om cb x = om cb (x / 2) := by
  have h63 : (x / 2).testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
  simp only [om]
  rw [CharTwo.sum_mul_self, ← sum_add_distrib, sum_range_succ', sum_range_succ _ 31, h63]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.testBit_succ]
    split_ifs
    · exact hC.2 i (mem_range.mp hi)
    · simp
  · split_ifs with h1 h2 h2
    · cases h2
    · rw [hC.1]; linear_combination (two0 (K := K))
    · cases h2
    · simp
theorem om_inj : ∀ n ≤ 32, ∀ x < 2 ^ n, ∀ y < 2 ^ n, om cb x = om cb y → x = y
  | 0, _, x, hx, y, hy, _ => by omega
  | n + 1, hn, x, hx, y, hy, h => by
      have p : 2 ^ (n + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hn
      have e : x / 2 = y / 2 := om_inj n (by omega) _ (by rw [pow_succ] at hx; omega) _
        (by rw [pow_succ] at hy; omega) (by rw [← om_shift hC (hx.trans_le p), ← om_shift hC (hy.trans_le p), h])
      simp only [om] at h
      rw [sum_range_succ', sum_range_succ' _ 31] at h
      simp only [Nat.testBit_succ, e, add_right_inj, hC.1, Nat.testBit_zero, decide_eq_true_eq] at h
      split_ifs at h
      · omega
      · exact absurd h one_ne_zero
      · exact absurd h.symm one_ne_zero
      · omega
theorem om_pow {x : ℕ} (hx : x < 2 ^ 32) : ∀ j, om cb x ^ 2 ^ 2 ^ j = om cb x + om cb (x / 2 ^ 2 ^ j) := by
  intro j; induction j generalizing x with
  | zero => simp only [pow_zero, pow_one, ← om_shift hC hx]; linear_combination -om cb x * two0 (K := K)
  | succ j ih =>
    rw [pow_succ 2 j, mul_two, pow_add, pow_mul, ih hx, add_pow_char_pow, ih hx, ih ((Nat.div_le_self _ _).trans_lt hx), Nat.div_div_eq_div_mul]
    linear_combination om cb (x / 2 ^ 2 ^ j) * two0 (K := K)
theorem om_fix {x : ℕ} (hx : x < 2 ^ 32) : om cb x ^ 2 ^ 32 = om cb x := by
  have := om_pow hC hx 5
  rw [show 2 ^ 5 = 32 by norm_num, Nat.div_eq_of_lt hx] at this; simpa [om] using this
theorem rs_fix (n k nv x I) : (rs cb n k nv).gen x I ^ 2 ^ 32 = (rs cb n k nv).gen x I := by
  simp only [rs]; split_ifs with h
  · rw [← prod_pow]; exact prod_congr rfl fun b _ => by split_ifs; exacts [om_fix hC ((Nat.div_le_self _ _).trans_lt h), one_pow _]
  · exact zero_pow (by positivity)
open Polynomial in
theorem sP (b : ℕ) : ∃ q : K[X], q.Monic ∧ q.natDegree = 2 ^ b ∧ (∀ x < 2 ^ 32, q.eval (om cb x) = om cb (x / 2 ^ b)) ∧ derivative q = 1 := by
  induction b with
  | zero => exact ⟨X, monic_X, by simp, fun z => by simp, by simp⟩
  | succ b ih =>
    obtain ⟨q, m, d, e, f⟩ := ih
    have d2 : (q * q).natDegree = 2 ^ (b + 1) := by rw [m.natDegree_mul m, d]; ring
    have lt : q.natDegree < (q * q).natDegree := by rw [d2, d]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    refine ⟨q * q + q, (m.mul m).add_of_left (degree_lt_degree lt), by rw [natDegree_add_eq_left_of_natDegree_lt lt, d2], fun x hx => ?_, ?_⟩
    · rw [eval_add, eval_mul, e x hx, om_shift hC ((Nat.div_le_self _ _).trans_lt hx), Nat.div_div_eq_div_mul, pow_succ]
    · simp [f, CharTwo.add_self_eq_zero]
open Polynomial in
theorem tenP (p m : ℕ) : ∃ q : K[X], q.Monic ∧ q.natDegree = p % 2 ^ m ∧ ∀ x < 2 ^ 32, q.eval (om cb x) = ∏ b ∈ range m, if p.testBit b then om cb (x / 2 ^ b) else 1 := by
  induction m with
  | zero => exact ⟨1, monic_one, by simp [Nat.mod_one], fun z => by simp⟩
  | succ m ih =>
    obtain ⟨q, mo, d, e⟩ := ih
    obtain ⟨s, ms, ds, es, -⟩ := sP hC m
    rw [Nat.mod_pow_succ]
    by_cases h : p.testBit m
    · have h' : p / 2 ^ m % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      exact ⟨q * s, mo.mul ms, by rw [mo.natDegree_mul ms, d, ds, h', mul_one], fun z hz => by rw [eval_mul, e z hz, es z hz, prod_range_succ, if_pos h]⟩
    · have h' : p / 2 ^ m % 2 = 0 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      exact ⟨q, mo, by rw [d, h']; simp, fun z hz => by rw [e z hz, prod_range_succ, if_neg h, mul_one]⟩
open Polynomial in
/-- codewords are values of polynomials of degree < k, nonzero for a nonzero message -/
theorem rs_poly {n k nv} (hk : k ≤ 2 ^ nv) (g : ℕ → K) : ∃ P : K[X], P.natDegree ≤ k - 1 ∧ (∀ x < 2 ^ 32, P.eval (om cb x) = (rs cb n k nv).enc x g) ∧
    ((∃ I < k, g I ≠ 0) → P ≠ 0) := by
  choose q mo d e using fun p => tenP hC p nv
  have d' : ∀ p < k, (q p).natDegree = p := fun p h => by rw [d, Nat.mod_eq_of_lt (h.trans_le hk)]
  refine ⟨∑ p ∈ range k, C (g p) * q p, natDegree_sum_le_of_forall_le _ _ fun p h => (natDegree_C_mul_le _ _).trans
    (by have := mem_range.mp h; rw [d' p this]; omega), fun x hx => by simp only [eval_finsetSum, eval_mul, eval_C, e _ x hx, Code.enc, rs, if_pos hx], fun ⟨I, hI, n⟩ h0 => ?_⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image ((range k).filter fun p => g p ≠ 0) id ⟨I, by simp [hI, n]⟩
  have := congrArg (fun r => coeff r i) h0
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at this
  have ik := mem_range.mp (mem_filter.mp hi).1
  have lc := (mo i).coeff_natDegree; rw [d' i ik] at lc
  rw [sum_eq_single i, lc, mul_one] at this
  · exact (mem_filter.mp hi).2 this
  · intro p hp ne
    by_cases h0 : g p = 0
    · rw [h0, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [d' p (mem_range.mp hp)]; exact lt_of_le_of_ne (hm p (mem_filter.mpr ⟨hp, h0⟩)) ne), mul_zero]
  · simp [ik]
theorem rs_dist {n k nv} (hn : n ≤ 2 ^ 32) (hk : k ≤ 2 ^ nv) : (rs cb n k nv).Dist := fun g h => by
  obtain ⟨P, d, e, z⟩ := rs_poly hC (n := n) hk g
  have : #{x : Fin n | (rs cb n k nv).enc x g = 0} ≤ #P.roots.toFinset := card_le_card_of_injOn (fun x => om cb x)
    (fun x m => by simpa [z h, e x (x.2.trans_le hn)] using m) fun x _ y _ e => Fin.ext (om_inj hC 32 le_rfl _ (x.2.trans_le hn) _ (y.2.trans_le hn) e)
  have := (this.trans (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' P).trans d)
  obtain ⟨I, hI, -⟩ := h
  exact lt_of_le_of_lt this (Nat.sub_one_lt (by show k ≠ 0; have : I < k := hI; omega))
open Polynomial in
/-- the Lagrange normaliser is 1, and the product of all z - om e is the subspace polynomial -/
theorem lag_norm (RV TH) {m d} (hm : m ≤ 32) (hd : d < 2 ^ m) : (LC.mk (om cb) RV TH).lag m (om cb d) d = 1 := by
  obtain ⟨q, mo, dg, e, f⟩ := sP hC m
  have p : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hm
  have : q = Lagrange.nodal (range (2 ^ m)) (om cb) := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (range (2 ^ m)) (v := om cb) (fun x a y b => om_inj hC m hm x (by simpa using a) y (by simpa using b)) ?_ fun x hx => ?_
    · have := degree_sub_lt (p := q) (q := Lagrange.nodal (range (2 ^ m)) (om cb)) (by rw [Lagrange.degree_nodal, degree_eq_natDegree mo.ne_zero, dg, card_range])
        mo.ne_zero (by rw [mo, Lagrange.nodal_monic])
      rw [card_range]; rwa [degree_eq_natDegree mo.ne_zero, dg] at this
    · rw [Lagrange.eval_nodal_at_node hx, e x ((mem_range.mp hx).trans_le p), Nat.div_eq_of_lt (mem_range.mp hx)]; simp [om]
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := om cb) (mem_range.mpr hd)
  rw [← this, f, eval_one, Lagrange.eval_nodal] at h
  exact h.symm
end RS
section FixedVals
theorem pr_pi {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] (E : ι → C → Prop) : (pr fun η : ι → C => ∀ i, E i (η i)) = ∏ i, pr (E i) := by
  unfold pr
  rw [prod_div_distrib, prod_const, Fintype.card_fun, ← Nat.cast_prod, ← Fintype.card_piFinset]; push_cast; congr; ext; simp
theorem pr_drop {C : Type} [Fintype C] {n δ} (h0 : 0 ≤ δ) {p : List C → Prop} (h : (pr fun c : Fin n → C => p (List.ofFn c)) ≤ δ) :
    ∀ j, (pr fun c : Fin (n + j) → C => p ((List.ofFn c).drop j)) ≤ δ
  | 0 => h
  | j + 1 => by
    rw [← pr_equiv (Fin.consEquiv fun _ : Fin (n + j + 1) => C)]
    exact pr_prod h0 fun x => by simpa [Fin.consEquiv, List.ofFn_succ] using pr_drop h0 h j
theorem sup_nz {h k nv} (hk : k ≤ 2 ^ nv) {f : ℕ → K} (s : Sup (2 ^ h * k) f) (n : f ≠ 0) : ∃ i < 2 ^ (h + nv), f i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp n
  exact ⟨i, lt_of_lt_of_le (by by_contra x; exact hi (s i (not_lt.mp x))) (by rw [pow_add]; gcongr), hi⟩
/-- uniform pins -/
def etaU (np m : ℕ) (η : Fin np → Fin m → K) (p : ℕ) : List K := if h : p < np then List.ofFn (η ⟨p, h⟩) else []
theorem kill_U {np R nv k h} (hk : k ≤ 2 ^ nv) (hh : h < R) {f : ℕ → K} (s : Sup (2 ^ h * k) f) (n : f ≠ 0) :
    (pr fun η => ∀ p < np, mle ((etaU np (R + nv) η p).drop (R - h)) f = 0) ≤ ((R - 1 + nv : ℕ) / Fintype.card K) ^ np := by
  obtain ⟨j, rfl⟩ : ∃ j, R = h + j := ⟨R - h, by omega⟩
  rw [Nat.add_sub_cancel_left, add_right_comm h j nv]
  refine (pr_mono (q := fun η => ∀ p, mle ((List.ofFn (η p)).drop j) f = 0) fun η e p => by simpa [etaU] using e p p.2).trans ?_
  rw [pr_pi (fun _ c => mle ((List.ofFn c).drop j) f = 0), prod_const, card_fin]
  refine pow_le_pow_left₀ (pr_nonneg _) (pr_drop (by positivity) (p := fun l => mle l f = 0) ?_ j) _
  refine le_trans (by simpa [mle] using folds_nz (h + nv) 1 (f := f) (by simpa using sup_nz hk s n)) (?_ : ((h + nv : ℕ) : ℝ) / Fintype.card K ≤ _)
  gcongr; omega
/-- coded pins: two column coordinates are fixed to (w p, w p ^ 2 + w p) -/
def etaC (np a b : ℕ) (w : ℕ → K) (η : Fin np → (Fin a → K) × (Fin b → K)) (p : ℕ) : List K :=
  if h : p < np then List.ofFn (η ⟨p, h⟩).1 ++ [w p, w p * w p + w p] ++ List.ofFn (η ⟨p, h⟩).2 else []
theorem kill_C {np R a b k h} {w : ℕ → K} (hw : Set.InjOn w (range np)) (hk : k ≤ 2 ^ (a + 2 + b)) (hh : h < R) (hq : R - 1 + (a + 2 + b) ≤ Fintype.card K)
    {f : ℕ → K} (s : Sup (2 ^ h * k) f) (n : f ≠ 0) :
    (pr fun η => ∀ p < np, mle ((etaC np (R + a) b w η p).drop (R - h)) f = 0) ≤ ((R - 1 + (a + 2 + b) : ℕ) / Fintype.card K) ^ (np - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, R = h + j := ⟨R - h, by omega⟩
  rw [Nat.add_sub_cancel_left, add_right_comm h j a]
  obtain ⟨i, hi, n⟩ := sup_nz hk s n
  let G := fun (w : K) e y => folds [w, w * w + w] (fun t => f (e + 2 ^ (h + a) * t)) y
  have q0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have key : ∀ (w : K) (A B : List K), A.length = h + a → mle (A ++ [w, w * w + w] ++ B) f =
      ∑ y ∈ range (2 ^ B.length), eqT B y * ∑ e ∈ range (2 ^ A.length), eqT A e * G w e y := fun w A B l => by
    rw [mle, folds_append, folds_append, folds_eq B]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [← folds_sum, mul_zero, add_zero]; congr; funext t; rw [folds_eq, l]
  set e0 := i % 2 ^ (h + a)
  set y0 := i / 2 ^ (h + a) / 4
  have b3 : #{p : Fin np | G (w p) e0 y0 = 0} ≤ 3 := by
    let g := fun t => f (e0 + 2 ^ (h + a) * (4 * y0 + t))
    have := pow_pr 3 (fun t => [g 0, g 1 + g 2, g 1 + g 3, g 0 + g 1 + g 2 + g 3].getD t 0) (by
      by_contra z; push Not at z
      have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num); have z3 := z 3 (by norm_num)
      simp only [List.getD_cons_succ, List.getD_cons_zero] at z0 z1 z2 z3
      have g3 : g 3 = 0 := by linear_combination z3 - z0 - z1
      have g1 : g 1 = 0 := by linear_combination z2 - g3
      have g2 : g 2 = 0 := by linear_combination z1 - g1
      have : g (i / 2 ^ (h + a) % 4) = 0 := by have := Nat.mod_lt (i / 2 ^ (h + a)) (show 0 < 4 by norm_num); interval_cases i / 2 ^ (h + a) % 4 <;> assumption
      exact n (by simpa only [g, e0, y0, Nat.div_add_mod, Nat.mod_add_div] using this))
    rw [pr, div_le_div_iff_of_pos_right q0, Nat.cast_le] at this
    refine le_trans (card_le_card_of_injOn (fun p => w p) (fun p m => ?_) fun x _ y _ e => Fin.ext (hw (by simp) (by simp) e)) this
    replace m := (mem_filter.mp m).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, G, folds_cons, folds_nil, fold, sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero] at m ⊢
    rw [show 2 * (2 * y0 + 1) + 1 = 4 * y0 + 3 by ring, show 2 * (2 * y0 + 1) = 4 * y0 + 2 by ring, show 2 * (2 * y0) + 1 = 4 * y0 + 1 by ring,
      show 2 * (2 * y0) = 4 * y0 + 0 by ring] at m
    linear_combination m + (w p * g 0 + w p ^ 2 * g 1 + w p ^ 3 * (g 1 + g 2)) * two0 (K := K)
  refine (pr_mono (q := fun η => ∀ p : Fin np, mle ((List.ofFn (η p).1).drop j ++ [w p, w p * w p + w p] ++ List.ofFn (η p).2) f = 0) fun η e p => by
    have := e p p.2
    rwa [etaC, dif_pos p.2, List.append_assoc, List.drop_append_of_le_length (by simp), ← List.append_assoc] at this).trans ?_
  rw [pr_pi (fun (p : Fin np) (c : (Fin (h + a + j) → K) × (Fin b → K)) => mle ((List.ofFn c.1).drop j ++ [w p, w p * w p + w p] ++ List.ofFn c.2) f = 0)]
  refine (prod_le_prod₀ (fun _ _ => pr_nonneg _) (g := fun p : Fin np => if G (w p) e0 y0 = 0 then (1 : ℝ) else (h + j - 1 + (a + 2 + b) : ℕ) / Fintype.card K) fun p _ => ?_).trans ?_
  · split_ifs with z
    · exact pr_le_one _
    refine (pr_prod2 (δ := b / Fintype.card K) (by positivity) fun c x => ?_).trans ((add_le_add (pr_drop (by positivity)
      (p := fun A => ∑ e ∈ range (2 ^ (h + a)), eqT A e * G (w p) e y0 = 0) (eq_nz ⟨e0, Nat.mod_lt _ (by positivity), z⟩) j) le_rfl).trans ?_)
    · refine (pr_mono fun B e => ?_).trans (eq_nz (f := fun y => ∑ e ∈ range (2 ^ (h + a)), eqT ((List.ofFn c).drop j) e * G (w p) e y) ⟨y0, ?_, x⟩)
      · rw [key _ _ _ (by simp)] at e; simpa using e
      · show _ / _ / _ < _; rw [Nat.div_div_eq_div_mul]; apply Nat.div_lt_of_lt_mul; convert hi using 1; ring
    · rw [← add_div, ← Nat.cast_add]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) q0.le
  · rw [prod_ite, prod_const_one, one_mul, prod_const]
    refine pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hq) q0.le) ?_
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin np))) (fun p => G (w p) e0 y0 = 0)
    rw [card_fin] at this; omega
end FixedVals
section Queries
/-- independent positions, each value of density at most μ -/
theorem q_indep {Wd : Type} [Fintype Wd] {n t a : ℕ} {μ : ℝ} (h0 : 0 ≤ μ) (pos : Wd → Fin n) (h : ∀ x, (pr fun w => pos w = x) ≤ μ) (I : Finset (Fin n)) (hI : #I < a) :
    (pr fun w : Fin t → Wd => ∀ j, pos (w j) ∈ I) ≤ ((a - 1 : ℕ) * μ) ^ t := by
  rw [pr_pi (fun _ w => pos w ∈ I), prod_const, card_fin]
  refine pow_le_pow_left₀ (pr_nonneg _) (le_trans (pr_mono fun w m => ?_) ((markov_card I (fun w x => pos w = x) one_pos fun x _ => h x).trans ?_)) _
  · exact Nat.one_le_cast.mpr (card_pos.mpr ⟨pos w, by simpa using m⟩)
  · rw [div_one]; gcongr; omega
theorem pr_mod {N n : ℕ} (hn : 0 < n) (hN : 0 < N) (x : ℕ) : (pr fun w : Fin N => w.1 % n = x) ≤ 1 / n + 1 / N := by
  have : #{w : Fin N | w.1 % n = x} ≤ #(range (N / n + 1)) := card_le_card_of_injOn (fun w => w.1 / n)
    (fun w _ => by simpa using Nat.div_le_div_right w.2.le) fun a ha b hb e => Fin.ext (by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb e; rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, ha, hb, e])
  refine (pr_card (Nat.cast_le.mpr this)).trans ?_
  have : ((N / n : ℕ) : ℝ) ≤ N / n := Nat.cast_div_le
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [card_range, Fintype.card_fin, div_le_iff₀ N0]; push_cast
  rw [add_mul, one_div_mul_cancel N0.ne', one_div_mul_eq_div]; linarith
/-- strata in groups: group g has m g strata of s g points each, together all n positions at most once -/
theorem q_strata {G : Type} [Fintype G] [DecidableEq G] {n a : ℕ} (ha : 1 < a) (m s : G → ℕ) (e : ∀ g, m g * s g = n) (hn : 0 < n) (pos : ∀ g, Fin (m g) × Fin (s g) → Fin n)
    (inj : ∀ g, Function.Injective (pos g)) (I : Finset (Fin n)) (hI : #I < a) :
    (pr fun w : ∀ g, Fin (m g) → Fin (s g) => ∀ g j, pos g (j, w g j) ∈ I) ≤ ((a - 1 : ℕ) / n) ^ ∑ g, m g := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : ({w : ∀ g, Fin (m g) → Fin (s g) | ∀ g j, pos g (j, w g j) ∈ I} : Finset _) = Fintype.piFinset fun g => {v | ∀ j, (j, v j) ∈ ({x | pos g x ∈ I} : Finset _)} := by
    ext; simp
  refine (pr_card (a := ∏ g, (((a - 1 : ℕ) / n) ^ m g * Fintype.card (Fin (m g) → Fin (s g)))) (by
    rw [this, Fintype.card_piFinset, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun g _ => ?_
    have : Nonempty (Fin (s g)) := ⟨⟨0, Nat.pos_of_ne_zero fun z => by have := e g; rw [z] at this; omega⟩⟩
    have := LeafProofGame.stratified_count {x | pos g x ∈ I} ((a - 1 : ℕ) / n) (div_pos (by exact_mod_cast Nat.sub_pos_of_lt ha) n0) (by
      rw [Fintype.card_fin, Fintype.card_fin, ← Nat.cast_mul, e, div_mul_cancel₀ _ n0.ne']
      exact Nat.cast_le.mpr ((card_le_card_of_injOn (pos g) (fun x m => by simpa using m) (inj g).injOn).trans (by omega)))
    rw [Fintype.card_fin] at this; convert this)).trans ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Fintype.card_pi]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) le_rfl
end Queries
/-- a cell that splits into a test word, the challenge and a rest: the challenge is drawn when the test passes, with γ * δ ≤ ε -/
theorem draw_split {Cell Tw C Rs : Type} [Fintype Cell] [Fintype Tw] [Fintype C] [Fintype Rs] (e : Cell ≃ (Tw × C) × Rs) (test : Tw → Prop) {γ δ ε : ℝ}
    (ht : pr test ≤ γ) (h0 : 0 ≤ δ) (h : γ * δ ≤ ε) : Draw ε δ fun y => if test (e y).1.1 then some (e y).1.2 else none := fun p hp => by
  have g0 := (pr_nonneg _).trans ht
  refine (pr_mono (q := fun y => test (e y).1.1 ∧ p (e y).1.2) fun y ⟨c, a, b⟩ => by dsimp only at a; split_ifs at a with t; cases a; exact ⟨t, b⟩).trans ?_
  rw [pr_equiv e fun z => test z.1.1 ∧ p z.1.2, pr_swap]
  refine pr_prod ((mul_nonneg g0 h0).trans h) fun _ => le_trans (le_of_eq ?_) ((mul_le_mul ht hp (pr_nonneg _) g0).trans h)
  unfold pr; rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← card_product, ← Fintype.card_prod]; congr; ext; simp
#print axioms rs_dist
#print axioms kill_C
#print axioms q_strata
end TowerProofs
