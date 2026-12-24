import TowerProofs.NlTerms
import TowerProofs.XorGraphCheck
/-! Cx.HD from the check on the XOR graphs. -/
open Finset
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open CellTableRel BlockPlanes NL
theorem steps_ok (z U) : ∀ n, (steps z U n).2 = st z U n ∧ (steps z U n).1.size = n ∧ ∀ g < n, ∀ d, (steps z U n).1.getD g d = stp z U g (st z U g)
  | 0 => ⟨rfl, rfl, nofun⟩
  | n + 1 => by
    obtain ⟨a, b, c⟩ := steps_ok z U n
    refine ⟨by rw [steps, st, a], by simp [steps, b], fun g l d => ?_⟩
    rw [steps, Array.getD_eq_getD_getElem?, Array.getElem?_push, b, a]; split
    · next e => rw [e]; rfl
    · rw [← Array.getD_eq_getD_getElem?]; exact c g (by omega) d
theorem tabF_eq (z U l p) : tabF z U (steps z U 56) l p = tab z U l p := by
  simp only [tabF, tab, (steps_ok z U 56).1]; split
  · rw [(steps_ok z U 56).2.2 _ (by omega)]
  · rfl
theorem tab_cg {z z' U U' l} (hl : l < 4) (a : ∀ j < 200, ∀ i, BlockPlanes.bt z j i = BlockPlanes.bt z' j i) (b : ∀ q < 3584, U l q = U' l q) (p k) : (tab z U l p).k k = (tab z' U' l p).k k := by
  have o := tab3 (z := fun _ => 0) (z' := fun _ => 0) (z'' := fun _ => 0) (U := fun _ _ => false) (U' := fun _ _ => false) (U'' := fun _ _ => false) (fun _ _ _ => by simp [BlockPlanes.bt]) (fun _ _ => rfl) hl p k
  rw [tab3 (z := z') (z' := fun _ => 0) (U := U') (U' := fun _ _ => false) (fun j h i => by rw [a j (by omega)]; simp [BlockPlanes.bt]) (fun q h => by simp [b q h]) hl, o]; simp
theorem toK_xor (a b : Bool) : (toK (a ^^ b) : Q) = toK a + toK b := toK_add a b
theorem dot_s4 (f : ℕ → Q) : ∑ x ∈ range 4096, f x = ∑ p ∈ range 4096, f (s4 p) :=
  sum_nbij' s4 s4 (fun x m => mem_range.2 (s4_inv x (mem_range.1 m)).1) (fun x m => mem_range.2 (s4_inv x (mem_range.1 m)).1) (fun x m => (s4_inv x (mem_range.1 m)).2) (fun x m => (s4_inv x (mem_range.1 m)).2)
    fun x m => by rw [(s4_inv x (mem_range.1 m)).2]
theorem sum_mul_range (f : ℕ → Q) (b) : ∀ a, ∑ p ∈ range (a * b), f p = ∑ h ∈ range a, ∑ i ∈ range b, f (h * b + i)
  | 0 => by simp
  | a + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_mul_range f b a]
theorem lsum (f : ℕ → Q) (n) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {s : NL} {M : ℕ → ℕ → ℕ}
theorem g_tn (b : LV) : ∀ (a : LV) i j, j < b.length → C.D (g (tn a b) (i * b.length + j)) = C.D (g a i) * C.D (g b j)
  | [], _, _, _ => by simp [tn, g]
  | x :: a, 0, j, h => by simp [tn, g, List.getElem?_append_left, h]
  | x :: a, i + 1, j, h => by
    rw [show g (x :: a) (i + 1) = g a i from rfl, ← g_tn b a i j h, tn, List.flatMap_cons, g, List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega)]
    congr 2; simp [Nat.succ_mul]; omega
theorem ipk_sum : ∀ (a b : LV), C.D (ipk a b) = ∑ i ∈ range a.length, C.D (g a i) * C.D (g b i)
  | [], _ => rfl
  | _ :: _, [] => by simp [ipk, g]
  | x :: a, y :: b => by have := ipk_sum a b; rw [List.length_cons, sum_range_succ', add_comm]; simp only [ipk, den_sm] at this ⊢; rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, this, den_mul]; rfl
variable (C) in
def Ph (m : ℕ → Q) (n : ℕ) (w : Array LV) : Q := ∑ i ∈ range n, C.D (sm (w.getD i [])) * m i
theorem Ph_fold {α m n} (P : α → Prop) [DecidablePred P] (c : α → ℕ) (z : α → Tm) : ∀ (l : List α) (w : Array LV), (∀ x ∈ l, P x → c x < n) → n ≤ w.size →
    (l.foldl (fun w x => if P x then w.modify (c x) (z x :: ·) else w) w).size = w.size ∧ C.Ph m n (l.foldl (fun w x => if P x then w.modify (c x) (z x :: ·) else w) w) = C.Ph m n w + (l.map fun x => if P x then C.D (z x) * m (c x) else 0).sum
  | [], _, _, _ => ⟨rfl, (add_zero _).symm⟩
  | x :: l, w, h, e => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons]; have h' := fun y u => h y (.tail _ u); split
    · next p =>
      have := Ph_fold (m := m) P c z l (w.modify (c x) (z x :: ·)) h' (by simpa using e); have q := h x (.head _) p
      refine ⟨this.1.trans (by simp), this.2.trans ?_⟩
      rw [← add_assoc, Ph, Ph, show C.D (z x) * m (c x) = ∑ i ∈ range n, if i = c x then C.D (z x) * m i else 0 by simp [q], ← sum_add_distrib]
      refine congrArg (· + _) (sum_congr rfl fun i u => ?_)
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, eq_comm (a := i)]; split
      · rw [Array.getElem?_eq_getElem (by have := mem_range.1 u; omega)]; simp [add_mul, add_comm]
      · exact (add_zero _).symm
    · rw [zero_add]; exact Ph_fold P c z l w h' e
theorem pull_ok (d : s.dagOk M = true) {l} (hl : l < 4) {w : Array Tm} {hi lo κ E c1} (hw : w.size = 10496) (I : C.In hi lo κ E c1) : (s.pull l w hi lo).size = 10496 ∧ ∀ v < 10496,
    C.D ((s.pull l w hi lo).getD v 0) = (if 4096 ≤ v then C.D (w.getD v 0) else 0) + ∑ k ∈ range 3, κ k * ∑ p ∈ range 4096, E (s4 p) * toK ((s.am M l k p).testBit v) := by
  simp only [dagOk, Bool.and_eq_true, List.all_eq_true, NL.R, List.mem_range, decide_eq_true_eq] at d
  obtain ⟨d1, d2, d3⟩ := d.1 l hl
  have nb : ∀ v c, (toK ((nm M l c).testBit v) : Q) = if 0 < c then toK ((M l (c - 1)).testBit v) else 0 := fun v c => by unfold nm; split <;> simp [toK]
  have bk : ∀ v n (u : Array LV), n ≤ (s.nd l).size → 10496 + n ≤ u.size → let r := (List.range n).foldr (fun i w => ((s.nd l).getD i []).foldl (fun x c => if 0 < c then x.modify (c - 1) (sm (w.getD (10496 + i) []) :: ·) else x) w) u
      r.size = u.size ∧ C.Ph (fun i => toK ((M l i).testBit v)) 10496 r = C.Ph (fun i => toK ((M l i).testBit v)) (10496 + n) u := fun v n => by
    induction n with
    | zero => exact fun _ _ _ => ⟨rfl, rfl⟩
    | succ n ih =>
      intro u a b; simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have f := Ph_fold (C := C) (m := fun i => toK ((M l i).testBit v)) (n := 10496 + n) (0 < ·) (· - 1) (fun _ => sm (u.getD (10496 + n) [])) ((s.nd l).getD n []) u (fun c m p => by have := (d2 n a).1 c m; omega) (by omega)
      have := ih _ (by omega) (f.1 ▸ (by omega : 10496 + n ≤ u.size))
      refine ⟨this.1.trans f.1, this.2.trans (f.2.trans ?_)⟩
      rw [← Nat.add_assoc, Ph, Ph, sum_range_succ, (d2 n a).2]; refine congrArg (_ + ·) ?_; generalize (s.nd l).getD n [] = t
      induction t with
      | nil => simp [toK]
      | cons c t i => rw [List.map_cons, List.sum_cons, i, List.foldr_cons, Nat.testBit_xor, toK_xor, mul_add, nb, mul_ite, mul_zero]
  have one : ∀ v < 10496, ∀ u, C.Ph (fun i => toK ((M l i).testBit v)) 10496 u = C.D (sm (u.getD v [])) := fun v h u =>
    (sum_eq_single v (fun i m e => by beta_reduce; rw [d1 i (mem_range.1 m), Nat.testBit_two_pow, decide_eq_false e]; exact mul_zero _) fun n => absurd (mem_range.2 h) n).trans (by beta_reduce; rw [d1 v h, Nat.testBit_two_pow_self]; exact mul_one _)
  unfold pull; simp only []
  generalize hw0 : (Array.replicate 4096 [] ++ (w.extract 4096 10496).map ([·]) ++ (s.nd l).map fun _ => [] : Array LV) = w0
  generalize hz : (fun k p => (((lo.take 4).toArray.map fun z => (tn hi z).toArray).getD (if k < 4 then k else 2) #[]).getD p 0) = Z
  have hZ := fun k p => congrFun (congrFun hz k) p; simp only [hZ]
  have s0 : w0.size = 10496 + (s.nd l).size := by rw [← hw0]; simp [hw]; omega
  have fw : ∀ v (ks : List ℕ) (u : Array LV), (∀ k ∈ ks, k < 5) → u.size = w0.size → let r := ks.foldl (fun w k => (NL.R 4096).foldl (fun w p => if 0 < s.dg l k p ∧ (k ≠ 3 ∨ l = 0) then w.modify (s.dg l k p - 1) (Z k p :: ·) else w) w) u
      r.size = w0.size ∧ C.Ph (fun i => toK ((M l i).testBit v)) w0.size r = C.Ph (fun i => toK ((M l i).testBit v)) w0.size u +
        (ks.map fun k => ∑ p ∈ range 4096, if 0 < s.dg l k p ∧ (k ≠ 3 ∨ l = 0) then C.D (Z k p) * toK ((M l (s.dg l k p - 1)).testBit v) else 0).sum := fun v ks => by
    induction ks with
    | nil => exact fun _ _ e => ⟨e, (add_zero _).symm⟩
    | cons k ks ih =>
      intro u a e
      have f := Ph_fold (C := C) (m := fun i => toK ((M l i).testBit v)) (n := w0.size) (fun p => 0 < s.dg l k p ∧ (k ≠ 3 ∨ l = 0)) (s.dg l k · - 1) (Z k) (NL.R 4096) u
        (fun p m q => by have := d3 k (a k (.head _)) p (List.mem_range.1 m); omega) e.ge
      have := ih _ (fun j m => a j (.tail _ m)) (f.1.trans e)
      exact ⟨this.1, by rw [List.foldl_cons, this.2, f.2, List.map_cons, List.sum_cons, add_assoc, NL.R, lsum]⟩
  have fw := fun v => fw v (NL.R 5) w0 (fun k m => List.mem_range.1 m) rfl
  have bk := fun v => bk v _ _ le_rfl ((fw v).1.trans s0).ge
  simp only [NL.R] at fw bk ⊢
  have sz := (bk 0).1.trans ((fw 0).1.trans s0)
  refine ⟨by rw [Array.size_map, Array.size_extract, sz]; omega, fun v h => ?_⟩
  have := (one v h _).symm.trans ((bk v).2.trans (s0 ▸ (fw v).2))
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_extract, if_pos (by rw [sz]; omega), Nat.zero_add, show (0 : Tm) = sm [] from rfl, Option.getD_map, ← Array.getD_eq_getD_getElem?, this]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Ph, sum_range_add, ← Ph, one v h, sum_eq_zero fun i m => ?_, add_zero] <;> rw [← hw0]
    · split
      · simp [Array.getElem?_append, hw, h, show ¬ v < 4096 by omega, show v - 4096 < 6400 by omega, show 4096 + (v - 4096) = v by omega]
      · simp [Array.getElem?_append, hw, h, show v < 4096 by omega]
    · simp [Array.getElem?_append, hw, mem_range.1 m, show ¬ 10496 + i < 4096 by omega, show ¬ 10496 + i - 4096 < 6400 by omega, show 10496 + i - 4096 - 6400 = i by omega]
  · have zz : ∀ k < 4, ∀ p ∈ range 4096, C.D ((((lo.take 4).toArray.map fun z => (tn hi z).toArray).getD k #[]).getD p 0) = [κ 0, κ 1, κ 2, κ 0 + κ 1 + κ 2, c1].getD k 0 * E (s4 p) := fun k a p m => by
      obtain ⟨-, u, t⟩ := I.2 k (by omega); have := I.1
      refine Eq.trans ?_ (t p (mem_range.1 m)); rw [← g_tn _ _ _ _ (by omega), u, Nat.div_add_mod']; simp [g, a, show k < lo.length by omega]
    simp only [NL.R, lsum, mul_sum]; rw [sum_comm, sum_comm (s := range 3)]
    refine sum_congr rfl fun p m => ?_
    simp only [sum_range_succ, sum_range_zero, ← hZ, am, Nat.testBit_xor, toK_xor, Nat.reduceLT, if_true, lt_irrefl, if_false, zz _ (by omega : 0 < 4) p m, zz _ (by omega : 1 < 4) p m, zz _ (by omega : 2 < 4) p m, zz _ (by omega : 3 < 4) p m,
      List.getD_cons_zero, List.getD_cons_succ, apply_ite (fun x : ℕ => (toK (x.testBit v) : Q)), nb, Nat.zero_testBit, show (toK false : Q) = 0 from rfl]
    by_cases l = 0 <;> simp [*] <;> split_ifs <;> ring
theorem amA_get {l k p} (a : l < 4) (b : k < 3) (c : p < 4096) : (s.amA M).getD (12288 * l + 4096 * k + p) 0 = s.am M l k p := by
  rw [amA, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos (by omega)]; simp only [Option.map_some, Option.getD_some]; congr 1 <;> omega
theorem grp_sum {α} [DecidableEq α] (A : α → Q) (t : ℕ → Tm) {K : List α} (n : K.Nodup) : ∀ L : List (α × ℕ), (∀ x ∈ L, x.1 ∉ K → A x.1 = 0) →
    (K.map fun k => A k * C.D (sm (L.filterMap fun x => if x.1 = k then some (t x.2) else none))).sum = (L.map fun x => A x.1 * C.D (t x.2)).sum
  | [], _ => by simp
  | x :: L, h => by
    rw [List.map_cons, List.sum_cons, ← grp_sum A t n L fun y m => h y (.tail _ m), show A x.1 * C.D (t x.2) = (K.map fun k => if x.1 = k then A k * C.D (t x.2) else 0).sum by
      rw [← List.sum_toFinset _ n, sum_ite_eq]; split; rfl; next c => rw [h x (.head _) (by simpa using c), zero_mul], ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun k _ => ?_)
    rw [List.filterMap_cons]; by_cases e : x.1 = k <;> simp [e, mul_add]
theorem hd_of (d : s.dagOk M = true) (a : ∀ j < 78, ∀ b < 64, unitW (s.amA M) j b = true) (u : ∀ q < 4096, s.unitU (s.amA M) q = true) : C.HD s := by
  refine ⟨fun l hl w hi lo κ E c1 hw I => ⟨(pull_ok d hl hw I).1, fun j hj b hb => ?_⟩, fun l hl w hi lo κ E c1 hp lp P hw I T => ?_⟩
  · rw [(pull_ok d hl hw I).2 _ (by omega), if_pos (by omega)]
    refine congrArg (_ + ·) (sum_congr rfl fun k m => congrArg (κ k * ·) ?_)
    rw [TowerProofs.dot, dot_s4 fun x => E x * toK (φ l k x _)]
    refine sum_congr rfl fun p n => ?_
    have := a j hj b hb; simp only [unitW, List.all_eq_true, NL.R, List.mem_range, decide_eq_true_eq, tabF_eq] at this
    rw [← amA_get hl (mem_range.1 m) (mem_range.1 n), this l hl p (mem_range.1 n) k (mem_range.1 m), φ, (s4_inv p (mem_range.1 n)).2]
    exact congrArg (fun x => E (s4 p) * toK x) (tab_cg hl (fun i h c => by simp [BlockPlanes.bt, h, zOf]; rfl) (fun _ _ => rfl) p k)
  · have pk := pull_ok d (show l + 1 < 4 by omega) hw I
    simp only [dagOk, Bool.and_eq_true, List.all_eq_true, NL.R, List.mem_range, decide_eq_true_eq, beq_iff_eq] at d
    obtain ⟨nd, ck⟩ := d.2 l hl
    generalize s.pull (l + 1) w hi lo = r at pk
    have ho : ∀ h, (s.ky l h).1 = 3 ∨ (s.ky l h).1 = 4 := fun h => by simp only [ky]; split <;> simp
    have hs : ∀ h (f : ℕ → Q), ((s.ky l h).2.map f).sum = ∑ i ∈ range 64, if i ∈ (s.ky l h).2 then f i else 0 := fun h f => by
      have : (s.ky l h).2.Sublist (List.range 64) := by simp only [ky]; split <;> exact List.filter_sublist
      rw [← List.sum_toFinset _ (List.nodup_range.sublist this), ← sum_filter]; congr 1; ext i; simpa using fun m => List.mem_range.1 (this.subset m)
    rw [show s.uLow l r hi lo hp lp = sm ((NL.R 56).map fun h => ipk lp (r.extract (64 * h) (64 * h + 64)).toList * g hp h) + sm ((((NL.R 62).map (s.ky l)).eraseDups.filter (·.2 ≠ [])).map fun k =>
      sm (k.2.map fun i => g (lo.getD k.1 []) i * g lp i) * sm (((NL.R 62).map (s.ky l)).zipIdx.filterMap fun x => if x.1 = k then some (g hi x.2 * g hp x.2) else none)) from rfl, D, den_add, den_sm, den_sm, List.map_map, List.map_map]
    simp only [Function.comp_def, den_mul]
    rw [grp_sum (C := C) (fun k : ℕ × List ℕ => C.D (sm (k.2.map fun i => g (lo.getD k.1 []) i * g lp i))) (fun h => g hi h * g hp h) ((show ((NL.R 62).map (s.ky l)).eraseDups.Nodup from of_decide_eq_true nd).filter (·.2 ≠ [])) _ fun x m n => by
      have : x.1.2 = [] := by_contra fun c => n (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.fst_mem_of_mem_zipIdx m), by simpa using c⟩)
      rw [this]; rfl]
    rw [show ((NL.R 62).map (s.ky l)).zipIdx = (List.range 62).map fun h => (s.ky l h, h) from List.ext_getElem (by simp [NL.R]) fun i _ _ => by simp [NL.R], List.map_map, NL.R, lsum, lsum,
      TowerProofs.dot, dot_s4, show 4096 = 64 * 64 from rfl, sum_mul_range, show range 56 = (range 64).filter (· < 56) by decide, show range 62 = (range 64).filter (· < 62) by decide, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun h m => ?_
    have m := mem_range.1 m
    simp only [Function.comp_def, D, den_sm, List.map_map, den_mul, hs, show ∀ x y, den C.tv C.ρ (ipk x y) = _ from ipk_sum, T.2.1, sum_mul, ← sum_ite_irrel, ← sum_add_distrib, ite_sum_zero]
    refine sum_congr rfl fun i n => ?_
    have n := mem_range.1 n; have b : h * 64 + i < 4096 := by omega
    have e1 : (h * 64 + i) / 64 = h := by omega
    have e2 : (h * 64 + i) % 64 = i := by omega
    have t := T.2.2 _ b; have i3 := (I.2 3 (by omega)).2.2 _ b; have i4 := (I.2 4 (by omega)).2.2 _ b; have c4 := ck _ b; have y := u _ b
    simp only [unitU, List.all_eq_true, NL.R, List.mem_range, decide_eq_true_eq, tabF_eq] at y
    have f : ∀ k ∈ range 3, κ k * TowerProofs.dot (64 * 64) E (fun x => toK (φ (l + 1) k x (· = .inr (s4 (h * 64 + i))))) = κ k * ((if h < 56 then ∑ p ∈ range 4096, E (s4 p) * toK ((s.am M (l + 1) k p).testBit (h * 64 + i)) else 0) +
        if s.on l 3 (h * 64 + i) then E (s4 (h * 64 + i)) else 0) := fun k o => by
      rw [TowerProofs.dot, show 64 * 64 = 4096 from rfl, dot_s4 fun x => E x * toK (φ (l + 1) k x _), show (if s.on l 3 (h * 64 + i) then E (s4 (h * 64 + i)) else 0) =
        ∑ p ∈ range 4096, if p = h * 64 + i then (if s.on l 3 (h * 64 + i) then E (s4 p) else 0) else 0 by rw [sum_ite_eq', if_pos (mem_range.2 b)], ite_sum_zero, ← sum_add_distrib]
      refine congrArg (κ k * ·) (sum_congr rfl fun p n => ?_)
      rw [φ, (s4_inv p (mem_range.1 n)).2, tab_cg (z' := fun _ => 0) (U' := fun _ j => decide (j = h * 64 + i)) (by omega) (fun _ _ _ => by rw [bt_z]; simp [BlockPlanes.bt]) (fun q c => decide_eq_decide.2
        ⟨fun e => by rw [← (s4_inv q (by omega)).2, Sum.inr.inj e, (s4_inv _ b).2], fun e => e ▸ rfl⟩), ← show _ = ABC.k _ k from y l hl p (mem_range.1 n) k (mem_range.1 o), amA_get (by omega) (mem_range.1 o) (mem_range.1 n), toK_xor, mul_add,
        show decide (h * 64 + i < 3584) = decide (h < 56) from decide_eq_decide.2 (by omega)]
      by_cases h < 56 <;> by_cases p = h * 64 + i <;> simp [*, toK]
    rw [sum_congr rfl f, (s4_inv _ b).2, chkP, ← c4, ← t, show g (r.extract (64 * h) (64 * h + 64)).toList i = r.getD (h * 64 + i) 0 by
      simp [g, pk.1, List.getElem?_take, n, Nat.mul_comm h, show i < min (64 * h + 64) 10496 - 64 * h by omega, show 64 * h + i < 10496 by omega], show den C.tv C.ρ _ = _ from pk.2 _ (by omega), if_neg (show ¬ 4096 ≤ _ by omega)]
    simp only [on, e1, e2, List.getD_cons_succ, List.getD_cons_zero, D, sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_one, decide_eq_true_eq] at i3 i4 ⊢
    rcases ho h with q | q <;> rw [q] <;> by_cases h < 56 <;> by_cases h < 62 <;> by_cases i ∈ (s.ky l h).2 <;> simp only [*, if_true, if_false, true_and, false_and, and_false, and_true, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff] <;>
      first | ring1 | linear_combination (den C.tv C.ρ (g hp h) * den C.tv C.ρ (g lp i)) * i3 | linear_combination (den C.tv C.ρ (g hp h) * den C.tv C.ρ (g lp i)) * i4
#print axioms hd_of
end Cx
end TowerProofs.ReferenceVerifier
