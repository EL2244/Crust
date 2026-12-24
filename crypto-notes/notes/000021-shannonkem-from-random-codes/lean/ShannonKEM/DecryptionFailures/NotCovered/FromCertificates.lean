import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.Steps.Ranges
import ShannonKEM.DecryptionFailures.NotCovered.NoPatternFits
import ShannonKEM.DecryptionFailures.NotCovered.TableInOnePass
/-! This file defines the sum `coverE`, in which each term caps the ranks of the correct symbols at
its own limit, and proves that it bounds the probability that no test pattern covers the correct
polynomial. The main result, `seenE`, concludes that this probability is at most `d`, provided that
the bounds for a single inner block hold at each of these limits and that the numerical certificates
pass the checks `partE` and `cert2E`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting
variable {Ξ : Type} {L : Level} {N : ℕ → Nums} {up : List ℕ} {e a n n' z z' : ℕ} {d : ℚ}
/-- The paper's bound on the probability of not being covered: the sum of C(R, j) W_j(x) G_j(C(n,
x)), where n = a + 1 and j = n + e. Each term has its own cutoff `M a x`. -/
def coverE (L : Level) (e : ℕ) (N : ℕ → Nums) (M : ℕ → ℕ → ℕ) : ℚ := ∑ a ∈ Finset.range L.k, (Nat.choose (L.k + e) (a + 1 + e) : ℕ) * (∑ x ∈ Finset.range (2 * (L.k - (a + 1)) + 1), if x = 0 ∨ L.budget (a + 1) x < L.budget (a + 1) (x - 1) then
  (N (M a x)).idle (a + 1 + e) (L.k - (a + 1)) x * draw (N (M a x)) (M a x) (a + 1 + e) (fun r => ind (Over e L.eta (M a x) (L.budget (a + 1) x) r)) else 0)
namespace Patterns
open ShannonKEM.Tables
/-- Ranks that are over the budget stay so when the cutoff is lowered. -/
theorem over_cut {eta most m c : ℕ} {I : Ξ → ℕ} {r : List Ξ} (q : m ≤ most) : Over e eta most c (r.map (cl most I)) → Over e eta m c (r.map (cl m I))
  | ⟨l, l1, l2, l3, l4⟩ => by
    rw [ct_map] at l3
    refine ⟨min l (m + 1), by omega, by omega, by rw [ct_map]; exact Nat.lt_of_lt_of_le l3 (ct_mono (fun x w => by simp only [cl] at w ⊢; omega) r), ?_⟩
    by_cases w : l ≤ m
    · rw [List.map_map] at l4 ⊢
      rw [Nat.min_eq_left (by omega), show min l ∘ cl m I = min l ∘ cl most I from funext fun x => by simp only [cl, Function.comp]; omega]
      exact .inr (l4.resolve_left (by omega))
    · exact .inl (by omega)
/-- **The probability of not being covered** is at most this sum, given the bounds for one block. -/
theorem twoE [Fintype Ξ] [Nonempty Ξ] {I S : Ξ → ℕ} (M : ℕ → ℕ → ℕ) (he : 1 ≤ e) (h : ∀ a x, M a x ≤ L.most ∧ (N (M a x)).Ok (M a x) ∧ Facts I S (M a x) (N (M a x))) :
    (Pr fun ξ : Fin (L.k + e) → Ξ => ¬ L.Covered (fun i => I (ξ i)) fun i => S (ξ i)) ≤ coverE L e N M := by
  let K (j : ℕ) (A B : List Ξ) := gate L e j fun x => ∑ y ∈ Finset.range (x / 2 + 1), Ev (N (M (j - e - 1) x)) S (x - y) y (fun r => ind (Over e L.eta (M (j - e - 1) x) (L.budget (j - e) x) (r.map (cl (M (j - e - 1) x) I)))) A B
  have ev (m c x y A B) : 0 ≤ Ev (N m) S x y (fun r => ind (Over e L.eta m c (r.map (cl m I)))) A B := Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
  refine Rat.le_trans (avg_le fun ξ => ?_) (Rat.le_trans (le_of_eq (split (p := (I · = 0)) _ fun A B => K A.length A B)) ?_)
  · have nn (j A B x) : 0 ≤ if x = 0 ∨ L.budget (j - e) x < L.budget (j - e) (x - 1) then
        (∑ y ∈ Finset.range (x / 2 + 1), Ev (N (M (j - e - 1) x)) S (x - y) y (fun r => ind (Over e L.eta (M (j - e - 1) x) (L.budget (j - e) x) (r.map (cl (M (j - e - 1) x) I)))) A B) else 0 := by
      split; exact Finset.sum_nonneg fun _ _ => ev ..; exact Rat.le_refl
    by_cases w : ¬ L.Covered (fun i => I (ξ i)) fun i => S (ξ i)
    · obtain ⟨a, x, y, u, v, l, c, d, y1, ne, u1, v1, u2, v2, l1, l2, l3, l4⟩ := det he w
      have len (p : Ξ → Prop) : (flt p (List.ofFn ξ)).length = cn fun i => p (ξ i) := by rw [← ct_all (p := fun _ => True) fun _ => trivial, ct_flt]; simp only [and_true]
      have b : x - y ≤ cn fun i => I (ξ i) = 0 := Nat.le_trans u2 (cn_up fun _ w => w.1)
      have c' := c
      rw [cn_not, Nat.card_fin] at c'
      rw [← ct_flt (p := (I · = 0)) (q := (S · ≤ S (ξ u)))] at u2
      rw [← ct_flt (p := (I · = 0)) (q := (S · ≤ S (ξ v)))] at v2
      simp only [K, gate]
      rw [len, c, ite_eq_left (by omega)]
      refine Rat.le_trans ?_ (Evaluation.term_le (nn _ _ _) (t := x) _ (by omega))
      rw [Nat.add_sub_cancel, ite_eq_left d]
      refine Rat.le_trans (le_of_eq ?_) (Evaluation.term_le (fun _ => ev ..) (t := y) _ (by omega))
      rw [Ev, len, ind_pos b, ind_pos w, ind_pos, ind_pos, Rat.one_mul, Rat.one_mul]
      · exact over_cut (h ..).1 ⟨l, l1, l2, by rw [ct_map, ct_flt]; exact l3, by rw [List.map_map, sum_flt]; exact l4⟩
      · rw [ct_flt, ct_flt, cn_split (fun i => _ ∧ past _ S (kk _ S _ y) (ξ i)) (· = u)]
        exact ⟨cn_one ⟨u1, kk_past u2⟩, Nat.add_le_add (cn_one ⟨rfl, u1, kk_past (Nat.le_trans (by omega) u2)⟩) (cn_one ⟨ne.symm, v1, kk_past v2⟩)⟩
    · rw [ind_neg w]
      simp only [K, gate]
      split; exact (Finset.sum_nonneg fun i _ => nn _ _ _ i); exact Rat.le_refl
  · refine Rat.le_trans (Bn_le (by decide) (by decide) _ (g := fun j => if j < e + 1 + L.k then gate L e j fun x => (N (M (j - e - 1) x)).idle j (L.k + e - j) x *
      draw (N (M (j - e - 1) x)) (M (j - e - 1) x) j fun r => ind (Over e L.eta (M (j - e - 1) x) (L.budget (j - e) x) r) else 0) fun j q => ?_) (le_of_eq ?_)
    · rw [ite_eq_left (by omega)]
      refine Rat.le_trans (ex_le fun B _ => ex_le (H := fun A => K j A B) fun A w => le_of_eq (by rw [w])) ?_
      simp only [K, ex_gate, ex_sum_range]
      unfold gate; split
      · refine sum_range_le _ fun x _ => ?_
        split
        · dsimp only [Nums.idle]
          rw [Rat.mul_comm, Finset.mul_sum]
          exact sum_range_le _ fun y w => term (h ..).2.1 (h ..).2.2 (over_mono ..) j _ (by omega)
        · exact Rat.le_refl
      · exact Rat.le_refl
    · rw [Bn_head, Finset.sum_range_add, sum_range_congr (g := fun _ => 0) _ fun j q => by rw [gate, ite_eq_right (by omega), Rat.zero_mul], sum_range_const, Rat.mul_zero, Rat.zero_add]
      refine sum_range_congr _ fun a q => ?_
      rw [show e + 1 + a = a + 1 + e by omega, gate, ite_eq_left (by omega), pm, one_pow, one_pow, Rat.mul_one, Rat.mul_one, Rat.mul_comm, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right]
end Patterns
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
/-- For `x = 0` nothing is asked of the reliabilities, and nothing is gained. -/
theorem idle_zero (N : Nums) (j n : ℕ) : N.idle j n 0 = 1 := by
  have b (u v) (n : ℕ) : both u v n 0 0 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [both, Nat.zero_sub, ih]; keep; lin
  have y : N.y j 0 - N.y j (N.cuts.length + 1) = 1 := by rw [Nums.y, Nums.y, ite_eq_right (Nat.lt_irrefl _)]; decide +kernel
  rw [Nums.idle, Nat.zero_div, Finset.sum_range_one]
  simp only [Nat.sub_self, b, Rat.mul_assoc, ← Finset.mul_sum, tele, y, Rat.one_mul]
/-- What the check `cert2` establishes: the sizes, the scaled bound, and the monotonicity of all
lists. -/
theorem cert2.facts {N : Nums} (h : cert2 L e N z d = true) : (N.Ok L.most ∧ L.k ≤ 64 ∧ N.cuts.length < 256 ∧ (z : ℚ) ≤ d * (2 ^ (N.s * (L.k + e + 2)) : ℕ)) ∧ (∀ l, N.tn (l + 1) ≤ N.tn l) ∧
    (∀ k k', k' ≤ k → k ≤ N.cuts.length → N.vn k' ≤ N.vn k) ∧ ∀ j k, N.yn j (k + 1) ≤ N.yn j k := by
  simp only [cert2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨k64, c256, hl, ht, hc⟩, hd⟩ := h
  have ht (l) : N.tn (l + 1) ≤ N.tn l := (Nat.lt_or_ge l L.most).elim (ht l) fun q => by
    rw [Nums.tn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  refine ⟨⟨⟨hl, fun l q => div_mono (by obtain ⟨l, rfl⟩ : ∃ y, l = y + 1 := ⟨l - 1, by omega⟩; exact ht l), fun k q => ⟨div_mono (hc k q).1, fun w => ⟨((hc k q).2 w).1, div_mono ((hc k q).2 w).2⟩⟩⟩,
    k64, c256, hd⟩, ht, fun k k' q => ?_, fun j k => ?_⟩
  · induction q with
    | refl => exact fun _ => Nat.le_refl _
    | step _ ih => exact fun w => Nat.le_trans (ih (Nat.le_of_lt w)) (hc _ w).1
  · cases k with
    | zero => exact yn_le ..
    | succ k =>
      show cond _ _ _ ≤ cond _ _ _
      cases q : (k + 1).blt N.cuts.length
      · exact Nat.zero_le _
      · have q := Nat.blt_eq.mp q
        have := Nat.mul_le_mul_left j ((hc k (by omega)).2 q).2
        rw [Nat.blt_eq.mpr (show k < _ by omega), Bool.cond_true, Bool.cond_true]; omega
/-- Every cutoff is one of those listed. -/
theorem pick_mem (a x : ℕ) : L.pick up a x ∈ L.most :: up := by
  rw [Level.pick, Nat.min_def]; split
  · exact .head _
  · rw [List.getD_eq_getElem?_getD]
    cases q : up[(L.budget (a + 1) x - a) / (L.eta + 1)]? with
    | none => exact .head _
    | some y => exact .tail _ (List.mem_of_getElem? q)
/-- If the certificate passes its checks, the sum is at most `d`. -/
theorem coverLeE (p : partE L e N up 0 L.k z = true) (h : cert2E L e N up z d = true) : (∀ m ∈ L.most :: up, (N m).Ok m) ∧ coverE L e N (L.pick up) ≤ d := by
  simp only [cert2E, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  refine ⟨fun m q => (cert2.facts (h m q).1).1.1, Rat.le_of_mul_le_mul_right (Rat.le_trans ?_ (Rat.le_trans (Rat.natCast_le_natCast.2 (Nat.le_of_ble_eq_true p)) (cert2.facts (h _ (.head _)).1).1.2.2.2))
    (Rat.natCast_pos.2 (Nat.two_pow_pos _))⟩
  rw [coverE, ns_eq, Rat.mul_comm, Finset.mul_sum]
  refine sum_range_le _ fun a q => ?_
  simp only [force_eq, termE, Nat.zero_add]
  rw [Rat.natCast_mul, chF_eq, ns_eq, Rat.mul_comm, Rat.mul_assoc, Rat.mul_comm (∑ i ∈ Finset.range _, _), Finset.mul_sum, show L.k + e + 2 = L.k - (a + 1) + 2 + (a + 1 + e) by omega, sum_range_congr (L.most + 1) fun _ _ => ns_eq .., Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_range_le _ fun y y2 => Rat.le_trans ?_ (ShannonKEM.Evaluation.term_le (fun _ => Rat.natCast_nonneg) (t := L.pick up a y) _ (Nat.lt_succ_of_le (Nat.min_le_left ..)))) Rat.natCast_nonneg
  obtain ⟨h, s⟩ := h _ (pick_mem a y)
  obtain ⟨⟨⟨hl, -⟩, (k64 : L.k ≤ 64), c256, -⟩, ht, hv, hy⟩ := cert2.facts h
  split <;> rename_i c
  · have on : L.on up (L.pick up a y) a y = true := by simpa only [Level.on, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, and_true] using c
    rw [← s, quick_eq hv]
    have n64 : L.k - (a + 1) + 1 ≤ 64 := by omega
    generalize L.k - (a + 1) = n at *
    generalize n + 1 + _ = D
    generalize L.pick up a y = m at *
    generalize N m = N at *
    rw [on, Bool.cond_true, Rat.natCast_mul, Nat.pow_mul, Nat.cast_pow, pow_add]
    have g := over_le (most := m) hl ht e L.eta (L.budget (a + 1) y) (a + 1 + e)
    have g0 := draw_le (most := m) ht (a + 1 + e) (f := fun r => ∑ _ ∈ Finset.range 0, 0) fun r => ind_nonneg (Over e L.eta m (L.budget (a + 1) y) r)
    rw [draw_sum _ 0 fun _ _ => 0] at g0
    refine Rat.le_trans (le_of_eq ?_) (mul_le_mul (a := N.idle (a + 1 + e) n y * ((2 ^ N.s : ℕ) : ℚ) ^ (n + 2)) ?_ g (Rat.mul_nonneg g0 (pow_nonneg Rat.natCast_nonneg _)) Rat.natCast_nonneg)
    · keep; lin
    cases y with
    | zero => rw [idle_zero, Rat.one_mul, ← Nat.cast_pow]; exact Rat.le_refl
    | succ y =>
      obtain ⟨x, u, w⟩ := pairs_ok (N := N) (n := n) (D := D) (j := a + 1 + e) (b := N.s * (n + 2) + 24) (Nat.succ_pos _) (hy _) hv
      have u := u (by
        refine Nat.lt_of_le_of_lt (Nat.mul_le_mul c256 (Nat.mul_le_mul_left _ (Nat.mul_le_mul c256 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ n64))))) ?_
        have := Nat.two_pow_pos (N.s * (n + 2))
        rw [Nat.pow_add, show 256 * (2 ^ N.s * (256 * (2 ^ N.s * ((2 ^ N.s) ^ n * 64)))) = 2 ^ (N.s * (n + 2)) * 4194304 by rw [Nat.pow_mul, Nat.pow_succ _ (n + 1), Nat.pow_succ _ n]; generalize 2 ^ N.s = S; generalize S ^ n = y; grind]
        omega)
      rw [List.any_eq_true.2 ⟨y, List.mem_range.2 (by omega), on⟩, Bool.cond_true, show (y + 1).beq 0 = false from rfl, Bool.cond_false, Nums.idle, ns_eq, Rat.mul_comm, Finset.mul_sum]
      exact sum_range_le _ fun i _ => by rw [Rat.mul_comm, (u _).1]; exact w _ _
  · rw [Rat.mul_zero]; exact Rat.natCast_nonneg
attribute [local irreducible] avg coverE Level.Covered Slots.sc symbolRank reliability Facts in
/-- The bounds for one block and a checked certificate give the bound `d` on the probability of not
being covered. -/
theorem seenE {G b l u s As} (e1 : 1 ≤ e) (q : n = L.k + e) (o : ∀ m ∈ L.most :: up, Slots.One {L with most := m} G b l u s As (N m)) (p : partE L e N up 0 L.k z = true) (h : cert2E L e N up z d = true) :
    Slots.NotCoveredBound L G b l u s As n d := q ▸ fun Ω _ _ w σ f x y v =>
  Rat.le_trans (Patterns.twoE (I := fun ξ => symbolRank (Slots.sc L.lo L.clip w σ f ξ) ξ.2.2.1 0) (S := fun ξ => reliability L.theta (Slots.sc L.lo L.clip w σ f ξ)) (L.pick up) e1 fun a i =>
    ⟨Nat.min_le_left .., (coverLeE p h).1 _ (pick_mem a i), o _ (pick_mem a i) Ω w σ f x y v⟩) (coverLeE p h).2
end ShannonKEM.ReedSolomon
