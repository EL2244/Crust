import ShannonKEM.DecryptionFailures.OneBlock.Moments.Independence
import ShannonKEM.DecryptionFailures.NotNearest.SharperComputation
import ShannonKEM.DecryptionFailures.NotNearest.OtherPolynomials
import ShannonKEM.DecryptionFailures.NotCovered.CorrectBlocks
/-! This file bounds the probability, for uniform codewords in an inner block, that no pair of
symbols with a given first symbol is at distance less than `t`, among the pairs that avoid slot 0
and a given slot in each component. The bound `bonf` comes from a Bonferroni inequality. The main
result, `spare`, shows that if the numerical check `certZ` passes, then for `lo < t ≤ clip` this
probability is at most a tail sum of the list `ks` divided by `2 ^ z`. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw ShannonKEM.Tables.Metrics
variable {G b h u l lo clip z t0 i : ℕ} {ks : List ℕ} {σ : Fin G → Num h u → Symbol b}
attribute [local irreducible] avg cn
/-- The distances in `n` components with fresh strings add up to a binomial variable. -/
theorem I_bin : ∀ n (f : ℕ → ℚ), I l (bin l) n f = Bn (1 / 2) (1 / 2) (n * l) f
  | 0, f => by rw [Nat.zero_mul]; rfl
  | n + 1, f => by
    have := one (n := l) (fun a : Bit => a = 1) fun x => I l (bin l) n fun s => f (x + s)
    rw [fair fun x => I l (bin l) n fun s => f (x + s), show (Pr fun a : Bit => a = 1) = 1 / 2 by rw [Pr, avg_eq, card_F]; decide +kernel, show (1 : ℚ) - 1 / 2 = 1 / 2 by decide +kernel] at this
    rw [I, this, Nat.succ_mul, Bn_add]
    simp only [I_bin n, Nat.add_comm]
/-- Without noise, the mean of a constant is that constant. -/
theorem I_still (c : ℚ) : ∀ n, (I l (fun v => ind (0 = v)) n fun _ => c) = c
  | 0 => rfl
  | n + 1 => by simp only [I, I_still c n, M, Rat.mul_comm _ c]; exact (sum_range_mul_ind (fun _ => c) 0 _).trans (ite_eq_left (Nat.succ_pos _))
/-- The absence of noise, as a bound on the noise weight. -/
theorem still : Point l (fun _ : Unit => 0) fun v => ind (0 = v) := ⟨fun _ => Nat.zero_le _, fun _ => avg_le_const fun _ => Rat.le_refl⟩
theorem drop (f : (Fin G → Symbol b → Fin l → Bit) → ℚ) : avg f = avg fun ξ : Cols Unit G b l => f ξ.2 := by rw [avg_prod]; exact (avg_const _).symm
theorem none {p : Fin G → Prop} (q : ∀ c, ¬ p c) : cn p = 0 := Rat.natCast_inj.1 ((cn_eq _).trans (Fintype.sum_eq_zero _ fun c => ind_neg (q c)))
/-- An inner message that never selects slot 0 is within distance `i` with at least the binomial
probability. -/
theorem single {r} (q : ∀ c, σ c r ≠ 0) : Bh (G * l) i ≤ Pr fun X : _ → _ → Fin l → Bit => dis (fun _ => 0) σ X r ≤ i := by
  have a := Rat.le_trans (le_of_eq (drop fun X => ind (¬ dis (fun _ => 0) σ X r ≤ i))) (alone (still (l := l)) (σ · r) (χ := fun _ j => ind (¬ j ≤ i)) (fun _ _ => ind_nonneg _) (none q))
  have w := law_Bn (p := 1 / 2) (by decide +kernel) (by decide +kernel) (G * l)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by decide +kernel] at w
  rw [Nat.sub_zero] at a
  simp only [K, I, I_still, I_bin, Nat.add_zero, Nat.zero_add, ind_not, avg_sub, avg_const, w.sub, w.one] at a
  rw [Bh, Pr]; keep a; lin
/-- A bound on the probability that two inner messages with one slot in common are both within
distance `i`. -/
def duet (G l i : ℕ) : ℚ := M l (bin l) fun v => Bh ((G - 1) * l) (i - v) * Bh ((G - 1) * l) (i - v)
theorem duet_nn : 0 ≤ duet G l i := Finset.sum_nonneg fun _ _ => Rat.mul_nonneg (div_nn ..) (mul_self_nonneg _)
/-- The probability that two such inner messages are both within distance `i`. They are independent
unless they have a slot in common. -/
theorem double {r r'} (q : ∀ c, σ c r ≠ 0) (q' : ∀ c, σ c r' ≠ 0) (o : (cn fun c => σ c r' = σ c r) < 2) : (avg fun X : _ → _ → Fin l → Bit => ind (dis (fun _ => 0) σ X r ≤ i) * ind (dis (fun _ => 0) σ X r' ≤ i)) ≤
    Bh (G * l) i * Bh (G * l) i + ind (∃ c, σ c r' = σ c r) * duet G l i := by
  have a := Rat.le_trans (le_of_eq (drop fun X => ind (dis (fun _ => 0) σ X r ≤ i) * ind (dis (fun _ => 0) σ X r' ≤ i))) (both (still (l := l)) (σ · r) (σ · r') (φ := fun _ j k => ind (j ≤ i) * ind (k ≤ i))
    (fun _ _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) ⟨none fun c x => q' c x.2, none fun c x => q c x.1, cn_congr fun c => and_iff_right (q c), none fun c x => q c x.1⟩)
  refine Rat.le_trans a ?_
  by_cases e : ∃ c, σ c r' = σ c r
  · have := NoiseLaw.cn_pos e.choose_spec (p := fun c => σ c r' = σ c r)
    rw [show (cn fun c => σ c r' = σ c r) = 1 by omega, ind_pos e, Rat.one_mul, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
    refine Rat.le_trans ?_ (show duet G l i ≤ _ by have := mul_self_nonneg (Bh (G * l) i); keep this; lin)
    simp only [K, I, I_still, I_mul, I_mul', I_bin, Nat.add_zero, Nat.zero_add]
    refine sum_range_le _ fun v _ => mul_le_mul_of_nonneg_left ?_ (div_nn ..)
    have x : (Bn (1 / 2) (1 / 2) ((G - 1) * l) fun j => ind (v + j ≤ i)) ≤ Bh ((G - 1) * l) (i - v) := Bn_le (by decide +kernel) (by decide +kernel) _ fun _ _ => ind_le (by omega)
    exact mul_le_mul x x (Bn_nn _ fun _ => ind_nonneg _) (Bh_nonneg ..)
  · rw [none (not_exists.1 e), ind_neg e, Rat.zero_mul, Rat.add_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
    simp only [K, I, I_still, I_mul, I_mul', I_bin, Nat.add_zero, Nat.zero_add]
    exact Rat.le_refl
variable (m : Mds σ) (m' : Mds fun c (r : Num u 0) => σ c (0, r.1)) (a : Symbol h) (ρ : Fin G → Symbol b)
include m m'
/-- Few inner messages of one symbol select the slot `ρ c` in some component `c`. -/
theorem meets : (cn fun e => ∃ c, σ c (a, e) = ρ c) ≤ G * 2 ^ (u - b) := Rat.natCast_le_natCast.1 (by
  rw [cn_eq, Rat.natCast_mul, ← nsmul_eq_mul, ← Fin.sum_const]
  refine Rat.le_trans (Finset.sum_le_sum (g := fun e => ∑ c, ind (σ c (a, e) = ρ c)) fun e _ => ?_) (Rat.le_trans (le_of_eq (Finset.sum_comm)) (Finset.sum_le_sum fun c _ => ?_))
  · by_cases q : ∃ c, σ c (a, e) = ρ c
    · exact Rat.le_trans (ind_le fun _ => q.choose_spec) (Finset.single_le_sum (fun c _ => ind_nonneg (σ c (a, e) = ρ c)) (Finset.mem_univ _))
    · rw [ind_neg q]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  · have k := fixd m' (· = c) fun c => σ c (a, 0) + ρ c
    rw [show cn (· = c) = 1 from Rat.natCast_inj.1 ((cn_eq _).trans ((Fintype.sum_eq_single c fun _ => ind_neg).trans (ind_pos rfl))), Nat.mul_one] at k
    rw [← cn_eq]
    refine Rat.natCast_le_natCast.2 (Nat.le_trans (cn_inj (fun e => (e, 0)) (fun _ _ q => congrArg Prod.fst q) fun e q _ x => ?_) k)
    have := m.add c (a, 0) (a, e)
    rw [x, ← q, ← this, ReedSolomon.add_self, zero_add])
omit m m' in
/-- Every pair of symbols `(a, e)` that avoids both slot 0 and slot `ρ c` in every component `c` is
at distance at least `t`. -/
def Clear (σ : Fin G → Num h u → Symbol b) (a : Symbol h) (ρ : Fin G → Symbol b) (t : ℕ) (X : Fin G → Symbol b → Fin l → Bit) : Prop := ∀ e, (∀ c, σ c (a, e) ≠ 0 ∧ σ c (a, e) ≠ ρ c) → t ≤ dis (fun _ => 0) σ X (a, e)
/-- Bonferroni's inequality for the event that none of these inner messages is within distance `i`.
It takes the place of the paper's use of Cantelli's inequality. -/
theorem bonf (q : u ≤ 2 * b) : 2 * Pr (Clear (l := l) σ a ρ (i + 1)) + 2 * ((2 ^ u - 2 * (G * 2 ^ (u - b)) : ℕ) * Bh (G * l) i) ≤
    2 + (2 ^ u : ℕ) * ((2 ^ u : ℕ) * (Bh (G * l) i * Bh (G * l) i) + (G * 2 ^ (u - b) : ℕ) * duet G l i) := by
  let S (e) := ∀ c, σ c (a, e) ≠ 0 ∧ σ c (a, e) ≠ ρ c
  let A (X : _ → _ → Fin l → Bit) (e) := S e ∧ dis (fun _ => 0) σ X (a, e) ≤ i
  have p : (avg fun X => 2 * ind (Clear σ a ρ (i + 1) X) + 2 * (cn (A X) : ℕ)) ≤ avg fun X => 2 + (cn fun p : _ × _ => p.1 ≠ p.2 ∧ A X p.1 ∧ A X p.2 : ℕ) := avg_le fun X => by
    cases e : cn (A X) with
    | zero =>
      have x := ind_le_one (Clear σ a ρ (i + 1) X)
      have y := Rat.natCast_nonneg (a := cn fun p : _ × _ => p.1 ≠ p.2 ∧ A X p.1 ∧ A X p.2)
      rw [Rat.natCast_ofNat]; keep x y; lin
    | succ r =>
      obtain ⟨y, y1, y2⟩ := ReedSolomon.some_of (p := A X) (by omega)
      have x := pairs (Nat.le_of_eq e.symm) (Nat.le_of_eq e.symm)
      have := Nat.le_mul_self r
      rw [ind_neg fun w => Nat.not_le_of_lt (w y y1) y2, Rat.mul_zero, Rat.zero_add]
      rw [Nat.succ_mul] at x
      generalize (cn fun p : _ × _ => p.1 ≠ p.2 ∧ A X p.1 ∧ A X p.2) = o at x ⊢
      norm_cast; omega
  have p1 : (2 ^ u - 2 * (G * 2 ^ (u - b)) : ℕ) * Bh (G * l) i ≤ avg fun X => (cn (A X) : ℕ) := by
    have c1 := cn_not S
    have c2 := Nat.le_trans (cn_inj (p := (¬ S ·)) id (fun _ _ => id) fun e x => by simpa only [S, Classical.not_forall, Classical.not_and_iff_not_or_not, ne_eq, Classical.not_not, _root_.exists_or, id] using x)
      (Nat.le_trans (Low.cn_or _ _) (Nat.add_le_add (meets m m' a fun _ => 0) (meets m m' a ρ)))
    rw [Rat.natCast_inj.1 (Up.card_sy u)] at c1
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (show _ ≤ cn S by omega)) (Bh_nonneg ..)) ?_
    simp only [A, cn_eq, avg_sum, Finset.sum_mul, ind_and, avg_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases x : S e
    · exact mul_le_mul_of_nonneg_left (single fun c => (x c).1) (ind_nonneg _)
    · rw [ind_neg x, Rat.zero_mul, Rat.zero_mul]
  have p2 : (avg fun X => ((cn fun p : _ × _ => p.1 ≠ p.2 ∧ A X p.1 ∧ A X p.2 : ℕ) : ℚ)) ≤
      (2 ^ u : ℕ) * ((2 ^ u : ℕ) * (Bh (G * l) i * Bh (G * l) i) + (G * 2 ^ (u - b) : ℕ) * duet G l i) := by
    rw [avg_congr fun X => cn_eq _, avg_sum, Fintype.sum_prod_type, ← Up.card_sy, Rat.mul_comm, ← sum_const_eq_mul_card]
    refine Finset.sum_le_sum fun e _ => Rat.le_trans (Finset.sum_le_sum (g := fun e' => Bh (G * l) i * Bh (G * l) i + ind (∃ c, σ c (a, e') = σ c (a, e)) * duet G l i) fun e' _ => ?_) ?_
    · by_cases x : e ≠ e' ∧ S e ∧ S e'
      · refine Rat.le_trans (avg_le fun X => ?_) (double (fun c => (x.2.1 c).1) (fun c => (x.2.2 c).1) (Nat.lt_of_le_of_lt (cn_inj id (fun _ _ => id) fun c y => ?_)
          (under m' q (r := (e + e', 0)) fun y => x.1 (eq_of (congrArg Prod.fst y)))))
        · rw [← ind_and]; exact ind_le fun y => ⟨y.2.1.2, y.2.2.2⟩
        · have := m.add c (a, e) (a, e')
          rwa [y, ReedSolomon.add_self, ReedSolomon.add_self] at this
      · exact avg_le_const fun X => by rw [ind_neg fun y => x ⟨y.1, y.2.1.1, y.2.2.1⟩]; exact Rat.add_nonneg (mul_self_nonneg _) (Rat.mul_nonneg (ind_nonneg _) duet_nn)
    · rw [Finset.sum_add_distrib, sum_const_eq_mul_card, Rat.mul_comm, ← Finset.sum_mul, ← cn_eq]
      exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (meets m m' a _)) duet_nn)
  rw [avg_add, avg_add, avg_mul, avg_mul, avg_const] at p
  exact Rat.le_trans (Rat.add_le_add_left.2 (mul_le_mul_of_nonneg_left p1 (by decide))) (Rat.le_trans p (Rat.add_le_add_left.2 p2))
omit m m' in
/-- The digits of `upto` are the scaled binomial distribution function. -/
theorem upto_eq {M N : ℕ} (q : i < N) : (Packed.dig (M + 1) (upto M N) i : ℚ) = Bh M i * 2 ^ M := by
  have := ((((NoiseLaw.Has.one (k := ⟨M + 1, 1, N, 0, 0⟩) (Nat.succ_pos _)).bin M).take N) (Nat.pow_lt_pow_succ (by decide)) i).1
  rw [bn_eq (N := 1 * (N + 1)) M i (by omega)]
  exact congrArg _ (this.trans (ite_eq_left q))
/-- If `certZ` passes, the tail sums of `ks` bound this probability. They play the part of the
paper's Z(t). -/
theorem spare (c : certZ G b l u lo clip z t0 ks = true) {t : ℕ} (q : t ≤ clip) :
    (Pr fun X => lo < t → Clear (l := l) σ a ρ t X) * (2 ^ z : ℕ) ≤ ∑ i ∈ Finset.range ks.length, (ks.getD i 0 : ℕ) * ind (t < t0 + 1 + i) := by
  simp only [certZ, force_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨c0, c1, c2, c3⟩, c⟩ := c
  by_cases o : t ≤ t0
  · rw [sum_range_congr (g := fun i => (ks.getD i 0 : ℕ)) _ fun i _ => by rw [ind_pos (by omega), Rat.mul_one], ← ns_eq]
    exact Rat.le_trans (mul_le_of_le_one_left Rat.natCast_nonneg (Checks.pr1 _)) (Rat.natCast_le_natCast.2 c3)
  obtain ⟨j, rfl⟩ : ∃ j, t = t0 + j + 1 := ⟨t - t0 - 1, by omega⟩
  have c := Rat.natCast_le_natCast.2 (Nat.le_of_ble_eq_true (Checks.upto_ok _ c j (by omega)))
  have k := bonf (l := l) (i := t0 + j) m m' a ρ c2
  have e : ∑ v ∈ Finset.range (l + 1), (Nat.choose l v : ℕ) * (Bh ((G - 1) * l) (t0 + j - v) * 2 ^ ((G - 1) * l) * (Bh ((G - 1) * l) (t0 + j - v) * 2 ^ ((G - 1) * l))) = 2 ^ l * (2 ^ ((G - 1) * l) * 2 ^ ((G - 1) * l)) * duet G l (t0 + j) := by
    rw [duet, M, Finset.mul_sum]
    exact sum_range_congr _ fun v _ => by rw [← sc_mul (Nat.choose l v) l, cast2, bin, cast2]; keep; lin
  rw [show (Pr fun X => lo < t0 + j + 1 → Clear (l := l) σ a ρ (t0 + j + 1) X) = Pr (Clear σ a ρ (t0 + j + 1)) from avg_congr fun X => ind_congr ⟨(· (by omega)), fun x _ => x⟩,
    sum_range_congr (g := fun i => (cond (j.blt i) (ks.getD i 0) 0 : ℕ)) _ fun i _ => by
      cases x : j.blt i
      · rw [ind_neg fun y => by rw [Nat.blt_eq.mpr (show j < i by omega)] at x; exact Bool.noConfusion x, Rat.mul_zero]; rfl
      · rw [ind_pos (by have := Nat.blt_eq.mp x; omega), Rat.mul_one]; rfl]
  generalize G * 2 ^ (u - b) = n at c k
  generalize 2 ^ u - 2 * n = n' at c k
  simp only [Rat.natCast_mul, Rat.natCast_add, ns_eq, chF_eq, upto_eq (show t0 + j < clip from q), fun v => upto_eq (M := (G - 1) * l) (show t0 + j - v < clip by omega), e, cast2, Rat.natCast_ofNat] at c k ⊢
  generalize Bh (G * l) (t0 + j) = β at c k
  rw [show G * l = (G - 1) * l + l by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel c0], pow_add] at c
  have y0 := Rat.mul_pos (pow_pos (a := 2) (n := (G - 1) * l) (by decide)) (pow_pos (a := 2) (n := l) (by decide))
  have k := mul_le_mul_of_nonneg_left k (Rat.mul_nonneg (two0 z) (mul_self_nonneg (2 ^ ((G - 1) * l) * 2 ^ l)))
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos y0 y0)
  generalize (2 : ℚ) ^ ((G - 1) * l) = x1 at *; generalize (2 : ℚ) ^ l = x2 at *; generalize (2 : ℚ) ^ z = x3 at *; generalize (2 : ℚ) ^ u = x4 at *
  generalize duet _ _ _ = x5 at *; generalize Pr _ = x6 at *; generalize Finset.sum (M := ℚ) (Finset.range ks.length) _ = x7 at c ⊢
  keep c k; lin
end ShannonKEM.Slots.InnerBlock
