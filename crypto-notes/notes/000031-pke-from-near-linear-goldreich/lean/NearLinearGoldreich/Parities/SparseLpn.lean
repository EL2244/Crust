import NearLinearGoldreich.Parities.Votes
import ThreeXors.AnyPredicate.ToParities.SelectingTheKey

/-! # From the list to the key, for sparse LPN (Section 7.2)

We output the key of the list that agrees with the largest number of fresh samples. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)
open NoisyPredicate (par view View ptE1 ptE2 pt_split pt_swap)

variable {v k r n τ : ℕ} {N L : Type} [Finite N] [Nonempty N] [Fintype L] {ν : N → F2}

/-- The two keys have the same parities of k bits. -/
def Equivalent (k : ℕ) (x' x : Secret v) : Prop := x' = x ∨ k % 2 = 0 ∧ x' = fun j => x j + 1

/-- No circuit of size S finds an equivalent key from M noisy parities with probability above 1/2. -/
def Hidden (k : ℕ) (ν : N → F2) (v M S : ℕ) : Prop := ∀ A : View v k M → Secret v, HasCirc A S →
  ((unif ((Fin M → Tuple v k × N) × Secret v)).pr fun ω => Equivalent k (A (view (par k ν) ω.2 ω.1)) ω.2) ≤ 1 / 2

/-- The number of samples that agree with the key x, less the number of those that do not. -/
def score (x : Secret v) (s : Fin n → Tuple v k × F2) : ℝ := ∑ i, sign (xorAt x (s i).1 + (s i).2)

/-- Keys that are not equivalent differ on a fraction 2^-v of the tuples: the first position can make them differ. -/
theorem differ_often {x x' : Secret v} (h : ¬Equivalent (r + 1) x' x) :
    1 / 2 ^ v ≤ (unif (Tuple v (r + 1))).pr fun a => xorAt (x' + x) a = 1 := by
  have can (a : Tuple v (r + 1)) : ∃ j, xorAt (x' + x) (update a 0 j) = 1 := by
    by_contra none
    obtain ⟨c, constant⟩ : ∃ c, ∀ j, (x' + x) j = c :=
      ⟨_, fun j => not_not.1 fun ne => none ⟨j, (xorAt_update ..).trans (F2.add_eq_one_iff.2 ne)⟩⟩
    have shift (j) : x' j = x j + c := by rw [← constant j, Pi.add_apply, add_comm (x' j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rcases F2.eq_zero_or_one c with rfl | rfl
    · exact h (.inl (funext fun j => (shift j).trans (add_zero _)))
    · refine h (.inr ⟨not_not.1 fun odd => none ⟨0, ?_⟩, funext shift⟩)
      simp only [xorAt, constant, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← ZMod.natCast_mod, show (r + 1) % 2 = 1 by omega, Nat.cast_one]
  rw [Law.pr_eq, ex_update 0]
  refine Law.const_le_ex _ fun a => ?_
  obtain ⟨j, differs⟩ := can a
  rw [← Law.pr_eq]
  exact le_trans (by rw [pr_unif_eq j]; simp) (Law.pr_mono _ (E := (· = j)) fun _ same => same ▸ differs)

/-- **Lemma 7.6.** A key that is not equivalent to the true one rarely scores as high. -/
theorem wrong_key_loses {x x' : Secret v} {Q B : ℕ} (h : ¬Equivalent (r + 1) x' x) (noise : 1 ≤ bias ν * Q)
    (many : 8 * B * Q ^ 2 * 2 ^ v ≤ n) : ((unif (Fin n → Tuple v (r + 1) × N)).pr fun ω =>
      score x (fun i => sample ν x (ω i)) ≤ score x' fun i => sample ν x (ω i)) ≤ (1 / 2) ^ B := by
  have Q1 : (1 : ℝ) ≤ Q := noise.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_le.1 (abs_bias_le ν)).2)
  have Q0 : (0 : ℝ) < Q := by linarith
  let differs (a : Tuple v (r + 1)) : ℝ := if xorAt (x' + x) a = 1 then 1 else 0
  have often : 1 / 2 ^ v ≤ (unif _).ex differs := (differ_often h).trans_eq (Law.pr_eq ..)
  have nonneg : 0 ≤ (unif _).ex differs := le_trans (by positivity) often
  have size (a c) : |differs a * sign c| = differs a := by
    rw [abs_mul, F2.abs_sign, mul_one]
    exact abs_of_nonneg (by simp only [differs]; split_ifs <;> norm_num)
  refine le_trans (Law.pr_mono _ fun ω le => ?_) (pr_sum_nonpos (I := Fin n) (X := fun o : _ × N => differs o.1 * sign (ν o.2))
    (p := (unif _).ex differs) (β := 1 / Q) (fun o => ?_) (by positivity) ((div_le_one Q0).2 Q1) ?_ ?_ ?_)
  · have gap : score x (fun i => sample ν x (ω i)) - score x' (fun i => sample ν x (ω i)) = 2 * ∑ i, differs (ω i).1 * sign (ν (ω i).2) := by
      rw [score, score, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [sample, differs, ← add_assoc]
      rw [CharTwo.add_self_eq_zero, zero_add, ← xorAt_add, F2.sign_add]
      rcases F2.eq_zero_or_one (xorAt (x' + x) (ω i).1) with e | e <;> rw [e]
      · simp
      · rw [F2.sign_one, ite_eq_left rfl]; ring
    exact le_of_mul_le_mul_left (gap.ge.trans (by linarith)) two_pos
  · rw [size]
    simp only [differs]
    split_ifs <;> norm_num
  · rw [ex_unif_pair]
    refine Law.ex_mono _ fun a => Law.ex_le_const _ fun c => ?_
    rw [← sq_abs, size]
    simp only [differs]
    split_ifs <;> norm_num
  · refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ Q0).2 noise) nonneg).trans_eq ?_
    rw [← Law.ex_const_mul, ex_unif_pair]
    exact ex_congr _ fun a => (((unif N).ex_const_mul (differs a) fun c => sign (ν c)).trans (mul_comm _ _)).symm
  · calc (B : ℝ) = (8 * B * Q ^ 2 * 2 ^ v : ℕ) * ((1 / (Q : ℝ)) ^ 2 * (1 / 2 ^ v) / 8) := by push_cast; field_simp
      _ ≤ _ := mul_le_mul (Nat.cast_le.2 (by simpa using many))
        (by linarith [mul_le_mul_of_nonneg_left often (sq_nonneg (1 / (Q : ℝ)))]) (by positivity) (Nat.cast_nonneg _)

/-- A small circuit finds a key of the list with the highest score. -/
theorem exists_best (L : Type) [Fintype L] (key : v ≤ τ) (tuple : k + 1 ≤ τ) (samples : n * 2 ≤ 2 ^ τ) (few : Fintype.card L ≤ 2 ^ τ) :
    ∃ best : (Fin n → Tuple v k × F2) × (L → Secret v) → Secret v, Small τ 20 best ∧
      ∀ w l, ∃ l', best w = w.2 l' ∧ score (w.2 l) w.1 ≤ score (w.2 l') w.1 := by
  let Input := (Fin n → Tuple v k × F2) × (L → Secret v)
  let loses (l l' : L) (w : Input) : F2 := most fun q : Fin n × F2 => xorAt (w.2 (if q.2 = 0 then l else l')) (w.1 q.1).1 + (w.1 q.1).2 + q.2
  have holds (l l' w) : loses l l' w + 1 = 1 ↔ score (w.2 l') w.1 ≤ score (w.2 l) w.1 := by
    have : loses l l' w = if score (w.2 l) w.1 - score (w.2 l') w.1 < 0 then 1 else 0 := by
      refine congrArg (fun d : ℝ => if d < 0 then (1 : F2) else 0) ?_
      rw [Fintype.sum_prod_type, score, score, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [F2.sum_univ, ite_true, one_ne_zero, ite_false, add_zero, F2.sign_add _ 1, F2.sign_one]
      ring
    rw [this]
    split_ifs with less
    · exact iff_of_false (by decide) (not_le.2 (by linarith))
    · exact iff_of_true (by decide) (by linarith [not_lt.1 less])
  have compare (l l') : Small τ 10 fun w => loses l l' w + 1 := by
    refine (Small.table (Small.most (a := 6) (by simpa using samples) fun q => ?_) (· + 1) (by simp; omega) (by simp; omega)).mono (by decide)
    have read : Small τ 4 fun (w : (Fin n → Tuple v k × F2) × (L → Secret v)) j => w.2 (if q.2 = 0 then l else l') ((w.1 q.1).1 j) :=
      Small.pi (by have := τ.lt_two_pow_self; simp; omega) fun j =>
        Small.lookup (x := fun w : (Fin n → Tuple v k × F2) × (L → Secret v) => w.2 (if q.2 = 0 then l else l')) key (by fun_prop) (by fun_prop)
    exact (read.pair (Small.proj (f := fun w => (w.1 q.1).2) (by fun_prop))).table (fun p => ∑ j, p.1 j + p.2 + q.2)
      (by simpa using tuple) (by simp; omega)
  obtain ⟨select, small, selects⟩ := exists_selector L (Secret v) few (by simpa using Nat.pow_le_pow_right two_pos key)
  refine ⟨fun w => select (fun l => if ∀ l', loses l l' w + 1 = 1 then 1 else 0, w.2),
    (small.comp ((Small.pi few fun l => Small.all few (compare l)).pair (Small.proj (f := Prod.snd) (by fun_prop)))).mono (by decide),
    fun w l => ?_⟩
  have : Nonempty L := ⟨l⟩
  obtain ⟨top, highest⟩ := Finite.exists_max fun l => score (w.2 l) w.1
  obtain ⟨l', marked, selected⟩ := selects (fun l => if ∀ l', loses l l' w + 1 = 1 then 1 else 0, w.2) top
    (ite_eq_left fun l' => (holds ..).2 (highest l'))
  exact ⟨l', selected, (holds ..).1 (not_not.1 fun no => zero_ne_one ((ite_eq_right fun all => no (all l)).symm.trans marked))⟩

/-- A circuit that lists the key, and n further samples, give a circuit that finds it. -/
theorem not_hidden_of_lists {M M' Q : ℕ} (noise : 1 ≤ bias ν * Q) (samples : M' + 8 * (τ + 2) * Q ^ 2 * 2 ^ v ≤ M) (key : v ≤ τ)
    (tuple : r + 1 + 1 ≤ τ) (input : M * 2 ≤ 2 ^ τ) (big : 16 ≤ 2 ^ τ) (few : Fintype.card L ≤ 2 ^ τ)
    (lists : NoisyPredicate.Lists (par (r + 1) ν) v M' L ((2 ^ τ) ^ 51) (fun _ => True) ((1 / 2) ^ 4)) : ¬Hidden (r + 1) ν v M ((2 ^ τ) ^ 53) := by
  intro hidden
  obtain ⟨n, hn⟩ : ∃ n, 8 * (τ + 2) * Q ^ 2 * 2 ^ v = n := ⟨_, rfl⟩
  rw [hn] at samples
  obtain ⟨C, _, _, list, circuit, contains⟩ := lists
  obtain ⟨best, small, highest⟩ := exists_best (n := n) L key tuple (by omega) few
  let attack (c : C) (s : View v (r + 1) M) : Secret v :=
    best (fun i => (s.1 (ptE2 samples i), s.2 (ptE2 samples i)), list c (fun i => s.1 (ptE1 samples i), fun i => s.2 (ptE1 samples i)))
  have size (c : C) : HasCirc (attack c) ((2 ^ τ) ^ 53) :=
    small.comp (Small.pair (b := 51) (.proj (by fun_prop)) fun _ => (circuit c).comp_proj (by fun_prop)) big
  -- If the key is on the list, then it probably beats all the wrong keys there.
  have picks (x : Secret v) (keys : L → Secret v) (listed : ∃ l, keys l = x) :
      3 / 4 ≤ (unif (Fin n → Tuple v (r + 1) × N)).pr fun ω => Equivalent (r + 1) (best (fun i => sample ν x (ω i), keys)) x := by
    obtain ⟨l, rfl⟩ := listed
    have wrong := Law.pr_exists_le_card_mul_const (unif (Fin n → Tuple v (r + 1) × N)) (p := (1 / 2) ^ (τ + 2))
      (E := fun l' ω => ¬Equivalent (r + 1) (keys l') (keys l) ∧
        score (keys l) (fun i => sample ν (keys l) (ω i)) ≤ score (keys l') fun i => sample ν (keys l) (ω i)) fun l' => by
      by_cases same : Equivalent (r + 1) (keys l') (keys l)
      · exact Law.ex_le_const _ fun ω => (ite_eq_right fun both => both.1 same).trans_le (by positivity)
      · exact (Law.pr_mono _ fun _ => And.right).trans (wrong_key_loses same noise hn.le)
    have quarter : (Fintype.card L : ℝ) * (1 / 2) ^ (τ + 2) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ τ by exact_mod_cast few) (by positivity)).trans_eq
        (by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num)
    have fails := ((Law.pr_mono _ (E := fun ω => ¬Equivalent (r + 1) (best (fun i => sample ν (keys l) (ω i), keys)) (keys l)) fun ω no =>
      let ⟨l', eq, le⟩ := highest (fun i => sample ν (keys l) (ω i), keys) l
      ⟨l', fun same => no (by rw [eq]; exact same), le⟩).trans wrong).trans quarter
    rw [Law.pr_not] at fails
    linarith
  have finds (x : Secret v) : (1 - (1 / 2) ^ 4) * (3 / 4) ≤ (unif C).ex fun c =>
      (unif (Fin M → Tuple v (r + 1) × N)).pr fun ω => Equivalent (r + 1) (attack c (view (par (r + 1) ν) x ω)) x := by
    refine (mul_le_pr (F := fun w : (C × (Fin M' → Tuple v (r + 1) × N)) × (Fin n → Tuple v (r + 1) × N) =>
      Equivalent (r + 1) (best (fun i => sample ν x (w.2 i), list w.1.1 (view (par (r + 1) ν) x w.1.2))) x) (by norm_num)
      (contains x trivial) fun w listed => picks x _ listed).trans_eq ?_
    rw [pr_unif_prod, ex_unif_pair]
    refine ex_congr _ fun c => ?_
    exact ((pr_of_law (pt_split (C := Tuple v (r + 1) × N) samples) fun w =>
      Equivalent (r + 1) (best (fun i => sample ν x (w.2 i), list c (view (par (r + 1) ν) x w.1))) x).trans (pr_unif_prod _)).symm
  have upper := (unif C).ex_le_const fun c => (pt_swap _).ge.trans (hidden _ (size c))
  rw [Law.ex_comm] at upper
  exact absurd (((unif (Secret v)).const_le_ex finds).trans upper) (by norm_num)

end NearLinearGoldreich.Recovery
