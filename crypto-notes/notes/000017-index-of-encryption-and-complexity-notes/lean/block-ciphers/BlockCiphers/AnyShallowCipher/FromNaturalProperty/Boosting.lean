import BlockCiphers.AnyShallowCipher.FromNaturalProperty.BoostingCircuit

/-! Smooth boosting turns a weak learner into one circuit that has small error for every key. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open Filter Pke Pke.Keys Classical

theorem sample {I X : Type} [Fintype I] [Fintype X] [Nonempty X] {K T m : ℕ} (hK : 0 < K) (g : I → X → ℝ) (b : ∀ i x, |g i x| ≤ K)
    (hI : Fintype.card I ≤ 2 ^ T) (hm : 32 * K ^ 2 * (T + 4) ≤ m) :
    ∃ xs : Fin m → X, ∀ i, |∑ q, g i (xs q) - m * (unif X).ex (g i)| ≤ m / 2 := by
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have low (f : X → ℝ) (bf : ∀ x, |f x| ≤ K) : Rare (1 + (T + 1) + 1) fun xs : Fin m → X => ∑ q, f (xs q) + m / 2 < m * (unif X).ex f := by
    have := rare_sum_add_lt (ι := Fin m) (N := fun x => f x + K) (L := 2 * K) (k := (unif X).ex f + K) (a := m / 2) (T := 1 + (T + 1) + 1)
      (by positivity) (fun x => by have := abs_le.1 (bf x); linarith) (fun x => by have := abs_le.1 (bf x); linarith)
      (by rw [Law.ex_add, Law.ex_const]) (by positivity) (by
        have h : ((32 * K ^ 2 * (T + 4) : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hm
        have M : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have := mul_le_mul_of_nonneg_left h M
        push_cast at this ⊢
        simp only [Fintype.card_fin]
        nlinarith)
    refine this.mono fun xs hx => ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have all := Rare.exists_mem (T := 1) (k := T + 1) Finset.univ (by rw [Finset.card_univ, pow_succ]; omega)
    (Q := fun (i : I) (xs : Fin m → X) => (∑ q, g i (xs q) + m / 2 < m * (unif X).ex (g i)) ∨
      ∑ q, (fun x => -g i x) (xs q) + m / 2 < m * (unif X).ex fun x => -g i x)
    fun i _ => (low (g i) (b i)).or (low _ fun x => by rw [abs_neg]; exact b i x)
  obtain ⟨xs, hx⟩ := exists_not_of_rare all
  refine ⟨xs, fun i => ?_⟩
  have := not_or.1 fun h => hx ⟨i, Finset.mem_univ i, h⟩
  simp only [Law.ex_neg, Finset.sum_neg_distrib, not_lt] at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

variable {X Ky J R : Type} [Fintype X] [Nonempty X] [Pke.Bits X] [Fintype Ky] [Fintype J] [Fintype R] [Nonempty R]

/-- Weak learning against every dense measure. -/
def WeakLearner (T : Ky → X → F2) (h : J × R → (X → F2) × X → F2 × F2) (E Q : ℕ) : Prop :=
  ∀ key (μ : X → ℝ), (∀ x, 0 ≤ μ x) → (∀ x, μ x ≤ 1) → 1 / (E : ℝ) ≤ (unif X).ex μ →
    1 / (Q : ℝ) ≤ (unif R).pr fun ρ => ∃ j, 1 / (Q : ℝ) ≤ (unif X).ex fun x => μ x * ((sg (T key x) * hv (h (j, ρ) (T key, x)) : ℤ) : ℝ)

def tt (U : ℕ) : ℕ := (4 * U) ^ 2
def lam (U : ℕ) : ℕ := U + tt U * U + U
def mm (U : ℕ) : ℕ := 32 * (4 * U) ^ 2 * (lam U + 4)
def pool (U : ℕ) : ℕ := 2 * U * (1 + lam U)
def bb (U : ℕ) : ℕ := mm U * (4 * U) + tt U + 4 * U + 2
def cc (U : ℕ) : ℕ := (4 * bb U + 2) ^ 2 * (8 * (2 * bb U + 2) + 8)
def boostedSize (U : ℕ) : ℕ := tt U * ((mm U + 1) * ((U * pool U + 1) * ((mm U + 1) * (U + 7 * cc U)))) + cc U

theorem boost {T : Ky → X → F2} {h : J × R → (X → F2) × X → F2 × F2} {E U : ℕ} (U0 : 0 < U) (hh : ∀ c, HasCirc (h c) U)
    (hKy : Fintype.card Ky ≤ 2 ^ U) (hC : Fintype.card (Option (J × R)) ≤ 2 ^ U) (hJ : Fintype.card J ≤ U) (weak : WeakLearner T h E U) :
    ∃ A : (X → F2) × X → F2, HasCirc A (boostedSize U) ∧ ∀ key, (unif X).pr (fun x => A (T key, x) ≠ T key x) ≤ 1 / (E : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * U := ⟨_, rfl⟩
  have K0 : 0 < K := by omega
  have KR : (0 : ℝ) < K := Nat.cast_pos.2 K0
  have UR : (0 : ℝ) < U := Nat.cast_pos.2 U0
  let H (key : Ky) (o : Option (J × R)) (x : X) : ℤ := o.elim 0 fun c => hv (h c (T key, x))
  let W (key : Ky) (hist : Fin (tt U) → Option (J × R)) (x : X) : ℤ := wt K (sg (T key x) * ∑ i, H key (hist i) x)
  let g (i : (Ky × (Fin (tt U) → Option (J × R))) × Option (J × R)) (x : X) : ℝ := (W i.1.1 i.1.2 x * (sg (T i.1.1 x) * H i.1.1 i.2 x) : ℤ)
  have c1 : Fintype.card (Ky × (Fin (tt U) → Option (J × R))) ≤ 2 ^ (U + tt U * U) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, mul_comm (tt U), pow_mul]
    exact Nat.mul_le_mul hKy (Nat.pow_le_pow_left hC _)
  have bH (key o x) : |sg (T key x) * H key o x| ≤ 1 := by
    cases o with
    | none => simp [H]
    | some c => exact abs_sh _ _
  obtain ⟨xs, hxs⟩ := sample (m := mm U) (T := lam U) K0 g (fun i x => by
      have := abs_term K (sg (T i.1.1 x) * ∑ j, H i.1.1 (i.1.2 j) x) _ (bH i.1.1 i.2 x)
      simp only [g, W]
      exact_mod_cast this)
    (by rw [Fintype.card_prod, lam, pow_add]; exact Nat.mul_le_mul c1 hC) (by rw [hK]; exact le_rfl)
  let Good (i : Ky × (Fin (tt U) → Option (J × R))) (ρ : R) : Prop := ∃ j, 4 ≤ (unif X).ex (g (i, some (j, ρ)))
  obtain ⟨ρs, hρ⟩ := exists_not_of_rare (Rare.exists_mem (T := 1) (k := lam U) Finset.univ
    (by rw [Finset.card_univ]; exact c1.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
    (Q := fun (i : Ky × (Fin (tt U) → Option (J × R))) (ρs : Fin (pool U) → R) =>
      (K : ℝ) / E ≤ (unif X).ex (fun x => (W i.1 i.2 x : ℝ)) ∧ ∀ a, ¬Good i (ρs a)) fun i _ => by
    by_cases dense : (K : ℝ) / E ≤ (unif X).ex fun x => (W i.1 i.2 x : ℝ)
    · have wk := weak i.1 (fun x => 1 / K * (W i.1 i.2 x : ℝ))
        (fun x => mul_nonneg (by positivity) (by exact_mod_cast wt_nonneg _ _))
        (fun x => by rw [one_div, inv_mul_le_iff₀ KR, mul_one]; exact_mod_cast wt_le _ _)
        (by rw [Law.ex_const_mul, one_div (K : ℝ), le_inv_mul_iff₀ KR, mul_one_div]; exact dense)
      have wk' : 1 / (U : ℝ) ≤ (unif R).pr (Good i) := wk.trans (Law.pr_mono _ fun ρ ⟨j, hj⟩ => ⟨j, by
        simp only [mul_assoc] at hj
        rw [Law.ex_const_mul, one_div (K : ℝ), le_inv_mul_iff₀ KR, hK] at hj
        refine le_trans (le_of_eq ?_) (hj.trans (le_of_eq (congrArg _ (funext fun x => ?_))))
        · push_cast; field_simp
        · simp only [g, H, Option.elim]; push_cast; rfl⟩)
      refine (rare_card_le (ι := Fin (pool U)) (t := 0) U0 wk' (by rw [Fintype.card_fin]; exact le_rfl)).mono fun ρs hx => ?_
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a _ => hx.2 a
    · exact rare_of_forall_not _ fun _ hx => dense hx.1)
  let l : List (J × R) := (Finset.univ : Finset (J × Fin (pool U))).toList.map fun u => (u.1, ρs u.2)
  have ll : l.length ≤ U * pool U := by simpa [l] using Nat.mul_le_mul_right _ hJ
  obtain ⟨w, hw, hw'⟩ : ∃ w, 2 * bb U + 1 ≤ 2 ^ w ∧ cost w ≤ cc U := by
    refine ⟨(2 * bb U + 1).log2 + 1, Nat.lt_log2_self.le, ?_⟩
    have a := Nat.log2_self_le (n := 2 * bb U + 1) (by omega)
    have b : (2 * bb U + 1).log2 < 2 ^ (2 * bb U + 1).log2 := Nat.lt_two_pow_self
    rw [cost, mul_comm 2, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by rw [pow_succ]; omega) _) (by omega)
  obtain ⟨Wd⟩ := exists_words hw
  have num := vote_num (Wd := Wd) (K := K) xs l (t := tt U) hh (by unfold bb; omega) (by unfold bb; omega) (by rw [hK]; unfold bb; omega)
    (by unfold bb; omega)
  refine ⟨_, (num.bit fun z => if 0 < z then 0 else 1).mono ?_, fun key => ?_⟩
  · unfold boostedSize; gcongr
  let vt := vote K h xs l (T key)
  let pk (i : ℕ) := pick K h xs l (T key) fun q => vt i (xs q)
  have succ (i x) : vt (i + 1) x = vt i x + H key (pk i) x := rfl
  have hist (i) (hi : i ≤ tt U) : ∃ hist : Fin (tt U) → Option (J × R), ∀ x, ∑ j, H key (hist j) x = vt i x := by
    refine ⟨fun j => if j.val < i then pk j else none, fun x => ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j => H key (if j < i then pk j else none) x)]
    have a (n) : ∑ j ∈ Finset.range n, H key (pk j) x = vt n x := by
      induction n with
      | zero => simp [vt, vote]
      | succ n ih => rw [Finset.sum_range_succ, ih, succ]
    rw [← a, ← Finset.sum_subset (Finset.range_subset_range.2 hi) fun j _ hj => by rw [ite_eq_right (by simpa using hj)]; rfl]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
  have est (i) (hi : i ≤ tt U) (c : J × R) : |((score K h xs (T key) (fun q => vt i (xs q)) c : ℤ) : ℝ) -
      mm U * (unif X).ex fun x => ((wt K (sg (T key x) * vt i x) * (sg (T key x) * H key (some c) x) : ℤ) : ℝ)| ≤ mm U / 2 := by
    obtain ⟨hs, e⟩ := hist i hi
    have := hxs ((key, hs), some c)
    simp only [g, W, e] at this
    refine le_of_eq_of_le ?_ this
    unfold score; push_cast; rfl
  have m0 : (0 : ℝ) < mm U := Nat.cast_pos.2 (by unfold mm; positivity)
  have stop : ∃ i ≤ tt U, pk i = none := by
    by_contra no
    have step (i) (hi : i ≤ tt U) : (4 : ℝ) * i ≤ (unif X).ex fun x => ((pot K (sg (T key x) * vt i x) : ℤ) : ℝ) := by
      induction i with
      | zero => simp [vt, vote, pot]
      | succ i ih =>
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e => no ⟨i, by omega, e⟩
        have gd : 7 * (mm U : ℤ) ≤ 2 * score K h xs (T key) (fun q => vt i (xs q)) c := by simpa using List.find?_some hc
        have gd' : 7 * (mm U : ℝ) ≤ 2 * ((score K h xs (T key) (fun q => vt i (xs q)) c : ℤ) : ℝ) := by exact_mod_cast gd
        have e := (abs_le.1 (est i (by omega) c)).2
        have three : (3 : ℝ) ≤ (unif X).ex fun x => ((wt K (sg (T key x) * vt i x) * (sg (T key x) * H key (some c) x) : ℤ) : ℝ) :=
          le_of_mul_le_mul_left (by linarith) m0
        have := (unif X).ex_mono (φ := fun x => 2 * ((wt K (sg (T key x) * vt i x) * (sg (T key x) * H key (some c) x) : ℤ) : ℝ))
          (ψ := fun x => ((pot K (sg (T key x) * vt (i + 1) x) : ℤ) : ℝ) - ((pot K (sg (T key x) * vt i x) : ℤ) : ℝ) + 2) fun x => by
            rw [succ, hc, mul_add]
            exact_mod_cast pot_step K _ _ (bH key (some c) x)
        rw [Law.ex_const_mul, Law.ex_add, Law.ex_sub, Law.ex_const] at this
        have := ih (by omega)
        push_cast
        linarith
    have a := step _ le_rfl
    have b := (unif X).ex_le_const (φ := fun x => ((pot K (sg (T key x) * vt (tt U) x) : ℤ) : ℝ)) (c := K * K + K)
      fun x => by exact_mod_cast pot_le K _
    have : ((tt U : ℕ) : ℝ) = K * K := by rw [tt, ← hK]; push_cast; ring
    have : (1 : ℝ) ≤ K := by exact_mod_cast K0
    nlinarith
  obtain ⟨i, hi, none'⟩ := stop
  have frozen (d) : vt (i + d) = vt i := by
    induction d with
    | zero => rfl
    | succ d ih =>
      funext x
      have : pk (i + d) = none := by simp only [pk, ih]; exact none'
      rw [← add_assoc, succ, this, ih]; simp [H]
  have sparse : (unif X).ex (fun x => (wt K (sg (T key x) * vt i x) : ℝ)) ≤ K / E := by
    obtain ⟨hs, e⟩ := hist i hi
    by_contra dense
    have : ¬∀ a, ¬Good (key, hs) (ρs a) := fun all => hρ ⟨(key, hs), Finset.mem_univ _, by simp only [W, e]; exact (not_le.1 dense).le, all⟩
    obtain ⟨a, ha⟩ := not_forall.1 this
    obtain ⟨j, hj⟩ := not_not.1 ha
    have mem : (j, ρs a) ∈ l := List.mem_map.2 ⟨(j, a), by simp, rfl⟩
    have bad : ¬7 * (mm U : ℤ) ≤ 2 * score K h xs (T key) (fun q => vt i (xs q)) (j, ρs a) := by
      simpa using List.find?_eq_none.1 none' _ mem
    have bad' : 2 * ((score K h xs (T key) (fun q => vt i (xs q)) (j, ρs a) : ℤ) : ℝ) < 7 * (mm U : ℝ) := by exact_mod_cast not_le.1 bad
    have e' := (abs_le.1 (est i hi (j, ρs a))).1
    simp only [g, W, e] at hj
    have := mul_le_mul_of_nonneg_left hj m0.le
    linarith
  have fin : vt (tt U) = vt i := by rw [← frozen (tt U - i), Nat.add_sub_cancel' hi]
  refine le_of_mul_le_mul_left ?_ KR
  rw [mul_one_div, Law.pr_eq, ← Law.ex_const_mul]
  refine ((unif X).ex_mono fun x => ?_).trans sparse
  have e : vote K h xs l (T key) (tt U) x = vt i x := congrFun fin x
  simp only [e]
  by_cases ne : (if 0 < vt i x then (0 : F2) else 1) ≠ T key x
  · rw [ite_eq_left ne]
    have : sg (T key x) * vt i x ≤ 0 := by
      rcases f2 (T key x) with z | z <;> rw [z] at ne ⊢ <;> by_cases p : 0 < vt i x <;> simp [p, sg] at ne ⊢ <;> omega
    rw [mul_one, show wt K (sg (T key x) * vt i x) = K by unfold wt; omega]; simp
  · rw [ite_eq_right ne, mul_zero]; exact_mod_cast wt_nonneg _ _
end BlockCiphers.AnyShallowCipher
