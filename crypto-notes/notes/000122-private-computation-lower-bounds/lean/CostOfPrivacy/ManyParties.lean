import CostOfPrivacy.Sampling.Lists

/-!
# Many parties need k(k-1)n/2 triples (Section 8)

A combination of records that is too rare for the lists is fixed and written into the description. There is too little
rarity to fix everybody, and the lists of the parties that remain free compress their part of the table. A fixed party
simply has a list of one record, so the decoder is the same as for two parties.
-/

noncomputable section

namespace CostOfPrivacy

open Finset Function Filter
open Real (logb logb_mul logb_pow logb_le_logb logb_two_two_rpow logb_two_le_logb_two logb_two_natCast_nonneg
  two_rpow_logb rpow_add rpow_natCast one_le_rpow rpow_le_rpow_of_exponent_le)

namespace ManyParties

variable {k n ℓ : ℕ} {R M V : Type} {D : Correlation k R} {f : Fn k n} {π : Protocol k n R M}

/-- **Lemma 8.2(b).** Given the transcript and some records, the other parties' inputs are uniform. -/
theorem spread_likelihood (h : π.ComputesShares D f) (τ : Transcript k M) (I : Finset (Fin k))
    (v : Fin k → Record n R) : Spread ((2 ^ n) ^ #Iᶜ) (π.likelihood D τ I v) := by
  have same : DependsOn (π.likelihood D τ I v) I := dependsOn_of_forall_compl fun j hj x x' others =>
    have coalition := h.privacy (univ.erase j) (by simpa using card_erase_lt_of_mem (mem_univ j))
    Protocol.likelihood_eq (j := j) (coalition fun i hi => others i (ne_of_mem_erase hi)) (by simp) hj v
  intro x
  refine mul_le_sum_of_const (fun _ => Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
    (Fintype.piFinset fun j => if j ∈ Iᶜ then univ else {x j}) ?_ fun x' hx' => ?_
  · simp only [Fintype.card_piFinset, apply_ite card, card_singleton, prod_ite_mem, univ_inter, prod_const, card_univ,
      card_str, Nat.cast_pow, Nat.cast_ofNat, le_rfl]
  · refine ge_of_eq (same fun j hj => ?_)
    simpa [mem_coe.1 hj] using Fintype.mem_piFinset.1 hx' j

/-! ## Step 1: fixing the rare combinations -/

/-- The paper's `φ(a)`: the bits of rarity that are used up to fix `a` parties. -/
def price (k n : ℕ) (d : ℝ) (a : ℕ) : ℝ := ∑ i ∈ range a, max 0 ((k - i - 1) * n - d)

theorem price_add_le (k n : ℕ) (d : ℝ) (a b : ℕ) :
    price k n d (a + b) ≤ price k n d a + b * max 0 ((k - a - 1) * n - d) := by
  rw [price, sum_range_add, ← nsmul_eq_mul]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun i _ => max_le_max le_rfl ?_).trans_eq (by rw [card_range]))
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg n)]

theorem le_price_all (hk : 1 ≤ k) (n : ℕ) (d : ℝ) : k.choose 2 * n - (k - 1) * d ≤ price k n d k := by
  have partial_sum (a : ℕ) : a * ((k - (a + 1) / 2) * n - d) ≤ price k n d a := by
    induction a with
    | zero => simp [price]
    | succ a ih =>
      rw [price, sum_range_succ, ← price]
      push_cast
      linarith [le_max_right 0 ((k - a - 1) * n - d)]
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  rw [price, sum_range_succ, ← price, Nat.cast_choose_two]
  refine le_add_of_le_of_nonneg (le_of_eq_of_le ?_ (partial_sum a)) (le_max_left _ _)
  push_cast; ring

/-- **Inequality (8.2).** If no combination has as much rarity as it takes to fix everybody, then some set `S` can be
fixed so that each further record adds at most `w > 0` bits of rarity. We take the combination whose rarity exceeds its
price by the most. -/
theorem exists_fixed (P : Law (Fin k → V)) (Q : Fin k → Law V) {info d : ℝ}
    (plentiful : ∀ I v, P.pr (Agree I v) ≤ 2 ^ info * ∏ j ∈ I, (Q j).mass (v j)) (cheap : info < price k n d k) :
    ∃ S : Finset (Fin k), ∃ v ∈ P.support, ∃ w : ℝ, 0 < w ∧ w = (#Sᶜ - 1) * n - d ∧
      ∀ v' ∈ P.support, Agree S v v' → ∀ J, Disjoint S J →
        P.pr (Agree (S ∪ J) v') ≤ P.pr (Agree S v) * ∏ j ∈ J, 2 ^ w * (Q j).mass (v' j) := by
  have P_pos {v} (hv : v ∈ P.support) (I) : 0 < P.pr (Agree I v) := Law.pr_pos_iff.2 ⟨v, hv, fun _ _ => rfl⟩
  have Q_pos {v} (hv : v ∈ P.support) (I : Finset (Fin k)) : 0 < ∏ j ∈ I, (Q j).mass (v j) :=
    pos_of_mul_pos_right ((P_pos hv I).trans_le (plentiful I v)) (by positivity)
  let rarity (I : Finset (Fin k)) (v : Fin k → V) := logb 2 (P.pr (Agree I v)) - logb 2 (∏ j ∈ I, (Q j).mass (v j))
  obtain ⟨⟨S, v⟩, mem, best⟩ := exists_max_image (univ ×ˢ P.support) (fun p => rarity p.1 p.2 - price k n d #p.1)
    (univ_nonempty.product P.support_nonempty)
  have hv : v ∈ P.support := (mem_product.1 mem).2
  replace best (I) {v'} (hv' : v' ∈ P.support) : rarity I v' - price k n d #I ≤ rarity S v - price k n d #S :=
    best (I, v') (mem_product.2 ⟨mem_univ _, hv'⟩)
  have free : #S + #Sᶜ = k := by simp
  have w_pos : 0 < (k - #S - 1 : ℝ) * n - d := by
    by_contra! h
    have all := price_add_le k n d #S #Sᶜ
    have paid : price k n d #S ≤ rarity S v := by
      simpa [rarity, price, Law.pr_eq_one P (E := Agree ∅ v) fun _ => by simp [Agree]] using best ∅ hv
    have limited : rarity S v ≤ info := by
      have := logb_two_le_logb_two (P_pos hv S) (plentiful S v)
      rwa [logb_mul (by positivity) (Q_pos hv S).ne', logb_two_two_rpow, ← sub_le_iff_le_add] at this
    rw [free, max_eq_left h] at all
    linarith
  refine ⟨S, v, hv, _, w_pos, by rw [show (k : ℝ) = #S + #Sᶜ by exact_mod_cast free.symm]; ring,
    fun v' hv' agree J hJ => ?_⟩
  have step := price_add_le k n d #S #J
  have le := best (S ∪ J) hv'
  rw [max_eq_right w_pos.le] at step
  generalize (k - #S - 1 : ℝ) * n - d = w at step
  have two_pos : (0 : ℝ) < (2 ^ w) ^ #J := pow_pos (by positivity) _
  simp only [rarity] at le
  rw [card_union_of_disjoint hJ, prod_union hJ, prod_congr rfl fun j hj => congrArg (Q j).mass (agree (mem_coe.2 hj)),
    logb_mul (Q_pos hv S).ne' (Q_pos hv' J).ne'] at le
  rw [prod_mul_distrib, prod_const,
    ← logb_le_logb one_lt_two (P_pos hv' _) (mul_pos (P_pos hv S) (mul_pos two_pos (Q_pos hv' J))),
    logb_mul (P_pos hv S).ne' (mul_pos two_pos (Q_pos hv' J)).ne', logb_mul two_pos.ne' (Q_pos hv' J).ne', logb_pow,
    logb_two_two_rpow]
  linarith

/-! ## Steps 2 and 3: the lists of the free parties -/

/-- **Step 2.** Once `S` is fixed, the matches are spread over the table of the free parties, in the sense of the
covering lemma. -/
theorem spread_of_fixed {P : Law (Fin k → Record n R)} {Q : Fin k → Law (Record n R)} {S : Finset (Fin k)}
    {v v' : Fin k → Record n R} {w : ℝ} (hw : 0 ≤ w) (pos : 0 < P.pr (Agree S v)) (agree : Agree S v v')
    (uniform : ∀ I, (2 ^ n) ^ #Iᶜ * P.pr (fun u => Agree I v' u ∧ inputs u = inputs v') ≤ P.pr (Agree I v'))
    (common : ∀ J, Disjoint S J → P.pr (Agree (S ∪ J) v') ≤ P.pr (Agree S v) * ∏ j ∈ J, 2 ^ w * (Q j).mass (v' j))
    (I : Finset (Fin k)) :
    (2 ^ n) ^ #Sᶜ * (P.cond (Agree S v)).pr (fun u => Agree I v' u ∧ inputs u = inputs v') ≤
      ∏ j ∈ I, 2 ^ n * 2 ^ w * (if j ∈ S then Law.pure (v j) else Q j).mass (v' j) := by
  classical
  have N_nonneg (a : ℕ) : (0 : ℝ) ≤ (2 ^ n) ^ a := by positivity
  have split : #Sᶜ = #(I \ S) + #(S ∪ I \ S)ᶜ := by
    have := card_le_univ (S ∪ I \ S)
    rw [card_compl, card_compl]; rw [card_union_of_disjoint disjoint_sdiff] at *; omega
  have joint : P.pr (fun u => Agree S v u ∧ Agree I v' u ∧ inputs u = inputs v') ≤
      P.pr fun u => Agree (S ∪ I \ S) v' u ∧ inputs u = inputs v' :=
    P.pr_mono fun u ⟨fixed, free, same⟩ => by
      rw [Agree, coe_union]
      exact ⟨(fixed.trans agree.symm).union (Set.EqOn.mono (coe_subset.2 sdiff_subset) free), same⟩
  calc _ ≤ (2 ^ n) ^ #(I \ S) * ∏ j ∈ I \ S, 2 ^ w * (Q j).mass (v' j) := by
        rw [split, pow_add, mul_assoc, Law.pr_cond pos, ← mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀' pos).2 ?_) (N_nonneg _)
        exact (mul_le_mul_of_nonneg_left joint (N_nonneg _)).trans ((uniform _).trans (common _ disjoint_sdiff))
    _ ≤ _ := by
        rw [← prod_const, ← prod_mul_distrib, sdiff_eq_filter, prod_filter]
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        by_cases hj : j ∈ S
        · simpa [hj, Law.mass_pure, agree hj] using
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := n) (one_le_two (α := ℝ))) (one_le_rpow one_le_two hw)
        · simp [hj, mul_assoc]

open Real in
theorem one_add_inv_pow_le (hk : 1 ≤ k) : (1 / (2 * k) + 1 : ℝ) ^ k ≤ 2 := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  calc _ ≤ exp (1 / (2 * k)) ^ k := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) k
    _ = exp (1 / 2) := by rw [← exp_nat_mul]; congr 1; field_simp
    _ ≤ 2 := (exp_le_exp.2 half_lt_log_two.le).trans_eq (exp_log two_pos)

/-- **Step 3.** A cheap private protocol compresses part of the truth table. -/
theorem listsCompress (h : π.ComputesShares D f) (hk : 1 ≤ k)
    (cheap : maxInfo D < k.choose 2 * n - (k - 1) * logb 2 (16 * k ^ 2 * (n + ℓ + 1))) :
    ListsCompress D ℓ (k ^ 2 * 2 ^ n) f := by
  have k_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  obtain ⟨τ, Q, samples⟩ := π.exists_samples D
  obtain ⟨S, v, hv, w, w_pos, hw, common⟩ := exists_fixed _ Q samples.plentiful (cheap.trans_le (le_price_all hk n _))
  have pos : 0 < (π.given D τ).pr (Agree S v) := Law.pr_pos_iff.2 ⟨v, hv, fun _ _ => rfl⟩
  refine listsCompress_of_spread ((π.given D τ).cond (Agree S v)) (fun j => if j ∈ S then Law.pure (v j) else Q j)
    (M := (2 ^ n) ^ #Sᶜ) (θ := 2 ^ n * 2 ^ w) (t := 2 * k * (2 ^ n * 2 ^ w)) (pow_pos (by positivity) _) (by positivity)
    (by positivity) (fun _ hu => Protocol.match_of_mem_given (Law.support_cond_subset _ _ hu))
    (fun u sampled => samples.correct h.correct u fun j => ?_) (fun u hu => ?_) ?_
  · have := sampled j
    split_ifs at this
    · exact mem_singleton.1 (Law.support_pure (v j) ▸ this) ▸ samples.mem_support hv j
    · exact this
  · obtain ⟨hu, agree⟩ := (Law.mem_support_cond pos).1 hu
    exact spread_of_fixed w_pos.le pos agree (fun I => samples.spread (spread_likelihood h τ I u) _) (common u hu agree)
  · -- The table of the free parties is `16 k² (n + ℓ + 1)` times `θ`, and the lists cover half of it.
    generalize #Sᶜ = T at hw
    have table : ((2 : ℝ) ^ n) ^ T = 16 * k ^ 2 * (n + ℓ + 1) * (2 ^ n * 2 ^ w) := by
      rw [← two_rpow_logb (x := 16 * k ^ 2 * (n + ℓ + 1)) (by positivity), ← pow_mul, ← rpow_natCast 2,
        ← rpow_natCast 2, ← rpow_add two_pos, ← rpow_add two_pos, hw]
      congr 1; push_cast; ring
    have N_le : (2 : ℝ) ^ n ≤ 2 ^ n * 2 ^ w := le_mul_of_one_le_right (by positivity) (one_le_rpow one_le_two w_pos.le)
    have s_nonneg : (0 : ℝ) ≤ n + ℓ := by positivity
    rw [table]
    generalize (2 : ℝ) ^ n * 2 ^ w = θ, (n : ℝ) + ℓ = s at N_le s_nonneg
    have θ_ge : 1 ≤ θ := (one_le_pow₀ one_le_two).trans N_le
    rw [show θ / (2 * k * θ) = 1 / (2 * k) by field_simp]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) (one_add_inv_pow_le hk))
    have k_le : (k : ℝ) ≤ k * (k * θ) := le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le k_ge θ_ge)
    linarith [mul_le_mul_of_nonneg_left N_le (sq_nonneg (k : ℝ)), mul_le_mul_of_nonneg_left k_le s_nonneg,
      mul_nonneg s_nonneg (Nat.cast_nonneg k)]

end ManyParties

/-- **Theorem 8.1.** -/
theorem many_party_bound : ManyPartyBound := fun _ _ _ _ _ D hk _ short cheap =>
  (fraction_mono fun _ ⟨_, _, h⟩ => ManyParties.listsCompress h (by omega) cheap).trans
    (fraction_listsCompress D short _)

/-- Theorem 8.1 for triples. Their strings have `3 m ≤ 3 (k n)²` bits, so its logarithm is at most `5 log (k n)`. -/
theorem ManyParties.fraction_triples {k n m : ℕ} (large : 80 ≤ k * n)
    (few : m < k.choose 2 * n - 5 * k * logb 2 (k * n)) : m < (k * n) ^ 2 ∧
      fraction (fun f : Fn k n => SharesComputable (copies m (triple k)) f) ≤ 2 ^ (-(k * n : ℕ) : ℝ) := by
  have log_nonneg : 0 ≤ logb 2 (k * n) := by simpa using logb_two_natCast_nonneg (k * n)
  have lt : m < k.choose 2 * n :=
    (Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg k) log_nonneg])
  have hn : 1 ≤ n := Nat.pos_of_mul_pos_left (a := k) (by omega)
  have hk : 2 ≤ k := not_lt.1 fun h => by simp [Nat.choose_eq_zero_of_lt h] at lt
  have k_le : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have m_lt : m < (k * n) ^ 2 := lt.trans_le <| by
    rw [mul_pow]; exact Nat.mul_le_mul (Nat.choose_le_pow k 2) (Nat.le_self_pow two_ne_zero n)
  have record : 16 * k ^ 2 * (n + 3 * m + 1) ≤ (k * n) ^ 5 := by
    have : n ≤ (k * n) ^ 2 := (Nat.le_mul_of_pos_left n (by omega)).trans (Nat.le_self_pow two_ne_zero _)
    calc _ ≤ 16 * (k * n) ^ 2 * (5 * (k * n) ^ 2) := Nat.mul_le_mul (by gcongr) (by omega)
      _ = (k * n) ^ 4 * 80 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ large
  have k_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨m_lt, (many_party_bound k n (3 * m) _ _ hk hn (by simp [pow_mul]) ?_).trans ?_⟩
  · have := logb_two_le_logb_two (x := 16 * k ^ 2 * (n + 3 * m + 1)) (y := (k * n) ^ 5) (by positivity)
      (by exact_mod_cast record)
    rw [logb_pow] at this
    rw [maxInfo_triples hk]
    push_cast at this ⊢
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ k - 1)]
  · refine rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    exact_mod_cast Nat.mul_le_mul (Nat.le_self_pow two_ne_zero k) n.lt_two_pow_self.le

/-- **Corollary 8.3.** We take a union bound over the number of triples. -/
theorem triple_bound : TripleBound := by
  refine ⟨5, .of_le (bound := fun s => s ^ 2 * 2 ^ (-s : ℝ)) (by growth) ?_⟩
  filter_upwards [eventually_ge_atTop 80]
  rintro _ large k n rfl
  let few := (range ((k * n) ^ 2)).filter fun m : ℕ => m < k.choose 2 * n - 5 * k * logb 2 (k * n)
  refine (fraction_mono fun f h => ?_).trans <|
    (Law.pr_exists_mem_le_card_mul _ few fun m hm => (ManyParties.fraction_triples large (mem_filter.1 hm).2).2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans (card_range _).le) (by positivity))
  simp only [not_forall, not_le] at h
  obtain ⟨m, computable, lt⟩ := h
  exact ⟨m, mem_filter.2 ⟨mem_range.2 (ManyParties.fraction_triples large lt).1, lt⟩, computable⟩

/-- For large `k`, the terms `k n / 2` and `C k log (k n)` are each at most `η k² n / 2`. -/
theorem triple_leading_term : TripleLeadingTerm := by
  intro c hc
  obtain ⟨C, bound⟩ := triple_bound
  obtain ⟨η, pos, rfl⟩ : ∃ η, 0 < η ∧ c = 1 / 2 - η := ⟨1 / 2 - c, by linarith, by ring⟩
  refine ⟨⌈1 / η⌉₊, bound.mono ?_⟩
  filter_upwards [(by growth : ∀ᶠ s : ℕ in atTop, 2 * C * logb 2 s ≤ η * s)]
  rintro _ log_le k n rfl f bound large m computable
  refine le_trans ?_ (bound m computable)
  rw [Nat.ceil_le, div_le_iff₀ pos] at large
  rw [Nat.cast_choose_two]
  push_cast at log_le
  linarith [mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left large (by positivity : (0 : ℝ) ≤ k * n)]

end CostOfPrivacy
