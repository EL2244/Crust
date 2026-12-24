import ParityInterpolation.Games.Instances
import ParityInterpolation.Games.Sampling

/-!
# Doubling the depth (Lemma 6.4)

Solve the lower half at every position, label the position with its lists, and solve the upper half. Lengths multiply, and
so do quotas.

Here the index of a grade is its number of factors. So grade 0 is the paper's short grade `*`, grade `t + 1` is its long grade
`t`, and the grades `f` and `g` always combine to `f + g`.
-/

namespace ParityInterpolation

open Finset Real

variable {V Λ : Type} [Fintype Λ] [DecidableEq Λ] {J : ℕ}

/-- The quota of the short list is 1, and each further factor doubles the quota of a long list. -/
noncomputable def quota (ρ : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else 2 ^ k * ρ

/-- The label `l` is on the new list of grade `f + g` if `(l, g)` is on the upper list of grade `f`. -/
def combine (M : Fin J → Finset (Λ × Fin J)) (k : Fin J) : Finset Λ :=
  {l | ∃ f g : Fin J, f.val + g.val = k.val ∧ (l, g) ∈ M f}

/-! ## Why quotas multiply -/

/-- The quotas are large enough that a fraction `ε` of them pays for sampling, and a list with `J` factors would have a quota
above `s`, so that it can be dropped. -/
structure QuotasSuffice (s J : ℕ) (ε ρ : ℝ) : Prop where
  s_pos : 0 < s
  J_pos : 0 < J
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  sampling : 6 * J * log (2 * s) ≤ ε ^ 2 * ρ
  top : s < 2 ^ J * ((1 - ε) * ρ)

namespace QuotasSuffice

variable {s f g : ℕ} {ε ρ : ℝ} (h : QuotasSuffice s J ε ρ)
include h

theorem half_le_log : 1 / 2 ≤ log (2 * s) :=
  calc (1 / 2 : ℝ) ≤ log 2 := le_trans (by norm_num) (one_sub_inv_le_log_of_pos two_pos)
    _ ≤ log (2 * s) := log_le_log two_pos (by linarith [(Nat.one_le_cast.2 h.s_pos : (1 : ℝ) ≤ s)])

theorem one_le_J : (1 : ℝ) ≤ J := Nat.one_le_cast.2 h.J_pos

theorem ρ_pos : 0 < ρ :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by nlinarith [h.half_le_log, h.one_le_J]) h.sampling) (sq_nonneg ε)

theorem le_slack (long : g ≠ 0) : 6 * J * log (2 * s) ≤ ε * quota ρ g := by
  rw [quota, ite_eq_right long]
  refine h.sampling.trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.ε_le.trans (one_le_pow₀ one_le_two)) h.ρ_pos.le) h.ε_pos.le

theorem slack_pos (long : g ≠ 0) : 0 < ε * quota ρ g :=
  lt_of_lt_of_le (by nlinarith [h.half_le_log, h.one_le_J]) (h.le_slack long)

/-- A quota of grade `f + g`, sampled at the rate for grade `g`, is far below the quota of grade `f`. -/
theorem sampled_le (hf : f ≠ 0) (hg : g ≠ 0) :
    quota ((1 - ε) * ρ) (f + g) * (log (2 * s) / (ε * quota ρ g)) ≤ ε * quota ρ f / (6 * J) := by
  have := h.ρ_pos
  have := h.ε_pos
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 h.J_pos
  have nonneg : 0 ≤ J * log (2 * s) := mul_nonneg J_pos.le (by linarith [h.half_le_log])
  have key : (1 - ε) * log (2 * s) / ε ≤ ε * ρ / (6 * J) := by
    rw [div_le_div_iff₀ h.ε_pos (by positivity)]
    linarith [h.sampling, mul_nonneg h.ε_pos.le nonneg]
  simp only [quota, ite_eq_right hf, ite_eq_right hg, ite_eq_right (show f + g ≠ 0 by omega), pow_add]
  calc _ = 2 ^ f * ((1 - ε) * log (2 * s) / ε) := by field_simp
    _ ≤ 2 ^ f * (ε * ρ / (6 * J)) := by gcongr
    _ = _ := by ring

/-- If the combined lists miss `H`, then the upper list of grade `f` has few labels of `H` in grade `g`. -/
theorem few_of_missed {H : Finset Λ} (small : #H ≤ s) {M : Fin J → Finset (Λ × Fin J)}
    (missed : ¬Catches (fun k : Fin J => quota ((1 - ε) * ρ) k) (combine M) H) (f g : Fin J) :
    #{l ∈ H | (l, g) ∈ M f} < quota ((1 - ε) * ρ) (f + g) := by
  by_cases kept : f.val + g.val < J
  · refine lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun l hl => ?_)) (not_le.1 (not_exists.1 missed ⟨_, kept⟩))
    exact mem_inter.2 ⟨(mem_filter.1 hl).1, mem_filter.2 ⟨mem_univ _, f, g, rfl, (mem_filter.1 hl).2⟩⟩
  · have := h.J_pos
    rw [quota, ite_eq_right (by omega)]
    exact (Nat.cast_le.2 ((card_filter_le ..).trans small)).trans_lt <| h.top.trans_le <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (not_lt.1 kept)) (mul_nonneg (sub_nonneg.2 h.ε_le) h.ρ_pos.le)

end QuotasSuffice

/-- **Quotas multiply** (Section 3.3). Let the lower lists `L u` of `s` middle positions all catch `H`, and let the upper lists
`M` catch every set that has a label of each of these positions. Then the combined lists catch `H`. -/
theorem quotas_multiply {s : ℕ} {ε ρ : ℝ} (h : QuotasSuffice s J ε ρ) {H : Finset Λ} (smallH : #H ≤ s) {Z : Finset V}
    (smallZ : #Z ≤ s) {L : V → Fin J → Finset Λ} {M : Fin J → Finset (Λ × Fin J)}
    (lower : ∀ u ∈ Z, Catches (fun g : Fin J => quota ρ g) (L u) H)
    (upper : ∀ H', (∀ u ∈ Z, ∃ x ∈ H', x.1 ∈ L u x.2) → Catches (fun f : Fin J => quota ρ f) M H') :
    Catches (fun k : Fin J => quota ((1 - ε) * ρ) k) (combine M) H := by
  by_contra missed
  have few := h.few_of_missed smallH missed
  have log_ge := h.half_le_log
  let short : Fin J := ⟨0, h.J_pos⟩
  -- Sample the labels of `H` in each long grade, except for those on the short upper list.
  let rate (g : Fin J) : ℝ := if g.val = 0 then 0 else log (2 * s) / (ε * quota ρ g)
  have rate_nonneg (g) : 0 ≤ rate g := by
    unfold rate
    split_ifs with long
    exacts [le_rfl, div_nonneg (by linarith) (h.slack_pos long).le]
  have rate_le (g) : rate g ≤ 1 := by
    unfold rate
    split_ifs with long
    exacts [zero_le_one, (div_le_one (h.slack_pos long)).2 (le_trans (by nlinarith [h.one_le_J]) (h.le_slack long))]
  have expected (P : Λ × Fin J → Prop) [DecidablePred P] :
      ∑ x ∈ H ×ˢ univ with P x, rate x.2 = ∑ g, #{l ∈ H | P (l, g)} * rate g := by
    rw [sum_filter, sum_product_right]
    exact sum_congr rfl fun g _ => by rw [← sum_filter]; simp
  -- A middle position that needs a long list still has many labels to sample from.
  have heavy (u) (hu : u ∈ {u ∈ Z | H ∩ L u short = ∅}) :
      log (2 * s) ≤ ∑ x ∈ H ×ˢ univ with x.1 ∈ L u x.2 ∧ x ∉ M short, rate x.2 := by
    obtain ⟨g, caught⟩ := lower u (mem_filter.1 hu).1
    have long : g.val ≠ 0 := fun zero => by
      obtain rfl : g = short := Fin.ext zero
      norm_num [(mem_filter.1 hu).2, quota, zero] at caught
    have split : #(H ∩ L u g) ≤ #{l ∈ H | l ∈ L u g ∧ (l, g) ∉ M short} + #{l ∈ H | (l, g) ∈ M short} :=
      (card_le_card fun l => by simp only [mem_inter, mem_union, mem_filter]; tauto).trans (card_union_le ..)
    have many : ε * quota ρ g ≤ #{l ∈ H | l ∈ L u g ∧ (l, g) ∉ M short} := by
      have listed := few short g
      have split := (Nat.cast_le (α := ℝ)).2 split
      rw [show short.val + g.val = g.val from zero_add _] at listed
      simp only [quota, ite_eq_right long, Nat.cast_add] at caught listed split ⊢
      linarith
    rw [expected]
    refine le_trans ?_ (single_le_sum (fun g _ => mul_nonneg (Nat.cast_nonneg _) (rate_nonneg g)) (mem_univ g))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right many (rate_nonneg g))
    simp only [rate, ite_eq_right long]
    exact (mul_div_cancel₀ _ (h.slack_pos long).ne').symm
  -- A long upper list expects few members of the sample.
  have light (f : Fin J) (hf : f ∈ ({f | f.val ≠ 0} : Finset (Fin J))) :
      6 * ∑ x ∈ H ×ˢ univ with x ∈ M f, rate x.2 ≤ ε * quota ρ f := by
    have long := (mem_filter.1 hf).2
    have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 h.J_pos
    have each (g) : #{l ∈ H | (l, g) ∈ M f} * rate g ≤ ε * quota ρ f / (6 * J) := by
      refine (mul_le_mul_of_nonneg_right (few f g).le (rate_nonneg g)).trans ?_
      unfold rate
      split_ifs with hg
      exacts [(mul_zero _).trans_le (div_nonneg (h.slack_pos long).le (by positivity)), h.sampled_le long hg]
    rw [expected]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => each g) (by norm_num)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨S, meets, sparse⟩ := exists_sample (fun x : Λ × Fin J => rate x.2) (fun _ => rate_nonneg _) (fun _ => rate_le _)
    h.s_pos _ ((card_filter_le ..).trans smallZ) _ heavy _ _ _ light fun f hf => by
      have : (#{f : Fin J | f.val ≠ 0} : ℝ) ≤ J := Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin J))
      linarith [h.le_slack (mem_filter.1 hf).2, h.one_le_J, mul_le_mul_of_nonneg_left log_ge (Nat.cast_nonneg J)]
  -- With all of `H` in the short grade, the sample has a label of each middle position. So it is caught.
  obtain ⟨f, caught⟩ := upper (H ×ˢ {short} ∪ {x ∈ S | x.1 ∈ H ∧ x ∉ M short}) fun u hu => by
    obtain empty | ⟨l, hl⟩ := (H ∩ L u short).eq_empty_or_nonempty
    · obtain ⟨x, hx, inS⟩ := meets u (mem_filter.2 ⟨hu, empty⟩)
      simp only [mem_filter, mem_product] at hx
      exact ⟨x, mem_union_right _ (mem_filter.2 ⟨inS, hx.1.1, hx.2.2⟩), hx.2.1⟩
    · exact ⟨(l, short), mem_union_left _ (mem_product.2 ⟨(mem_inter.1 hl).1, mem_singleton_self _⟩), (mem_inter.1 hl).2⟩
  -- But no upper list has its quota of it.
  have count : quota ρ f ≤ #{l ∈ H | (l, short) ∈ M f} + #({x ∈ S | x.1 ∈ H ∧ x ∉ M short} ∩ M f) := by
    rw [← Nat.cast_add]
    refine caught.trans (Nat.cast_le.2 ?_)
    rw [union_inter_distrib_right]
    refine (card_union_le ..).trans (Nat.add_le_add_right (le_trans (card_le_card ?_) (card_image_le (f := (·, short)))) _)
    rintro ⟨l, g⟩ hx
    simp only [mem_inter, mem_product, mem_singleton] at hx
    obtain ⟨⟨inH, rfl⟩, inM⟩ := hx
    exact mem_image_of_mem _ (mem_filter.2 ⟨inH, inM⟩)
  have listed : #{l ∈ H | (l, short) ∈ M f} < quota ((1 - ε) * ρ) f := few f short
  by_cases zero : f.val = 0
  · obtain rfl : f = short := Fin.ext zero
    rw [show {x ∈ S | x.1 ∈ H ∧ x ∉ M short} ∩ M short = ∅ by ext; simp] at count
    simp only [quota, ite_eq_left zero, card_empty, Nat.cast_zero] at count listed
    linarith
  · have sampled : (#({x ∈ S | x.1 ∈ H ∧ x ∉ M short} ∩ M f) : ℝ) < ε * quota ρ f :=
      (Nat.cast_le.2 (card_le_card fun x => by simp +contextual)).trans_lt (sparse f (mem_filter.2 ⟨mem_univ _, zero⟩))
    simp only [quota, ite_eq_right zero] at count listed sampled
    linarith

/-! ## The algorithm -/

variable [Fintype V]

/-- The upper half, given the answer `below u` for the lower half at each position `u`. Its labels are the pairs of a label and
a grade, with weights so scaled that all the lists of a position together weigh at most 1. -/
def upperInstance (T : Fin J → ℕ) (I : Instance V Λ) (below : V → Answer (Fin J) Λ) : Instance V (Λ × Fin J) where
  root := I.root
  weight x := I.weight x.1 / (J * T x.2 : ℕ)
  won := {u | below u = none}
  labels u := {x | x.1 ∈ (below u).getD (fun _ => ∅) x.2}

/-- `A` solves the lower half at every position, and `A'` solves the upper half. -/
def doubleDepth (T : Fin J → ℕ) (A : Solver V (Fin J) Λ) (A' : Solver V (Fin J) (Λ × Fin J)) : Solver V (Fin J) Λ :=
  fun I => (A' (upperInstance T I fun u => A { I with root := u })).map combine

variable {G : Arena V} {s m : ℕ} {j : Fin J → ℝ} {T T' : Fin J → ℕ} {A : Solver V (Fin J) Λ} {I : Instance V Λ}

omit [Fintype Λ] [DecidableEq Λ] [Fintype V] in
theorem Instance.Valid.at (h : I.Valid) (u : V) : Valid { I with root := u } := ⟨h.nonneg, h.le_one, h.leaf⟩

theorem upperInstance_valid (hA : Solves G s m j T A) (pos : ∀ g, 0 < T g) (hI : I.Valid) :
    (upperInstance T I fun u => A { I with root := u }).Valid where
  nonneg x := div_nonneg (hI.nonneg _) (Nat.cast_nonneg _)
  le_one x := (div_le_self (hI.nonneg _) (Nat.one_le_cast.2 (Nat.mul_pos x.2.pos (pos _)))).trans (hI.le_one _)
  leaf u open' := by
    obtain ⟨L, eq⟩ := Option.ne_none_iff_exists'.1 fun eq => open' (mem_filter.2 ⟨mem_univ u, eq⟩)
    have each (g : Fin J) : ∑ l ∈ L g, I.weight l / (J * T g : ℕ) ≤ 1 / J := by
      have J_pos : (0 : ℚ) < J := Nat.cast_pos.2 g.pos
      rw [← sum_div, Nat.cast_mul, div_le_div_iff₀ (mul_pos J_pos (Nat.cast_pos.2 (pos g))) J_pos, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hA.length (hI.at u) eq g) J_pos.le
    calc _ = ∑ g, ∑ l ∈ L g, I.weight l / (J * T g : ℕ) := by
          simp only [upperInstance, eq, Option.getD_some]
          rw [sum_filter, Fintype.sum_prod_type_right]
          exact sum_congr rfl fun g _ => by rw [← sum_filter]; simp
      _ ≤ ∑ _g : Fin J, (1 / J : ℚ) := sum_le_sum fun g _ => each g
      _ ≤ 1 := by simpa using mul_inv_le_one (a := (J : ℚ))

omit [Fintype V] in
/-- **Lengths multiply.** -/
theorem combine_length {w : Λ → ℚ} (nonneg : ∀ l, 0 ≤ w l) (pos : ∀ g, 0 < T g) {M : Fin J → Finset (Λ × Fin J)}
    (upper : ∀ f, ∑ x ∈ M f, w x.1 / (J * T x.2 : ℕ) ≤ T f)
    (room : ∀ f g k : Fin J, f.val + g.val = k.val → J ^ 3 * (T f * T g) ≤ T' k) (k : Fin J) :
    ∑ l ∈ combine M k, w l ≤ T' k := by
  have J_pos : (0 : ℚ) < J := Nat.cast_pos.2 k.pos
  have product (f g : Fin J) : ∑ l with (l, g) ∈ M f, w l ≤ T f * (J * T g : ℕ) := by
    rw [← div_le_iff₀ (Nat.cast_pos.2 (Nat.mul_pos k.pos (pos g))), sum_div,
      ← sum_image (g := (·, g)) (f := fun x => w x.1 / (J * T x.2 : ℕ)) fun _ _ _ _ h => (Prod.mk.inj h).1]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun l hl => (mem_filter.1 hl).2) fun _ _ _ =>
      div_nonneg (nonneg _) (Nat.cast_nonneg _)).trans (upper f)
  have each (x : Fin J × Fin J) : ∑ l with x.1.val + x.2.val = k.val ∧ (l, x.2) ∈ M x.1, w l ≤ T' k / (J * J) := by
    by_cases eq : x.1.val + x.2.val = k.val
    · simp only [eq, true_and]
      refine (product x.1 x.2).trans ((le_div_iff₀ (by positivity)).2 (le_trans (le_of_eq ?_) (Nat.cast_le.2 (room _ _ _ eq))))
      push_cast
      ring
    · simpa [eq] using div_nonneg (Nat.cast_nonneg (T' k)) (mul_pos J_pos J_pos).le
  refine le_trans (sum_le_sum_of_covered nonneg _ fun l hl => ?_) ((sum_le_sum fun x _ => each x).trans_eq ?_)
  · obtain ⟨f, g, h⟩ := (mem_filter.1 hl).2
    exact ⟨(f, g), mem_filter.2 ⟨mem_univ _, h⟩⟩
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-- **Lemma 6.4.** Twice the depth costs a fraction `ε` of the long quotas, and the lengths multiply. -/
theorem Solves.doubleDepth {ε ρ : ℝ} {A' : Solver V (Fin J) (Λ × Fin J)} (hA : Solves G s m (fun g : Fin J => quota ρ g) T A)
    (hA' : Solves G s m (fun g : Fin J => quota ρ g) T A') (h : QuotasSuffice s J ε ρ) (pos : ∀ g, 0 < T g)
    (room : ∀ f g k : Fin J, f.val + g.val = k.val → J ^ 3 * (T f * T g) ≤ T' k) :
    Solves G s (m + m) (fun k : Fin J => quota ((1 - ε) * ρ) k) T' (doubleDepth T A A') where
  won hI eq bob := hA'.won (upperInstance_valid hA pos hI) (Option.map_eq_none_iff.1 eq) <|
    bob.split.mono fun u below won => hA.won (hI.at u) (mem_filter.1 won).2 below
  length hI eq := by
    obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact combine_length hI.nonneg pos (hA'.length (upperInstance_valid hA pos hI) hM) room
  catches {I _ _} hI eq cover := by
    obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.1 eq
    obtain ⟨H, sub, smallH, cover⟩ := cover.exists_small
    obtain ⟨Z, smallZ, below, reach⟩ := cover.split.exists_leaves
    refine (quotas_multiply h smallH (Z := {u ∈ Z | A { I with root := u } ≠ none}) ((card_filter_le ..).trans smallZ)
      (L := fun u => (A { I with root := u }).getD fun _ => ∅) (fun u hu => ?_) fun H' labelled => ?_).mono sub
    · obtain ⟨L, eq⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hu).2
      simpa only [eq, Option.getD_some] using hA.catches (hI.at u) eq (below u (mem_filter.1 hu).1)
    · refine hA'.catches (upperInstance_valid hA pos hI) hM (reach.mono fun u hu => or_iff_not_imp_left.2 fun open' => ?_)
      simpa only [upperInstance, mem_filter, mem_univ, true_and] using
        labelled u (mem_filter.2 ⟨hu, fun eq => open' (mem_filter.2 ⟨mem_univ _, eq⟩)⟩)

end ParityInterpolation
