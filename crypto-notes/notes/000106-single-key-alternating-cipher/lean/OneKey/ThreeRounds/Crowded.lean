import OneKey.ThreeRounds.Middle

/-!
# Crowded chains

Choose one chain for each key that has any. If many of them crowd on few entries of `τ`, then dropping their right ends
leaves more triples that end in a small set than compression allows. The chains that crowd on entries of `σ` even more are
treated in the same way from the other side. We sort the chains by their degrees, in powers of two. The larger the degree,
the more of the small set we can afford to sample, so the bounds for the classes have a convergent sum.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Equiv Finset Real

/-- The paper's `Δᵢ`: by how much the hits outweigh the predictions in class `i`. -/
def margin (i : ℕ) : ℝ := 1 / 5 + 19 / 50 * i

theorem margin_pos (i : ℕ) : 0 < margin i := by
  unfold margin
  positivity

theorem sum_inv_margin_sq_le (m : ℕ) : ∑ i ∈ range m, 1 / margin i ^ 2 ≤ 39 := by
  have telescope (m : ℕ) : ∑ i ∈ range (m + 1), 1 / margin i ^ 2 + 50 / 19 / margin m ≤ 39 := by
    induction m with
    | zero => norm_num [margin]
    | succ m ih =>
      have pos := margin_pos m
      have next : margin (m + 1) = margin m + 19 / 50 := by simp only [margin]; push_cast; ring
      have : 1 / margin (m + 1) ^ 2 + 50 / 19 / margin (m + 1) ≤ 50 / 19 / margin m := by
        rw [next, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) pos]
        nlinarith
      rw [sum_range_succ]
      linarith
  have := telescope m
  have pos := margin_pos m
  rw [sum_range_succ, add_assoc] at this
  exact (le_add_of_nonneg_right (by positivity)).trans this

theorem exp_sub_one_le_two_pow (i : ℕ) : exp (3 / 4 + i * (11 / 16)) - 1 ≤ (28 / 25 + i / 2) * 2 ^ i := by
  have start : exp (3 / 4) ≤ 53 / 25 := by numerical
  have double : exp (11 / 16) ≤ 2 := by numerical
  have upper : exp (3 / 4 + i * (11 / 16)) ≤ 53 / 25 * 2 ^ i := by
    rw [exp_add, exp_nat_mul]
    gcongr
  have : (1 - i / 2 : ℝ) * 2 ^ i ≤ 1 := by
    obtain _ | _ | i := i
    · norm_num
    · norm_num
    · exact (mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith [i.cast_nonneg (α := ℝ)]) (by positivity)).trans
        zero_le_one
  linarith

variable {ι K X A : Type} [DecidableEq X]

/-- Chains of large degree use few entries. -/
theorem mul_card_outputs_le {F : Finset K} {e : K → X × X} {d : ℝ} (hd : 0 ≤ d) {G : Finset K} (sub : G ⊆ F)
    (large : ∀ k ∈ G, d ≤ degree F e k) : d * #(outputs (G.image e)) ≤ #F :=
  calc d * #(outputs (G.image e)) ≤ ∑ x ∈ G.image e, (#{k ∈ F | e k = x} : ℝ) := by
        refine le_trans ?_ (card_nsmul_le_sum _ _ d (forall_mem_image.2 large))
        rw [nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_image_le) hd
    _ ≤ #F := by exact_mod_cast (sum_le_sum_of_subset (image_subset_image sub)).trans (card_eq_sum_card_image e F).ge

variable [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype X] (w : Middle ι K X) {n q : ℕ}
  {D : QueryAlg (ι × Bool × X) X A} {V U : World ι X → Finset X} {F : World ι X → Finset K} {e e' : World ι X → K → X × X}

/-- One class of crowded chains: their degrees at `τ` lie between `d` and `2d`. -/
theorem Middle.few_in_class (S : Setting n q D) (hV : ∀ ω, #(V ω) ≤ q) (hU : ∀ ω, #(U ω) ≤ q)
    (chain : ∀ ω, ∀ k ∈ F ω, w.IsChain (history D ω) (V ω) (U ω) k (e ω k) (e' ω k)) {i : ℕ} (hi : i < n) {d : ℝ}
    (hd : d = 2 ^ i * crowd n q ^ 2) (hdq : d ≤ q)
    (degrees : ∀ ω, ∀ k ∈ F ω, d ≤ degree (F ω) (e' ω) k ∧ degree (F ω) (e' ω) k ≤ 2 * d) :
    ((unif (World ι X)).ex fun ω => #(F ω)) ≤ 51 * (n * q * entryCost n q) * (1 / margin i ^ 2) + q := by
  have hn := S.le_n
  have hΔ : 1 / 5 ≤ margin i := le_add_of_nonneg_right (by positivity)
  have large : (32 * n) ^ 2 ≤ d := hd ▸ (pow_le_pow_left₀ (by positivity) (le_crowd n q) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two))
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) large
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 < p ∧ 63 / 5 * n * p = margin i :=
    ⟨margin i / (63 / 5 * n), by positivity, by field_simp⟩
  have p1 : p ≤ 1 := by
    have : (i : ℝ) < n := Nat.cast_lt.2 hi
    rw [margin] at hp
    nlinarith
  have dense : 1 ≤ 6 * d * p := by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 64 * (n : ℝ) ≤ d) p0.le]
  have ht : (0 : ℝ) ≤ 3 / 4 + i * (11 / 16) := by positivity
  set κ := margin i / 3 + (28 / 25 + i / 2) / 4 with κ_eq
  have hκ : 21 / 5 * n * p * d + (exp (3 / 4 + i * (11 / 16)) - 1) * (1001 / 1000 * q ^ 2 / 2 ^ n) ≤ κ * d := by
    have := mul_le_mul (exp_sub_one_le_two_pow i) (le_crowd_sq n q) (by positivity) (by positivity)
    rw [κ_eq, ← hp, hd]
    linarith
  -- Chains with a small degree at `σ` lose their right ends, and the others lose their left ends.
  let low (ω : World ι X) := {k ∈ F ω | degree (F ω) (e ω) k ≤ 2 * d}
  let high (ω : World ι X) := {k ∈ F ω | ¬degree (F ω) (e ω) k ≤ 2 * d}
  have fromLeft := few_triples (σ := w.σ) S w.hα w.hγ p0 p1 d0 dense ht hκ (U := fun ω => outputs ((F ω).image (e' ω))) hV
    (F := low) (e := e) (fun ω k hk =>
      have c := chain ω k (mem_filter.1 hk).1
      ⟨c.left, c.first, c.join ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.1 hk).1)⟩)
    fun ω k hk => (degree_mono (filter_subset _ _) _ k).trans (mem_filter.1 hk).2
  have fromRight := few_triples (σ := w.τ) S w.hβ w.flip.hγ p0 p1 d0 dense ht hκ
    (U := fun ω => outputs ((high ω).image (e ω))) hU (F := high) (e := e') (fun ω k hk =>
      have c := (chain ω k (mem_filter.1 hk).1).flip
      ⟨c.left, c.first, c.join ▸ mem_image_of_mem _ (mem_image_of_mem _ hk)⟩)
    fun ω k hk => (degree_mono (filter_subset _ _) _ k).trans (degrees ω k (mem_filter.1 hk).1).2
  set f := (unif (World ι X)).ex fun ω => #(F ω)
  have split : ((unif (World ι X)).ex fun ω => #(low ω)) + ((unif (World ι X)).ex fun ω => #(high ω)) = f := by
    rw [← Law.ex_add]
    exact Law.ex_congr _ fun ω => by exact_mod_cast card_filter_add_card_filter_not _
  have fewRight : d * ((unif (World ι X)).ex fun ω => #(outputs ((F ω).image (e' ω)))) ≤ f := by
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun ω => mul_card_outputs_le d0.le Subset.rfl fun k hk => (degrees ω k hk).1
  have fewLeft : 2 * d * ((unif (World ι X)).ex fun ω => #(outputs ((high ω).image (e ω)))) ≤ f := by
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun ω => mul_card_outputs_le (by linarith) (filter_subset _ _) fun k hk =>
      (not_le.1 (mem_filter.1 hk).2).le
  have κ0 : 0 ≤ κ := by positivity
  have f0 : 0 ≤ f := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
  have gain : margin i / 2 ≤ 5 / 6 * (3 / 4 + i * (11 / 16)) - 3 / 2 * κ := by
    rw [κ_eq, margin]
    linarith [i.cast_nonneg (α := ℝ)]
  have total : margin i / 2 * f ≤ 2 * (q * entryCost n q / p) + margin i / 2 * q := by
    have := mul_le_mul hdq (by nlinarith : 12 * p ≤ margin i / 2) (by positivity) q.cast_nonneg
    linarith [mul_le_mul_of_nonneg_left fewRight κ0, mul_le_mul_of_nonneg_left fewLeft κ0,
      mul_le_mul_of_nonneg_right gain f0, congrArg (5 / 6 * (3 / 4 + (i : ℝ) * (11 / 16)) * ·) split]
  have cost0 : 0 ≤ entryCost n q := by linarith [S.le_entryCost]
  calc f ≤ 252 / 5 * (n * q * entryCost n q) * (1 / margin i ^ 2) + q := by
        refine le_of_mul_le_mul_left (total.trans_eq ?_) (by positivity)
        rw [← hp]
        field_simp
        ring
    _ ≤ _ := by gcongr; norm_num

/-- **Few chains are crowded** (Lemma 11.4). -/
theorem Middle.few_crowded (S : Setting n q D) (hV : ∀ ω, #(V ω) ≤ q) (hU : ∀ ω, #(U ω) ≤ q)
    (chain : ∀ ω, ∀ k ∈ F ω, w.IsChain (history D ω) (V ω) (U ω) k (e ω k) (e' ω k)) :
    ((unif (World ι X)).ex fun ω => #{k ∈ F ω | crowd n q ^ 2 < degree (F ω) (e' ω) k}) ≤
      1990 * (n * q * entryCost n q) := by
  let d (i : ℕ) : ℝ := 2 ^ i * crowd n q ^ 2
  let part (i : ℕ) (ω : World ι X) := {k ∈ F ω | d i < degree (F ω) (e' ω) k ∧ degree (F ω) (e' ω) k ≤ 2 * d i}
  have degree_le (ω : World ι X) (k : K) : (degree (F ω) (e' ω) k : ℝ) ≤ q :=
    Nat.cast_le.2 <| le_trans (card_le_card_of_injOn (fun k' => (w.β k').symm (e' ω k).1)
      (fun k' hk' => (mem_filter.1 hk').2 ▸ (chain ω k' (mem_filter.1 hk').1).last) fun _ _ _ _ => key_eq w.hβ.symm) (hU ω)
  have cover (ω : World ι X) : {k ∈ F ω | crowd n q ^ 2 < degree (F ω) (e' ω) k} ⊆ (range n).biUnion (part · ω) := by
    intro k hk
    by_contra missed
    have above (i : ℕ) (hi : i ≤ n) : d i < degree (F ω) (e' ω) k := by
      induction i with
      | zero => simpa [d] using (mem_filter.1 hk).2
      | succ i ih =>
        refine lt_of_not_ge fun le => missed (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2 ?_⟩)
        exact ⟨(mem_filter.1 hk).1, ih (by omega), le.trans_eq (by simp only [d]; ring)⟩
    have : (2 : ℝ) ^ n ≤ d n := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [le_crowd n q, S.le_n]))
    linarith [above n le_rfl, degree_le ω k, S.ratio, S.le_q]
  have cost := S.le_entryCost
  have each (i : ℕ) (hi : i ∈ range n) :
      ((unif (World ι X)).ex fun ω => #(part i ω)) ≤ 51 * (n * q * entryCost n q) * (1 / margin i ^ 2) + q := by
    obtain le | lt := le_or_gt (d i) q
    · refine w.few_in_class S hV hU (fun ω k hk => chain ω k (mem_filter.1 hk).1) (mem_range.1 hi) rfl le fun ω k hk => ?_
      have same : degree (part i ω) (e' ω) k = degree (F ω) (e' ω) k := by
        rw [degree, filter_filter]
        exact congrArg card (filter_congr fun k' _ => and_iff_right_of_imp fun eq => by
          rw [degree, eq]; exact (mem_filter.1 hk).2)
      exact same ▸ (mem_filter.1 hk).2.imp_left le_of_lt
    · refine Law.ex_le_const _ fun ω => ?_
      rw [show part i ω = ∅ from filter_eq_empty_iff.2 fun k _ h => by linarith [degree_le ω k, h.1], card_empty,
        Nat.cast_zero]
      positivity
  calc _ ≤ ∑ i ∈ range n, (unif (World ι X)).ex fun ω => #(part i ω) := by
        rw [← Law.ex_sum]
        exact Law.ex_mono _ fun ω => by exact_mod_cast (card_le_card (cover ω)).trans card_biUnion_le
    _ ≤ 51 * (n * q * entryCost n q) * 39 + n * q := by
        refine (sum_le_sum each).trans ?_
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        gcongr
        exact sum_inv_margin_sq_le n
    _ ≤ _ := by nlinarith [(by positivity : (0 : ℝ) ≤ n * q)]

end OneKey.ThreeRounds
