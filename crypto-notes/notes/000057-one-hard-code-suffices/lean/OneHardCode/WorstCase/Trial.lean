import OneHardCode.WorstCase.Predictor
import OneHardCode.WorstCase.Erasures
import OneHardCode.WorstCase.Elimination

/-!
# Marking the errors in one block of positions

The columns in a block `Y` and in the erased positions are independent. So there is, for each unerased position of `Y`, a sum of
checks that contains it and no other of these positions. The prediction of that parity cannot depend on the position, and an error
there shows up as a wrong prediction. An error is missed only where the prediction would have been wrong without it.

The paper guesses the missed errors. Here we ask instead that none is missed, which is likely enough.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix Fintype Function

variable {n d a q size : ℕ} {α σ η p z : ℝ}

/-- Let `T v` be a subset of `V` that depends only on the bits of `v` outside `V`. When it is small, it has a fair chance of
containing no error. -/
theorem pr_nothing_missed (η0 : 0 ≤ η) (η1 : η ≤ 1) (V : Finset (Fin n)) (T : Str n → Finset (Fin n)) (inside : ∀ v, T v ⊆ V)
    (outside : ∀ v v' : Str n, T (fun i => if i ∈ V then v' i else v i) = T v) :
    (1 - η) ^ d * (bernoulliBits (Fin n) η).pr (fun v => (T v).card ≤ d) ≤
      (bernoulliBits (Fin n) η).pr fun v => (T v).card ≤ d ∧ ∀ i ∈ T v, v i = 0 := by
  unfold bernoulliBits Law.iid
  conv_rhs => rw [← Law.pi_resample _ (· ∈ V), Law.pr_bind]
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun v => ?_
  split_ifs with few
  · calc (1 - η) ^ d * 1 ≤ (1 - η) ^ (T v).card := by rw [mul_one]; exact pow_le_pow_of_le_one (by linarith) (by linarith) few
      _ = (Law.pi fun _ : Fin n => bernoulliBit η).pr fun v' => ∀ i ∈ T v, v' i = 0 := by
        rw [Law.pr_pi_forall_mem (fun _ => bernoulliBit η) (T v) fun _ x => x = 0, Finset.prod_const, ← Law.mass_def,
          mass_bernoulliBit η0 η1, ite_eq_right zero_ne_one]
      _ ≤ _ := by
        rw [Law.pr_map]
        refine Law.pr_mono _ fun v' zero => ?_
        rw [outside]
        exact ⟨few, fun i hi => (ite_eq_left (inside v hi)).trans (zero i hi)⟩
  · exact (mul_zero _).trans_le (Law.pr_nonneg _ _)

/-- `X` marks all errors of `b` in `Y`, and at most `k` positions there. -/
def Covers (Y : Finset (Fin n)) (k : ℕ) (b X : Str n) : Prop := (∀ i ∈ Y, X i = 0 → b i = 0) ∧ (Y.filter (X · ≠ 0)).card ≤ k

namespace Trial
variable (Y : Finset (Fin n)) (A : Fin n → Bool) (P : Prediction n) (H : Mat n n)

/-- The erased positions. -/
def erased : Finset (Fin n) := Finset.univ.filter (A ·)

/-- The sums of checks that isolate the unerased positions of `Y`. -/
def sums : Mat n n := diagonal (fun i => if A i then 0 else 1) * solve (fun i => if i ∈ Y ∨ A i then 1 else 0) H

/-- **The trial,** on a matrix and a syndrome, with the added noise `o`. It suspects the positions that are erased, read or noisy,
and those where the prediction is wrong. -/
def suspects (o : Str n) (x : Mat n n × Str n) (i : Fin n) : F2 :=
  if A i ∨ i ∈ P.reads ∨ o i ≠ 0 then 1 else P.marks (sums Y A x.1 * x.1) (sums Y A x.1 *ᵥ (x.2 + x.1 *ᵥ o)) i

/-- The positions that the prediction cannot see. -/
def tested : Finset (Fin n) := Y.filter fun i => ¬A i ∧ i ∉ P.reads

/-- The wrong predictions on the error `v`. -/
def marked (v : Str n) : Str n := P.marks (sums Y A H * H) ((sums Y A H * H) *ᵥ v)

/-- The tested positions whose mark differs from the error. -/
def misled (v : Str n) : Finset (Fin n) := (tested Y A P).filter fun i => marked Y A P H v i ≠ v i

/-- Few positions are erased, few marks are misleading, and none of them hides an error. -/
def Succeeds (a d : ℕ) (v : Str n) : Prop :=
  (erased A).card ≤ a ∧ (misled Y A P H v).card ≤ d + d ∧ ∀ i ∈ misled Y A P H v, v i = 0

theorem card_misled_le (v : Str n) : (misled Y A P H v).card ≤ hammingNorm (marked Y A P H v) + hammingNorm v := by
  refine le_trans (le_of_le_of_eq (Finset.card_le_card fun i hi => ?_) (Cube.card_ones _)) (hammingNorm_sub_le _ _)
  exact Cube.mem_ones.2 (F2.eq_one_of_ne_zero (sub_ne_zero.2 (Finset.mem_filter.1 hi).2))

theorem ands_suspects (large : 16 ≤ n) (small : Ands P.circuit size) (o : Str n) : Ands (suspects Y A P o) (size + n ^ 9) := by
  have scale := Scale.of_large large
  have sums : Ands (fun x : Mat n n × Str n => sums Y A x.1) _ :=
    ((ands_solve large).pre fun x : Mat n n × Str n => (fun i => if i ∈ Y ∨ A i then 1 else 0, x.1)).post (diagonal _ * ·)
  have parities := sums.map₂ (.affine fun x => (x.1, x.2 + x.1 *ᵥ o)) fun M x => (M * x.1, M *ᵥ x.2)
  have marks := (small.pre fun x : Mat n n × Str n => (x.1, fun i => if i ∈ P.reads then x.2 i else 0)).add (.affine fun x => x.2)
  refine ((marks.comp parities).post fun m i => if A i ∨ i ∈ P.reads ∨ o i ≠ 0 then 1 else m i).mono (Nat.add_le_add le_rfl ?_)
  simp only [dim_matrix, dim_prod, dim_fun, dim_F2]
  powers scale

variable {Y A P H}

theorem sums_mulVec (h : IndependentColumns H (Y.card + a)) (few : (erased A).card ≤ a) {v : Str n}
    (inside : ∀ i, ¬(i ∈ Y ∨ A i) → v i = 0) (i : Fin n) : ((sums Y A H * H) *ᵥ v) i = if A i then 0 else v i := by
  have light : hammingNorm (fun i => if i ∈ Y ∨ A i then (1 : F2) else 0) ≤ (Y ∪ erased A).card :=
    hammingNorm_le_card fun i hi => ite_eq_right (by simpa [erased] using hi)
  rw [sums, ← mulVec_mulVec, ← mulVec_mulVec, solve_mulVec (z := v) h (light.trans ((Finset.card_union_le _ _).trans (by omega)))
    fun i zero => inside i fun mem => one_ne_zero ((ite_eq_left mem).symm.trans zero)]
  simp [mulVec_diagonal]

/-- Flipping a tested bit flips its own mark and no other. Flipping an erased bit changes nothing. -/
theorem misled_congr (h : IndependentColumns H (Y.card + a)) (few : (erased A).card ≤ a) {v v' : Str n}
    (same : ∀ i, ¬A i → i ∉ tested Y A P → v' i = v i) : misled Y A P H v' = misled Y A P H v := by
  have flips (i) : ((sums Y A H * H) *ᵥ v') i = ((sums Y A H * H) *ᵥ v) i + if A i then 0 else v' i - v i := by
    rw [← sub_eq_iff_eq_add', ← Pi.sub_apply, ← mulVec_sub]
    exact sums_mulVec (v := v' - v) h few
      (fun i out => sub_eq_zero.2 (same i (out ∘ .inr) fun mem => out (.inl (Finset.mem_filter.1 mem).1))) i
  have read : (fun i => if i ∈ P.reads then ((sums Y A H * H) *ᵥ v') i else 0) =
      fun i => if i ∈ P.reads then ((sums Y A H * H) *ᵥ v) i else 0 := by
    refine funext fun i => ite_congr rfl (fun hi => ?_) fun _ => rfl
    by_cases gone : A i
    · rw [flips, ite_eq_left gone, add_zero]
    · rw [flips, same i gone (by simp [tested, hi]), sub_self, ite_self, add_zero]
  refine Finset.filter_congr fun i hi => not_congr ?_
  rw [marked, marked, Prediction.marks, Prediction.marks, read, Pi.add_apply, Pi.add_apply, flips,
    ite_eq_right (Finset.mem_filter.1 hi).2.1]
  constructor <;> intro e <;> linear_combination e

/-- Success does not depend on the erased bits. -/
theorem succeeds_erase (h : IndependentColumns H (Y.card + a)) (v : Str n) :
    Succeeds Y A P H a d (fun i => if A i then 0 else v i) ↔ Succeeds Y A P H a d v := and_congr_right fun few => by
  rw [misled_congr h few (v := v) fun i kept _ => ite_eq_right kept]
  exact and_congr_right fun _ => forall₂_congr fun i hi => by
    simp only [ite_eq_right (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2.1]

theorem suspects_eq {b o : Str n} {i : Fin n} (hi : i ∈ Y) (plain : ¬(A i ∨ i ∈ P.reads ∨ o i ≠ 0))
    (right : i ∉ misled Y A P H (b + o)) : suspects Y A P o (H, H *ᵥ b) i = b i := by
  have mark : suspects Y A P o (H, H *ᵥ b) i = marked Y A P H (b + o) i := by
    rw [suspects, ite_eq_right plain, ← mulVec_add, mulVec_mulVec, marked]
  simp only [not_or, not_not] at plain
  rw [misled, Finset.mem_filter, not_and, not_not] at right
  rw [mark, right (Finset.mem_filter.2 ⟨hi, plain.1, plain.2.1⟩), Pi.add_apply, plain.2.2, add_zero]

/-- A successful trial suspects all errors in `Y`, and few other positions. -/
theorem Succeeds.covers {b o : Str n} (h : Succeeds Y A P H a d (b + o)) (reads : P.reads.card ≤ d) (hb : hammingNorm b ≤ d)
    (ho : hammingNorm o ≤ d) : Covers Y (a + 5 * d) b (suspects Y A P o (H, H *ᵥ b)) := by
  obtain ⟨erasures, few, clean⟩ := h
  refine ⟨fun i hi zero => ?_, ?_⟩
  · have plain : ¬(A i ∨ i ∈ P.reads ∨ o i ≠ 0) := fun h => by rw [suspects, ite_eq_left h] at zero; exact one_ne_zero zero
    by_cases wrong : i ∈ misled Y A P H (b + o)
    · simpa [not_not.1 fun ne => plain (.inr (.inr ne))] using clean i wrong
    · rwa [suspects_eq hi plain wrong] at zero
  have union {S T : Finset (Fin n)} {x y} (hS : S.card ≤ x) (hT : T.card ≤ y) :=
    (Finset.card_union_le S T).trans (Nat.add_le_add hS hT)
  rw [← Cube.card_ones] at hb ho
  have total := union erasures (union reads (union ho (union few hb)))
  refine (Finset.card_le_card fun i mem => by_contra fun none => ?_).trans (total.trans (by omega))
  rw [Finset.mem_filter] at mem
  simp only [erased, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Cube.mem_ones, not_or] at none
  obtain ⟨kept, unread, quiet, right, correct⟩ := none
  have plain : ¬(A i ∨ i ∈ P.reads ∨ o i ≠ 0) := by simp [kept, unread, (F2.eq_zero_or_one _).resolve_right quiet]
  rw [suspects_eq mem.1 plain right] at mem
  exact correct (F2.eq_one_of_ne_zero mem.2)

/-- A prediction with few mistakes gives a success with probability `z`, unless the error is heavy. -/
theorem pr_succeeds (h : IndependentColumns H (Y.card + a)) (few : (erased A).card ≤ a) (η0 : 0 ≤ η) (η1 : η ≤ 1) (z0 : 0 ≤ z)
    (clean : z ≤ (1 - η) ^ (d + d)) (tail : ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ d) ≤ z) :
    z * (((bernoulliBits (Fin n) η).pr fun v => hammingNorm (marked Y A P H v) ≤ d) - z) ≤
      (bernoulliBits (Fin n) η).pr (Succeeds Y A P H a d) := calc
  _ ≤ z * (bernoulliBits (Fin n) η).pr fun v => (misled Y A P H v).card ≤ d + d := by
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 ((Law.pr_le_add _ fun v _ => ?_).trans (add_le_add le_rfl tail))) z0
    have := card_misled_le Y A P H v
    omega
  _ ≤ _ := mul_le_mul_of_nonneg_right clean (Law.pr_nonneg _ _)
  _ ≤ _ := pr_nothing_missed η0 η1 (tested Y A P) (misled Y A P H) (fun _ => Finset.filter_subset _ _)
    fun _ _ => misled_congr h few fun _ _ out => ite_eq_right out
  _ ≤ _ := Law.pr_mono _ fun _ h => ⟨few, h⟩

theorem pr_many_erased (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (erasures : 2 * (n * σ) < a) :
    (((coin σ).iid (Fin n)).pr fun A => a < (erased A).card) ≤ 1 / 2 := by
  have a0 : (0 : ℝ) < a := lt_of_le_of_lt (by positivity) erasures
  have markov := ((coin σ).iid (Fin n)).pr_gt_le (φ := fun A => (Finset.univ.filter (A ·)).card) (fun _ => Nat.cast_nonneg _) a0
  rw [Law.ex_card_filter _ _ fun i (A : Fin n → Bool) => A i = true] at markov
  simp only [Law.iid, Law.pr_pi_apply (fun _ => coin σ) _ (· = true), pr_coin σ0 σ1, Nat.cast_lt] at markov
  exact markov.trans ((div_le_iff₀ a0).2 (by simp; linarith))

end Trial

open Trial

/-- A trial succeeds with probability `z³`, on average over the error. -/
theorem Predictor.on_average (π : Predictor (bernoulliBits (Fin n) η) d size p) {Y : Finset (Fin n)} {H : Mat n n}
    (h : IndependentColumns H (Y.card + a)) (η0 : 0 ≤ η) (η1 : η ≤ 1) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1 / 2)
    (erasures : 2 * (n * σ) < a) (predicts : 2 * z ≤ p) (clean : z ≤ (1 - η) ^ (d + d))
    (tail : ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ d) ≤ z) :
    z ^ 3 ≤ ((coin σ).iid (Fin n)).ex fun A => (bernoulliBits (Fin n) η).ex fun v => π.coins.pr fun P => Succeeds Y A P H a d v := by
  have each (A : Fin n → Bool) (few : (erased A).card ≤ a) :
      z * z ≤ (bernoulliBits (Fin n) η).ex fun v => π.coins.pr fun P => Succeeds Y A P H a d v := calc
    _ ≤ π.coins.ex fun P => z * (((bernoulliBits (Fin n) η).pr fun v => hammingNorm (marked Y A P H v) ≤ d) - z) := by
      rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const]
      unfold marked
      exact mul_le_mul_of_nonneg_left (by linarith [π.succeeds (sums Y A H * H)]) z0
    _ ≤ π.coins.ex fun P => (bernoulliBits (Fin n) η).pr (Succeeds Y A P H a d) :=
      Law.ex_mono _ fun _ => pr_succeeds h few η0 η1 z0 clean tail
    _ = _ := Law.ex_comm _ _ _
  calc _ ≤ ((coin σ).iid (Fin n)).ex fun A => if a < (erased A).card then 0 else z * z := by
        rw [Law.ex_ite]
        linarith [mul_le_mul_of_nonneg_right (add_le_add z1 (pr_many_erased σ0 σ1 erasures)) (mul_self_nonneg z)]
    _ ≤ _ := Law.ex_mono _ fun A => by
        split_ifs with many
        exacts [Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _, each A (not_lt.1 many)]

/-- **One trial** finds few positions that contain the errors in `Y`, with probability `z ^ 4q`, for all but a fraction `2z` of the
light errors. These are Steps 3 and 4 in the proof of the paper's Theorem 20.2. -/
theorem Predictor.trial (π : Predictor (bernoulliBits (Fin n) (2 * α * (1 - α))) d size p) (Y : Finset (Fin n)) (large : 16 ≤ n)
    (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (avoid : CannotAvoid q (position α σ) Prod.fst symbol) (pos : 0 < q)
    (z0 : 0 < z) (z1 : z ≤ 1 / 2) (erasures : 2 * (n * σ) < a) (predicts : 2 * z ≤ p) (clean : z ≤ (1 - 2 * α) ^ (d + d))
    (tail : ∀ η, 0 ≤ η → η ≤ 2 * α → ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ d) ≤ (z ^ 4) ^ q) :
    ∃ τ : Law (Mat n n × Str n → Str n), (∀ F ∈ τ.support, Ands F (size + n ^ 9)) ∧ ∀ H, IndependentColumns H (Y.card + a) →
      ((bernoulliBits (Fin n) α).pr fun b =>
        hammingNorm b ≤ d ∧ (τ.pr fun F => Covers Y (a + 5 * d) b (F (H, H *ᵥ b))) < (z ^ 4) ^ q) ≤ 2 * z := by
  let coins := (bernoulliBits (Fin n) α).prod (((coin σ).iid (Fin n)).prod π.coins)
  have valid {c} (h : c ∈ coins.support) := π.small _ (Law.mem_support_prod.1 (Law.mem_support_prod.1 h).2).2
  refine ⟨coins.map fun c => suspects Y c.2.1 c.2.2 c.1, fun _ h => ?_, fun H independent => ?_⟩
  · rw [Law.mem_support_map] at h
    obtain ⟨c, h, rfl⟩ := h
    exact ands_suspects _ _ _ large (valid h).2 _
  let u (A v) := π.coins.pr fun P => Succeeds Y A P H a d v
  have average : z ^ 3 ≤ (bernoulliBits (Fin n) α).ex (chance α σ u) := by
    have η0 : 0 ≤ 2 * α * (1 - α) := mul_nonneg (by linarith) (by linarith)
    have η2 : 2 * α * (1 - α) ≤ 2 * α := mul_le_of_le_one_right (by linarith) (by linarith)
    have tiny : (z ^ 4) ^ q ≤ z := (pow_mul _ _ _).ge.trans (pow_le_of_le_one z0.le (by linarith) (by omega))
    rw [ex_chance α0 (by linarith)]
    exact π.on_average independent η0 (by linarith) σ0 σ1 z0.le z1 erasures predicts
      (clean.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)) ((tail _ η0 η2).trans tiny)
  have mostly := almost_every_error (u := u) (y := 2 * z) avoid pos (fun _ _ => Law.pr_nonneg _ _) (fun _ _ => Law.pr_le_one _ _)
    (fun _ v => Law.pr_congr _ fun _ => succeeds_erase independent v) (pow_pos z0 3) (by positivity) average
  refine le_trans (Law.pr_mono _ ?_) mostly
  -- A success covers the errors, unless the added noise is heavy.
  rintro b ⟨light, fails⟩
  have noise : (coins.pr fun c => ¬hammingNorm c.1 ≤ d) ≤ (z ^ 4) ^ q :=
    (congrArg (Law.pr · fun v => ¬hammingNorm v ≤ d) (Law.prod_map_fst _ _)).trans_le (tail α α0 (by linarith))
  rw [Law.pr_map] at fails
  calc chance α σ u b = coins.pr fun c => Succeeds Y c.2.1 c.2.2 H a d (b + c.1) := rfl
    _ ≤ coins.pr fun c => Covers Y (a + 5 * d) b (suspects Y c.2.1 c.2.2 c.1 (H, H *ᵥ b)) ∨ ¬hammingNorm c.1 ≤ d :=
      coins.pr_mono_support fun c hc h => or_iff_not_imp_right.2 fun few => h.covers (valid hc).1 light (not_not.1 few)
    _ < 2 * (z ^ 4) ^ q := (coins.pr_or_le _ _).trans_lt (by linarith only [fails, noise])
    _ ≤ 2 ^ q * (z ^ 4) ^ q := mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two pos.ne') (by positivity)
    _ = _ := by rw [← mul_pow]; exact congrArg (· ^ q) (by ring)

end OneHardCode.WorstCase
