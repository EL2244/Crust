import BackdooredHashes.Analysis.Fixing

/-!
# The real world, step by step

In the real world, given the simulator's state and what the distinguisher has read, the tables are a random pair from
the rectangle, conditioned on `x_S ⊕ y_S = z_S`. That condition makes them dependent. So we do not condition: we draw
the pair independently, and give it the weight `2 ^ |S|` if it agrees with the readings and `0` if it does not.

We also count it as acceptance if the distinguisher reads a fixed position at which the tables disagree with `z`. This
is the paper's condition (i). It needs an erasure, and so it adds at most `2 η` for each query.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Function Finset

variable {I : Type} [DecidableEq I] (P : Parameters) (d : BitTest I) (U S : Finset I) (z : I → Bit)
  (t : (I → Bit) × (I → Bit))

/-- The positions that `d` reads in the real world, when the tables are `t`. -/
def reads : Finset I := ((d.asked (trueAnswers t.1 t.2)).filterMap Sum.getLeft?).toFinset

/-- The chance that reading position `i` exposes no lie. A free position is safe if it escapes erasure when it is
fixed. -/
def safe (i : I) : ℝ := if i ∈ U then (1 - P.η) ^ 2 else if t.1 i + t.2 i = z i then 1 else 0

/-- The chance that `d` accepts the tables `t` or exposes a lie. -/
def payoff : ℝ := if d.run (trueAnswers t.1 t.2) then 1 else 1 - ∏ i ∈ reads d t, safe P U z t i

/-- `2 ^ |S|` if the tables agree with the readings, and `0` otherwise. -/
def agreement : ℝ := ∏ i ∈ S, if t.1 i + t.2 i = z i then 2 else 0

/-- The weight of acceptance in the real world. -/
def real (σ : State I) (S : Finset I) (z : I → Bit) : ℝ := σ.pairs.ex fun t => agreement S z t * payoff P d σ.U z t

theorem safe_nonneg (i : I) : 0 ≤ safe P U z t i := by
  unfold safe; split_ifs <;> positivity

theorem safe_le_one (i : I) : safe P U z t i ≤ 1 := by
  unfold safe; split_ifs
  exacts [pow_le_one₀ (sub_nonneg.2 P.η_le_one) (sub_le_self _ P.η_nonneg), le_rfl, zero_le_one]

theorem payoff_nonneg : 0 ≤ payoff P d U z t := by
  unfold payoff; split_ifs
  exacts [zero_le_one, sub_nonneg.2 (prod_le_one₀ (fun _ _ => safe_nonneg ..) fun _ _ => safe_le_one ..)]

theorem payoff_le_one : payoff P d U z t ≤ 1 := by
  unfold payoff; split_ifs
  exacts [le_rfl, sub_le_self _ (prod_nonneg fun _ _ => safe_nonneg ..)]

omit [DecidableEq I] in
theorem agreement_nonneg : 0 ≤ agreement S z t := prod_nonneg fun _ _ => by split_ifs <;> norm_num

theorem real_nonneg (σ : State I) (S : Finset I) (z : I → Bit) : 0 ≤ real P d σ S z :=
  Law.ex_nonneg _ _ fun _ => mul_nonneg (agreement_nonneg ..) (payoff_nonneg ..)

positivity_lemma real_nonneg

variable {U S} {σ : State I} {j : I}

theorem agreement_update (h : j ∉ S) (b : Bit) : agreement S (update z j b) t = agreement S z t :=
  prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi h)]

/-! ## Within a round, the weight is a supermartingale -/

/-- If nothing is erased at `j`, then `zⱼ` becomes `xⱼ ⊕ yⱼ`. Otherwise it may become any bit `b`. -/
theorem payoff_fix (hj : j ∈ U) (b : Bit) :
    (1 - P.η) ^ 2 * payoff P d (U.erase j) (update z j (t.1 j + t.2 j)) t +
      (1 - (1 - P.η) ^ 2) * payoff P d (U.erase j) (update z j b) t ≤ payoff P d U z t := by
  have others (b) : ∏ i ∈ (reads d t).erase j, safe P (U.erase j) (update z j b) t i =
      ∏ i ∈ (reads d t).erase j, safe P U z t i :=
    prod_congr rfl fun i hi => by simp [safe, ne_of_mem_erase hi]
  unfold payoff
  split_ifs
  · linarith
  by_cases read : j ∈ reads d t
  · have free : safe P U z t j = (1 - P.η) ^ 2 := ite_eq_left hj
    have honest : safe P (U.erase j) (update z j (t.1 j + t.2 j)) t j = 1 := by simp [safe]
    have := mul_nonneg
      (mul_nonneg (sub_nonneg.2 (safe_le_one P U z t j)) (safe_nonneg P (U.erase j) (update z j b) t j))
      (prod_nonneg fun i (_ : i ∈ (reads d t).erase j) => safe_nonneg P U z t i)
    simp only [← mul_prod_erase _ _ read, others, free, honest] at this ⊢
    linarith
  · rw [erase_eq_of_notMem read] at others
    rw [others, others]
    linarith

/-- The weight does not grow on average, if a position is fixed with a bit `zⱼ` that has the law of `xⱼ ⊕ yⱼ`. -/
theorem real_fix_unread (hj : j ∈ σ.U) (unread : j ∉ S) :
    ((σ.xorAt j).ex fun b => (σ.choice P j b).ex fun s => real P d (σ.fix j s) S (update z j b)) ≤ real P d σ S z := by
  let F (b t) := agreement S z t * payoff P d (σ.U.erase j) (update z j b) t
  have after (b s) : real P d (σ.fix j s) S (update z j b) = (σ.fix j s).pairs.ex (F b) :=
    Law.ex_congr _ fun t => by rw [agreement_update z t unread]; rfl
  simp only [after, State.ex_xorAt_choice, State.ex_pairs_fix, State.erasedPart_pairs_fix]
  refine add_le_of_le_sub_left (Law.ex_le_const _ fun b => le_sub_iff_add_le'.2 ?_)
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun t => ?_
  simp only [F]
  linarith [mul_le_mul_of_nonneg_left (payoff_fix P d z t hj b) (agreement_nonneg S z t)]

/-- Nor does it grow when a position that has been read is fixed. -/
theorem real_fix_read (read : j ∈ S) :
    (σ.meanRead P j (z j) fun s => real P d (σ.fix j s) (S.erase j) z) ≤ real P d σ S z := by
  refine (σ.meanRead_le P j _ fun _ => real_nonneg ..).trans ?_
  simp only [real, ← Law.ex_const_mul]
  refine (σ.ex_pairs_fix j fun b t =>
    (if b = z j then 2 else 0) * (agreement (S.erase j) z t * payoff P d (σ.U.erase j) z t)).trans_le
    (Law.ex_mono _ fun t => ?_)
  rw [show agreement S z t = _ * agreement (S.erase j) z t from (mul_prod_erase _ _ read).symm]
  split_ifs with agrees
  · have safer : payoff P d (σ.U.erase j) z t ≤ payoff P d σ.U z t := by
      unfold payoff; split_ifs
      · rfl
      refine sub_le_sub_left (prod_le_prod₀ (fun _ _ => safe_nonneg ..) fun i _ => ?_) 1
      by_cases e : i = j
      · exact (safe_le_one ..).trans (by simp [safe, e, agrees])
      · simp [safe, e]
    linarith [mul_le_mul_of_nonneg_left safer (agreement_nonneg (S.erase j) z t)]
  · simp

/-! ## Between rounds -/

variable (k : Bit → BitTest I)

theorem real_ret : real P (.ret true) σ S z = 2 ^ S.card * σ.pairs.pr fun t => ∀ i ∈ S, t.1 i + t.2 i = z i := by
  rw [Law.pr_eq, ← Law.ex_const_mul]
  exact Law.ex_congr _ fun t => by simp [payoff, agreement, prod_ite_zero]

theorem reads_read : reads (.ask (.inl j) k) t = insert j (reads (k (t.1 j + t.2 j)) t) := by
  simp [reads, trueAnswers]

theorem payoff_read : payoff P (k (t.1 j + t.2 j)) U z t ≤ payoff P (.ask (.inl j) k) U z t := by
  rw [payoff, payoff, reads_read, QueryAlg.run_ask, trueAnswers]
  split_ifs
  · rfl
  exact sub_le_sub_left (prod_le_prod_of_subset_of_le_one₀ (subset_insert _ _) (fun _ _ => safe_nonneg ..)
    fun _ _ _ => safe_le_one ..) 1

/-- A position that is fixed, or was read before, has the value `zⱼ` unless it exposes a lie. -/
theorem real_read_known (known : j ∉ σ.U \ S) : real P (k (z j)) σ S z ≤ real P (.ask (.inl j) k) σ S z := by
  refine Law.ex_mono _ fun t => ?_
  by_cases agrees : t.1 j + t.2 j = z j
  · exact mul_le_mul_of_nonneg_left (agrees ▸ payoff_read P z t k) (agreement_nonneg ..)
  by_cases read : j ∈ S
  · simp [show agreement S z t = 0 from prod_eq_zero read (ite_eq_right agrees)]
  have fixed : j ∉ σ.U := by simpa [read] using known
  have exposed : payoff P (.ask (.inl j) k) σ.U z t = 1 := by
    rw [payoff, reads_read, prod_eq_zero (mem_insert_self j _) (by simp [safe, fixed, agrees])]
    simp
  exact mul_le_mul_of_nonneg_left (exposed ▸ payoff_le_one ..) (agreement_nonneg ..)

/-- Any other position counts as a uniform bit. -/
theorem real_read_fresh (fresh : j ∈ σ.U \ S) :
    ((unif Bit).ex fun b => real P (k b) σ (insert j S) (update z j b)) ≤ real P (.ask (.inl j) k) σ S z := by
  obtain ⟨free, unread⟩ := mem_sdiff.1 fresh
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_mono _ fun t => ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (payoff_read P z t k) (agreement_nonneg ..))
  have weight (b) :
      agreement (insert j S) (update z j b) t = (if t.1 j + t.2 j = b then 2 else 0) * agreement S z t := by
    rw [← agreement_update z t unread b, agreement, prod_insert unread, update_self, agreement]
  have same (b) : payoff P (k b) σ.U (update z j b) t = payoff P (k b) σ.U z t := by
    have each (i) : safe P σ.U (update z j b) t i = safe P σ.U z t i := by by_cases e : i = j <;> simp [safe, e, free]
    simp only [payoff, each]
  simp only [ex_unif_F2, weight, same]
  rcases bit_cases (t.1 j + t.2 j) with h | h <;> simp [h] <;> ring

/-- The simulator's answer to a question is exactly the real one. -/
theorem real_question (f : Question I) :
    ((σ.answer f).ex fun a => real P (k a.1) a.2 S z) = real P (.ask (.inr f) k) σ S z := by
  have asks (t) : payoff P (.ask (.inr f) k) σ.U z t = payoff P (k (trueAnswers t.1 t.2 (.inr f))) σ.U z t := rfl
  simp only [real, asks, State.pairs]
  obtain f | f := f
  · exact σ.X.ex_ex_cond f fun v x => σ.Y.ex fun y => agreement S z (x, y) * payoff P (k v) σ.U z (x, y)
  · simp only [Law.ex_prod']
    exact σ.Y.ex_ex_cond f fun v y => σ.X.ex fun x => agreement S z (x, y) * payoff P (k v) σ.U z (x, y)

/-- At the start, the weight is the probability of acceptance, up to `2 η` for each query. -/
theorem real_initial [Fintype I] (h : d.AtMost P.n) : real P d (initial P) ∅ z ≤
    ((unif (I → Bit)).ex fun x => (unif (I → Bit)).pr fun y => d.run (trueAnswers x y) = true) + 2 * P.ε := by
  rw [add_comm]
  refine (initial P : State I).pairs.ex_le_add_pr (bad := fun t => d.run (trueAnswers t.1 t.2) = true)
    (by linarith [P.ε_pos]) (fun t => by simpa [agreement] using payoff_le_one ..) fun t rejects => ?_
  have few : (reads d t).card ≤ P.n :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (h.length_le _))
  have all_free : ∏ i ∈ reads d t, safe P (initial P).U z t i = ((1 - P.η) ^ (reads d t).card) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp [safe, initial]
  rw [agreement, prod_empty, payoff, ite_eq_right rejects, all_free]
  linarith [P.one_sub_ε_le few, sq_nonneg (1 - (1 - P.η) ^ (reads d t).card)]

end BackdooredHashes
