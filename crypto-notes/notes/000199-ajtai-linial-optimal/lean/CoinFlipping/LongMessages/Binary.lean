import CoinFlipping.Teams
import Shared.Probability.Sampling

/-!
# Teams on a product of chains (Lemma 9.3)

Write each message as a monotone function of a uniform binary number. An increasing set is then a threshold in each
number, and the bits of a threshold have total influence at most 2. So the total influence at most doubles, and
Theorem 8.1 gives a team of bits, whose owners form a team of players.
-/

namespace CoinFlipping

open Finset Function

namespace Binary

variable {n l : ℕ} {Y V : Type}

theorem influence_eq_pr_update (μ : Law (Fin n → Y)) (f : (Fin n → Y) → V) (i : Fin n) :
    influence μ f {i} = μ.pr fun x => ∃ a, f (update x i a) ≠ f x := by
  simp only [influence, mem_fiber_singleton, exists_exists_eq_and]

theorem totalInfluence_const {f : (Fin n → Bool) → V} {b : V} (h : ∀ x, f x = b) : totalInfluence (unif _) f = 0 := by
  simp [totalInfluence, influence, h]

/-- The first bit has influence at most 1, and the other influences are averages over the first bit. -/
theorem totalInfluence_cons_le (g : Bool → (Fin l → Bool) → V) :
    totalInfluence (unif _) (fun z : Fin (l + 1) → Bool => g (z 0) (Fin.tail z)) ≤
      1 + (totalInfluence (unif _) (g false) + totalInfluence (unif _) (g true)) / 2 := by
  simp only [totalInfluence]
  rw [Fin.sum_univ_succ, ← sum_add_distrib, sum_div]
  refine add_le_add (Law.pr_le_one _ _) (sum_le_sum fun t _ => le_of_eq ?_)
  rw [influence_eq_pr_update, ← law_id, law_finCons, Law.pr_bind, ex_unif_bool]
  simp only [influence_eq_pr_update, pr_law, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero t).symm,
    Fin.cons_zero, Fin.tail_cons]

/-! ## One message -/

variable [LinearOrder Y]

/-- A way of reading a message from bits under which every threshold has total influence at most 2. -/
def IsGoodCode (code : (Fin l → Bool) → Y) : Prop :=
  ∀ U : Set Y, IsUpperSet U → totalInfluence (unif _) (code · ∈ U) ≤ 2

/-- Looking up a binary number in a sorted list is such a code: a threshold is constant on one half of the list. -/
theorem exists_code_of_sorted (L : List Y) (length : L.length = 2 ^ l) (sorted : L.Pairwise (· ≤ ·)) :
    ∃ code : (Fin l → Bool) → Y, IsGoodCode code ∧ (∀ z, code z ∈ L) ∧
      ∀ φ, (law code).ex φ = (L.map φ).sum / 2 ^ l := by
  induction l generalizing L with
  | zero =>
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 length
    exact ⟨fun _ => y, fun _ _ => by simp [totalInfluence], by simp, by simp⟩
  | succ l ih =>
    obtain ⟨L₀, L₁, rfl, length₀, length₁⟩ : ∃ L₀ L₁, L₀ ++ L₁ = L ∧ L₀.length = 2 ^ l ∧ L₁.length = 2 ^ l :=
      ⟨_, _, L.take_append_drop (2 ^ l), by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    obtain ⟨sorted₀, sorted₁, below⟩ := List.pairwise_append.1 sorted
    obtain ⟨c₀, good₀, mem₀, law₀⟩ := ih L₀ length₀ sorted₀
    obtain ⟨c₁, good₁, mem₁, law₁⟩ := ih L₁ length₁ sorted₁
    refine ⟨fun z => cond (z 0) c₁ c₀ (Fin.tail z), fun U hU => ?_, fun z => ?_, fun φ => ?_⟩
    · refine (totalInfluence_cons_le fun b z => cond b c₁ c₀ z ∈ U).trans ?_
      simp only [Bool.cond_true, Bool.cond_false]
      by_cases h : ∃ z, c₀ z ∈ U
      · obtain ⟨z, hz⟩ := h
        linarith [good₀ U hU, totalInfluence_const fun z' => eq_true (hU (below _ (mem₀ z) _ (mem₁ z')) hz)]
      · linarith [good₁ U hU, totalInfluence_const fun z => eq_false (not_exists.1 h z)]
    · cases h : z 0 <;> simp [h, mem₀, mem₁]
    · rw [law_finCons, Law.ex_bind, ex_unif_bool]
      simp only [Fin.cons_zero, Fin.tail_cons, Bool.cond_true, Bool.cond_false]
      rw [law₀, law₁, List.map_append, List.sum_append]
      ring

/-- With enough bits, a good code produces nearly any given distribution. -/
theorem exists_code (ν : Law Y) (l : ℕ) :
    ∃ code : (Fin l → Bool) → Y, IsGoodCode code ∧ Close (ν.support.card / 2 ^ l) (law code) ν := by
  obtain ⟨X, -, close⟩ := ν.exists_law_close (Fin (2 ^ l))
  obtain ⟨code, good, -, mean⟩ := exists_code_of_sorted (l := l) ((List.ofFn X).mergeSort (· ≤ ·)) (by simp)
    (List.pairwise_mergeSort' _ _)
  have : law code = law X := Law.ext' fun φ => by
    rw [mean, ((List.mergeSort_perm _ _).map φ).sum_eq, ex_law, ex_unif]
    simp [List.sum_ofFn]
  exact ⟨code, good, by simpa [this] using close⟩

/-! ## All the messages -/

/-- The messages of `n` players, each read from `l` bits of its own. -/
def decode (code : (Fin l → Bool) → Y) (z : Fin (n * l) → Bool) (i : Fin n) : Y :=
  code fun t => z (finProdFinEquiv (i, t))

/-- The bits, grouped by their owners. -/
def grouped : (Fin n → Fin l → Bool) ≃ (Fin (n * l) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (.refl _))

theorem grouped_apply (w : Fin n → Fin l → Bool) (i : Fin n) (t : Fin l) : grouped w (finProdFinEquiv (i, t)) = w i t :=
  congrArg (uncurry w) (finProdFinEquiv.symm_apply_apply (i, t))

variable {code : (Fin l → Bool) → Y}

omit [LinearOrder Y] in
theorem decode_grouped (w : Fin n → Fin l → Bool) : decode code (grouped w) = fun i => code (w i) :=
  funext fun i => congrArg code (funext (grouped_apply w i))

omit [LinearOrder Y] in
theorem law_decode : law (decode (n := n) code) = Law.pi fun _ => law code := by
  rw [← law_equiv grouped, ← law_pi_eq_pi]
  exact law_congr decode_grouped

theorem update_grouped (w : Fin n → Fin l → Bool) (i : Fin n) (t : Fin l) (b : Bool) :
    update (grouped w) (finProdFinEquiv (i, t)) b = grouped (update w i (update (w i) t b)) := by
  funext k
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective k
  by_cases h : j = i <;> simp [h, update_apply, grouped_apply]

/-- The bits of a player have at most twice that player's influence on an increasing set. -/
theorem sum_influence_bits_le (good : IsGoodCode code) {A : Set (Fin n → Y)} (hA : IsUpperSet A) (i : Fin n) :
    ∑ t, influence (unif _) (decode code · ∈ A) {finProdFinEquiv (i, t)} ≤
      2 * influence (law (decode code)) (· ∈ A) {i} := by
  classical
  -- Fix the other messages `y`. What is left is a threshold.
  have condition (t : Fin l) : influence (unif _) (decode code · ∈ A) {finProdFinEquiv (i, t)} =
      (law (decode code)).ex fun y => influence (unif _) (fun u => update y i (code u) ∈ A) {t} := by
    have comp (w : Fin n → Fin l → Bool) (u) :
        (fun j => code (update w i u j)) = update (fun j => code (w j)) i (code u) := comp_update code w i u
    rw [influence_eq_pr_update, ← pr_unif_equiv grouped, ← law_equiv grouped, ex_law, unif_fun (Fin n),
      Law.pr_pi_update _ i]
    simp only [influence_eq_pr_update, update_grouped, decode_grouped, update_idem, update_self, comp]
  rw [sum_congr rfl fun t _ => condition t, ← Law.ex_sum, influence_eq_pr_update, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun y => ?_
  split_ifs with pivotal
  · rw [mul_one]
    exact good {a | update y i a ∈ A} fun a b le => hA (update_le_update_iff.2 ⟨le, fun _ _ => le_rfl⟩)
  · rw [mul_zero]
    exact (totalInfluence_const fun u => not_not.1 (not_exists.1 pivotal (code u))).le

theorem totalInfluence_decode_le (good : IsGoodCode code) {A : Set (Fin n → Y)} (hA : IsUpperSet A) :
    totalInfluence (unif _) (decode code · ∈ A) ≤ 2 * totalInfluence (law (decode code)) (· ∈ A) := by
  rw [totalInfluence, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, totalInfluence, mul_sum]
  exact sum_le_sum fun i _ => sum_influence_bits_le good hA i

omit [LinearOrder Y] in
/-- Whatever a set of bits can do, so can their owners. -/
theorem pr_canLeave_le (Q : Finset (Fin (n * l))) (A : Set (Fin n → Y)) :
    (unif _).pr (CanLeave Q (decode code ⁻¹' A)) ≤
      (law (decode code)).pr (CanLeave (Q.image fun k => (finProdFinEquiv.symm k).1) A) := by
  rw [pr_law]
  refine Law.pr_mono _ fun z ⟨inside, z', hz', outside⟩ => ⟨inside, _, fun i hi => ?_, outside⟩
  exact congrArg code (funext fun t => hz' _ fun h => hi (mem_image.2 ⟨_, h, by rw [Equiv.symm_apply_apply]⟩))

end Binary

open Binary in
/-- **Lemma 9.3**, for messages that all have the same distribution. Theorem 8.1 holds on a product of totally ordered
sets, provided that `A` is increasing. -/
theorem exists_team_of_isUpperSet {n : ℕ} {Y : Type} [LinearOrder Y] (ν : Law Y) {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) {A B : Set (Fin n → Y)} (hAB : Disjoint A B) (increasing : IsUpperSet A)
    (hA : totalInfluence (ν.iid _) (· ∈ A) ≤ K) :
    ∃ Q : Finset (Fin n), Q.card ≤ Real.exp (200 * √K / θ) ∧ (ν.iid _).pr (· ∈ A) * (ν.iid _).pr (· ∈ B) - θ ≤
      (ν.iid _).pr (CanLeave Q A) + (ν.iid _).pr (CanLeave Q B) := by
  -- Take so many bits that the decoded messages are within `ε` of the right distribution.
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ (n + 1) * ε = θ / 200 := ⟨θ / 200 / (n + 1), by positivity, by field_simp⟩
  have nε : 0 ≤ n * ε := by positivity
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (n * ν.support.card / ε) one_lt_two
  obtain ⟨code, good, close⟩ := exists_code ν l
  replace close : Close ε (law (decode (n := n) code)) (ν.iid _) := by
    rw [law_decode]
    refine (close.iid (Fin n)).mono ?_
    rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε]
    exact (div_le_iff₀ ε0).1 hl.le
  have influence : totalInfluence (law (decode code)) (· ∈ A) ≤ totalInfluence (ν.iid _) (· ∈ A) + n * ε :=
    (sum_le_sum fun i _ => close.pr_le _).trans (by simp [sum_add_distrib, totalInfluence, influence])
  -- Find a team of bits, and recruit their owners.
  obtain ⟨Q, small, leaves⟩ := exists_team (K := 3 * K) (θ := 49 / 50 * θ) (by linarith) (by linarith) (by linarith)
    (hAB.preimage (decode code)) ((totalInfluence_decode_le good increasing).trans (by linarith))
  refine ⟨Q.image fun k => (finProdFinEquiv.symm k).1, ?_, ?_⟩
  · have : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 (by norm_num)
    refine (Nat.cast_le.2 card_image_le).trans (small.trans (Real.exp_le_exp.2 ?_))
    calc _ ≤ 112 * (7 / 4 * √K) / (49 / 50 * θ) := by rw [Real.sqrt_mul (by norm_num)]; gcongr
      _ = _ := by ring
  · change (law (decode code)).pr (· ∈ A) * (law (decode code)).pr (· ∈ B) - _ ≤ _ at leaves
    linarith [(pr_canLeave_le Q A).trans (close.pr_le _), (pr_canLeave_le Q B).trans (close.pr_le _),
      mul_le_mul_of_nonneg_right (close.symm.pr_le (· ∈ A)) ((ν.iid _).pr_nonneg (· ∈ B)),
      mul_le_mul_of_nonneg_left (close.symm.pr_le (· ∈ B)) ((law (decode code)).pr_nonneg (· ∈ A)),
      mul_le_of_le_one_right ε0.le ((ν.iid _).pr_le_one (· ∈ B)),
      mul_le_of_le_one_right ε0.le ((law (decode code)).pr_le_one (· ∈ A))]

end CoinFlipping
