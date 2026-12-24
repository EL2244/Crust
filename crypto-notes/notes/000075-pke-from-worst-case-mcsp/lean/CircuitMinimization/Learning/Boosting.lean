import CircuitMinimization.Learning.Counting
import CircuitMinimization.Learning.Sampler
import Shared.Complexity.Circuit.MajoritySize
import Shared.Complexity.Math.Sizes

/-! # Boosting: a learner compresses tables

We are given the values of a function at a list of points. In each round we draw examples, favouring the points at which earlier rounds
went wrong, and run the learner. If the function has a small circuit, the majority of all predictions is right everywhere.

The paper makes many trials in a round and keeps a good one. Here a round is a single run of the learner. We choose its coins so that
the total weight, added up over all small functions, grows by at most its expectation. This needs more rounds and no arithmetic. -/

noncomputable section
namespace CircuitMinimization
open Complexity Cryptography Finset
open BlockCiphers.Standard (predictionError)

variable {n s T : ℕ} {X : Type} [Fintype X] (point : X → Str n)

/-- A mistake doubles the weight. -/
theorem weight_cons {k : ℕ} (b : F2) (m : Fin k → F2) :
    (weight (Fin.cons b m : Fin (k + 1) → F2) : ℝ) = weight m + weight m * if b = 1 then 1 else 0 := by
  have factor : weight (Fin.cons b m : Fin (k + 1) → F2) = 2 ^ (if b = 1 then 1 else 0) * weight m := by
    rw [weight, weight, card_filter, card_filter, Fin.sum_univ_succ]
    exact pow_add 2 _ _
  rw [factor]
  by_cases h : b = 1 <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring

/-- The cost of a round for each point of the table: drawing T examples, and one prediction. -/
def roundCost (n T k : ℕ) : ℕ := T * ((k + 1) * ((k + 2) ^ 3 + 3 * (n + 1))) + (T + 1)

/-- **One round** reads the table and the earlier mistakes and gives a new small function. On average it multiplies the total weight by at
most 5/4. -/
theorem Learnable.round [Nonempty X] (h : Learnable n s T) (k : ℕ) :
    ∃ (Ω : Type) (coins : Law Ω) (next : Ω → (X → F2) × (X → Fin k → F2) → TruthTable n), (∀ ω st, HasCirc (next ω st) T) ∧
      (∀ ω, HasCirc (fun st x => next ω st (point x) + st.1 x) (roundCost n T k * Fintype.card X)) ∧
      ∀ f m, HasCirc f s → coins.ex (fun ω => ∑ x,
        (weight (Fin.cons (next ω (fun x => f (point x), m) (point x) + f (point x)) (m x) : Fin (k + 1) → F2) : ℝ)) ≤
          5 / 4 * ∑ x, (weight (m x) : ℝ) := by
  obtain ⟨r, A, cheap, learns⟩ := h
  obtain ⟨S⟩ := nonempty_sampler X k
  refine ⟨_, (unif (Fin (r + 1))).prod (S.coins.iid (Fin T)),
    fun ω st x => A ω.1 (fun i => (point (S.pick (ω.2 i) st.2), st.1 (S.pick (ω.2 i) st.2)), x),
    fun ω st => (cheap ω.1).comp_proj ((IsProj.const _).prodMk IsProj.id), fun ω => ?_, fun f m small => ?_⟩
  · have draw := HasCirc.pi_const fun i => (S.circuit (ω.2 i) (Str n × F2)).comp_proj
      (f := fun st : (X → F2) × (X → Fin k → F2) => (st.2, fun x => (point x, st.1 x))) (by fun_prop)
    have predict : HasCirc (fun (p : ((X → F2) × (X → Fin k → F2)) × (Fin T → Str n × F2)) x => A ω.1 (p.2, point x) + p.1.1 x)
        (Fintype.card X * (T + 0 + 1)) :=
      HasCirc.pi_const fun x => HasCirc.op (fun a b : F2 => a + b) ((cheap ω.1).comp_proj (IsProj.id.snd.prodMk (IsProj.const (point x))))
        (((IsProj.apply (δ := fun _ : X => F2) x).comp IsProj.id.fst.fst).hasCirc (s := 0))
    refine (HasCirc.share (f := fun st : (X → F2) × (X → Fin k → F2) =>
      fun i => (point (S.pick (ω.2 i) st.2), st.1 (S.pick (ω.2 i) st.2))) draw predict).mono (le_of_eq ?_)
    simp only [roundCost, len_prod, len_fun, len_F2, Fintype.card_fin]
    ring
  · have grows (j : Fin (r + 1)) (ξ : Fin T → S.Ω) := S.proportional m fun x =>
      if A j (fun i => (point (S.pick (ξ i) m), f (point (S.pick (ξ i) m))), point x) + f (point x) = 1 then 1 else 0
    have errs := learns f (S.coins.map fun ω => point (S.pick ω m)) small
    have total : 0 ≤ ∑ x, (weight (m x) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [predictionError, Law.iid, Law.pi_map, ← F2.add_eq_one_iff, Law.pr_eq, Law.ex_prod, Law.ex_map] at errs
    simp only [Law.ex_prod, weight_cons, sum_add_distrib, ← grows, Law.ex_add, Law.ex_const, Law.ex_const_mul]
    linarith [mul_le_mul_of_nonneg_left errs total]

/-- **All rounds,** with fixed coins that serve every function in F. -/
theorem Learnable.rounds [Nonempty X] (h : Learnable n s T) {F : Finset (TruthTable n)} (small : ∀ f ∈ F, HasCirc f s) (k : ℕ) :
    ∃ guess : (X → F2) → Fin k → TruthTable n, (∀ t i, HasCirc (guess t i) T) ∧
      HasCirc (fun t x i => guess t i (point x) + t x) (k * (roundCost n T k * Fintype.card X)) ∧
      ∑ f ∈ F, ∑ x, (weight fun i => guess (fun x => f (point x)) i (point x) + f (point x) : ℝ) ≤
        (5 / 4) ^ k * (#F * Fintype.card X) := by
  induction k with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ i => i.elim0, (IsProj.pi fun _ => IsProj.pi fun i => i.elim0).hasCirc,
      by simp [weight, card_filter]⟩
  | succ k ih =>
    obtain ⟨guess, cheap, circuit, light⟩ := ih
    obtain ⟨Ω, coins, next, cheap', circuit', slow⟩ := h.round point k
    let state (t : X → F2) : (X → F2) × (X → Fin k → F2) := (t, fun x i => guess t i (point x) + t x)
    let record (ω : Ω) (t : X → F2) (x : X) : Fin (k + 1) → F2 := Fin.cons (next ω (state t) (point x) + t x) ((state t).2 x)
    obtain ⟨ω, typical⟩ := coins.exists_le_ex fun ω => ∑ f ∈ F, ∑ x, (weight (record ω (fun x => f (point x)) x) : ℝ)
    let guess' (t : X → F2) : Fin (k + 1) → TruthTable n := Fin.cons (next ω (state t)) (guess t)
    have recorded (t x) : (fun i => guess' t i (point x) + t x) = record ω t x := funext fun i => Fin.cases rfl (fun _ => rfl) i
    refine ⟨guess', fun t i => Fin.cases (cheap' ω _) (cheap t) i, ?_, ?_⟩
    · have extend : HasCirc (fun st x => (Fin.cons (next ω st (point x) + st.1 x) (st.2 x) : Fin (k + 1) → F2)) _ :=
        (circuit' ω).share (g := fun (p : ((X → F2) × (X → Fin k → F2)) × (X → F2)) x =>
          (Fin.cons (p.2 x) (p.1.2 x) : Fin (k + 1) → F2)) (IsProj.hasCirc (s := 0) (by fun_prop))
      refine ((circuit.share extend).congr fun t => funext (recorded t)).mono ?_
      rw [add_zero, ← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := k.le_succ; unfold roundCost; gcongr))
    · rw [Law.ex_sum] at typical
      have mean := typical.trans (sum_le_sum fun f mem => slow f (state fun x => f (point x)).2 (small f mem))
      rw [← mul_sum] at mean
      rw [sum_congr rfl fun f _ => sum_congr rfl fun x _ =>
        congrArg (fun m => (weight m : ℝ)) (recorded (fun x => f (point x)) x), pow_succ', mul_assoc]
      exact mean.trans (mul_le_mul_of_nonneg_left light (by norm_num))

/-- A point that is mispredicted in half of the rounds would outweigh all points together. -/
theorem majority_is_right {k b : ℕ} (many : 6 * b + 3 ≤ k) {votes : Fin k → F2} {c : F2}
    (light : (weight fun i => votes i + c : ℝ) ≤ (5 / 4) ^ k * 2 ^ b) : majority votes = c := by
  by_contra wrong
  have half : k ≤ #{i | votes i + c = 1} * 2 := by
    have fewer := card_le_of_majority_ne wrong
    have all := card_filter_add_card_filter_not (s := univ) fun i => votes i = c
    rw [card_univ, Fintype.card_fin] at all
    rw [filter_congr (q := fun i => ¬votes i = c) fun i _ => F2.add_eq_one_iff]
    omega
  have heavy : (2 : ℝ) ^ k ≤ (weight fun i => votes i + c : ℝ) ^ 2 := by
    exact_mod_cast (Nat.pow_le_pow_right two_pos half).trans_eq (pow_mul 2 _ 2)
  have outgrows : ((2 : ℝ) ^ b) ^ 2 < (32 / 25) ^ k :=
    calc ((2 : ℝ) ^ b) ^ 2 < 2 ^ (b * 2 + 1) := by rw [← pow_mul]; exact pow_lt_pow_right₀ one_lt_two (by omega)
      _ ≤ ((32 / 25) ^ 3) ^ (b * 2 + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine not_lt.2 (heavy.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) light 2)) ?_
  calc ((5 / 4 : ℝ) ^ k * 2 ^ b) ^ 2 = ((5 / 4) ^ 2) ^ k * (2 ^ b) ^ 2 := by rw [mul_pow, ← pow_mul, pow_mul']
    _ < ((5 / 4) ^ 2) ^ k * (32 / 25) ^ k := mul_lt_mul_of_pos_left outgrows (by positivity)
    _ = 2 ^ k := by rw [← mul_pow]; exact congrArg (· ^ k) (by norm_num)

/-- The test accepts the values of every function of size s at the given points, and only values of functions of size S. -/
def Separates (test : (X → F2) → F2) (s S : ℕ) : Prop :=
  (∀ f : TruthTable n, HasCirc f s → test (fun x => f (point x)) = 1) ∧
    ∀ t, test t = 1 → ∃ f : TruthTable n, HasCirc f S ∧ t = fun x => f (point x)

/-- If the table is longer than the description of a circuit of size S, then the test rejects most tables. -/
theorem Separates.rarely_accepts {point : X → Str n} {test : (X → F2) → F2} {S : ℕ} (h : Separates point test s S)
    (long : (n + 2 + S + 2) * (2 * S + 1) + 1 ≤ Fintype.card X) : (unif (X → F2)).pr (test · = 1) ≤ 1 / 2 := by
  classical
  obtain ⟨F, mem, few⟩ := few_small_functions (n := n) (s := S) Nat.lt_two_pow_self.le
  have accepted : (univ.filter fun t => test t = 1) ⊆ F.image fun f x => f (point x) := fun t ht =>
    let ⟨f, small, e⟩ := h.2 t (mem_filter.1 ht).2
    mem_image.2 ⟨f, (mem f).2 small, e.symm⟩
  have count : (univ.filter fun t => test t = 1).card * 2 ≤ Fintype.card (X → F2) :=
    ((Nat.mul_le_mul_right 2 ((card_le_card accepted).trans (card_image_le.trans few))).trans
      ((pow_succ 2 _).ge.trans (Nat.pow_le_pow_right two_pos long))).trans (by simp)
  have count : ((univ.filter fun t => test t = 1).card : ℝ) * 2 ≤ Fintype.card (X → F2) := by exact_mod_cast count
  rw [pr_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  linarith

/-- **Lemma 9.2.** A learner gives a test whose size is the length of the table times a polynomial in n, s and the size of the learner. -/
theorem Learnable.boost [Nonempty X] {y : ℕ} (h : Learnable n s y) (short : Fintype.card X ≤ 2 ^ n) (large : 256 ≤ y) (hn : n ≤ y)
    (hs : s ≤ y) : ∃ test, HasCirc test (y ^ 18 * Fintype.card X) ∧ Separates point test s (y ^ 18) := by
  obtain ⟨F, mem, few⟩ := few_small_functions (n := n) (s := s) Nat.lt_two_pow_self.le
  obtain ⟨b, pairs, hb⟩ : ∃ b, #F * Fintype.card X ≤ 2 ^ b ∧ 2 * (6 * b + 3) ≤ y ^ 3 :=
    ⟨_, mul_le_pow_add few short, by monomial_bound large⟩
  obtain ⟨k, many, hk, vote⟩ := exists_hasCirc_majority (x := 6 * b + 3) (by omega)
  replace vote := vote.mono (Nat.mul_le_mul hb (Nat.pow_le_pow_left (Nat.add_le_add_right hb 2) 2))
  replace hk := hk.trans hb
  obtain ⟨guess, cheap, circuit, light⟩ := h.rounds point (fun f => (mem f).1) k
  have agree : HasCirc (fun p : (X → F2) × (X → Fin k → F2) => ∏ x, (majority (fun i => p.2 x i + p.1 x) + p.1 x + 1)) _ :=
    HasCirc.prod univ fun x _ => HasCirc.op (· + · + 1)
      (vote.comp (HasCirc.pi_const fun i => IsProj.op (· + ·) (by fun_prop) (by fun_prop))) (IsProj.hasCirc (s := 0) (by fun_prop))
  classical
  refine ⟨fun t => if (fun x => majority fun i => guess t i (point x)) = t then 1 else 0,
    ((circuit.share agree).congr fun t => ?_).mono ?_, fun f small => ite_eq_left (funext fun x => majority_is_right many ?_),
    fun t accepted => ⟨fun z => majority fun i => guess t i z, (vote.comp (HasCirc.pi_const (cheap t))).mono ?_, ?_⟩⟩
  · simp only [LinearBits.add_add_cancel_right]
    exact (F2.prod_add_add_one _ t).symm
  · obtain ⟨N, hN, _, _⟩ : ∃ N, Fintype.card X = N ∧ 0 < N ∧ N ≤ N := ⟨_, rfl, Fintype.card_pos, le_rfl⟩
    rw [card_univ, Fintype.card_fin, roundCost, hN]
    monomial_bound large
  · have nonneg (f : TruthTable n) (x) (_ : x ∈ univ) :
        (0 : ℝ) ≤ weight fun i => guess (fun x => f (point x)) i (point x) + f (point x) := Nat.cast_nonneg _
    refine (single_le_sum (nonneg f) (mem_univ x)).trans <|
      (single_le_sum (fun f _ => sum_nonneg (nonneg f)) ((mem f).2 small)).trans (light.trans ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pairs) (by positivity)
  · rw [Fintype.card_fin]; monomial_bound large
  · exact (not_not.1 fun no => zero_ne_one ((ite_eq_right no).symm.trans accepted)).symm

end CircuitMinimization
