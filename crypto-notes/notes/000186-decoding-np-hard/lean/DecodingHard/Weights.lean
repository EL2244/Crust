import DecodingHard.Spurious
import DecodingHard.Background.Codes
import Shared.Probability.Fourier.Bias

/-!
# The code and its weights (Section 5)

The word of a set has a bit for every sequence of `r` tests from a small-bias set, namely the parity of the number of members
that pass them all. A lone assignment risks everything at each test, while a spurious set is in little danger before the last
few.
-/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix Module

variable {n j r : ℕ} {β : ℝ}

/-! ## The constant γ -/

theorem γ_succ (r : ℕ) : γ (r + 1) = γ r * (1 - 1 / 2 ^ (r + 1)) := prod_range_succ ..

theorem one_sub_half_pow_nonneg (j : ℕ) : (0 : ℝ) ≤ 1 - 1 / 2 ^ j :=
  sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))

theorem γ_nonneg (r : ℕ) : 0 ≤ γ r := prod_nonneg fun _ _ => one_sub_half_pow_nonneg _

theorem γ_antitone : Antitone γ := antitone_nat_of_succ_le fun r =>
  (γ_succ r).trans_le (mul_le_of_le_one_right (γ_nonneg r) (sub_le_self _ (by positivity)))

/-- The numbers `γ r` decrease, but stay above the increasing numbers `γ r * (1 - 2⁻ʳ)`. -/
theorem lt_γ (r : ℕ) : 0.2887 < γ r := by
  have increasing : Monotone fun r => γ r * (1 - 1 / 2 ^ r) := monotone_nat_of_le_succ fun r => by
    rw [γ_succ, mul_assoc, show (1 : ℝ) / 2 ^ r = 2 * (1 / 2 ^ (r + 1)) by rw [pow_succ]; field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_self_nonneg ((1 : ℝ) / 2 ^ (r + 1))]) (γ_nonneg r)
  calc (0.2887 : ℝ) < γ 7 * (1 - 1 / 2 ^ 7) := by norm_num [γ, prod_range_succ]
    _ ≤ γ (r + 7) * (1 - 1 / 2 ^ (r + 7)) := increasing (Nat.le_add_left ..)
    _ ≤ γ (r + 7) := mul_le_of_le_one_right (γ_nonneg _) (sub_le_self _ (by positivity))
    _ ≤ γ r := γ_antitone (Nat.le_add_right ..)

/-! ## Tests of small bias -/

/-- A test of small bias avoids a subspace nearly as often as a uniform one (inequality (5.1)). -/
theorem pr_avoids {μ : Law (Test n)} (small : μ.SmallBias β) (hβ : β ≤ 1) {U : Submodule F2 (Test n)} (hU : j ≤ codim U) :
    (1 - 1 / 2 ^ j) * (1 - β) ≤ μ.pr (· ∉ U) := by
  classical
  let X : Finset (Test n) := {χ | χ ∈ U.perp}
  have mem {χ} : χ ∈ X ↔ χ ∈ U.perp := by simp [X]
  have card : (#X : ℝ) = 2 ^ codim U := by
    have := LinearCode.natCard_eq U.perp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, LinearCode.dim, U.finrank_perp] at this
    simpa [codim] using congrArg (Nat.cast (R := ℝ)) this
  -- The indicator of `U` is the average of the characters that are trivial on it.
  have indicator : ∑ χ ∈ X, μ.bias χ = μ.pr (· ∈ U) * 2 ^ codim U := by
    have (a : Test n) : ∑ χ ∈ X, bitSign (χ ⬝ᵥ a) = if a ∈ U then 2 ^ codim U else 0 := by
      simp only [dotProduct_comm _ a]
      rw [Cube.sum_bitSign_of_add_mem fun _ h _ h' => mem.2 (U.perp.add_mem (mem.1 h) (mem.1 h')), card]
      simp only [mem, ← Submodule.mem_perp', U.perp_perp]
    simp only [Law.bias, ← μ.ex_sum, this, μ.ex_ite, mul_zero, add_zero]
  have bound : ∑ χ ∈ X, μ.bias χ ≤ ∑ χ ∈ X, (β + if χ = 0 then 1 - β else 0) := sum_le_sum fun χ _ => by
    split_ifs with zero
    · simp [zero]
    · simpa using (le_abs_self _).trans (small χ zero)
  rw [indicator, sum_add_distrib, sum_const, nsmul_eq_mul, card, sum_ite_eq', ite_eq_left (mem.2 U.perp.zero_mem),
    ← le_div_iff₀ (by positivity)] at bound
  calc (1 - 1 / 2 ^ j) * (1 - β) ≤ (1 - 1 / 2 ^ codim U) * (1 - β) := by gcongr <;> linarith
    _ = 1 - (2 ^ codim U * β + (1 - β)) / 2 ^ codim U := by field_simp; ring
    _ ≤ μ.pr (· ∉ U) := (sub_le_sub_left bound 1).trans (μ.pr_not _).ge

/-- The parity of the survivors is a linear function of the test. -/
theorem exists_parity_eq (T : Assignments n) : ∃ χ : Test n, ∀ a, T ⬝ᵥ test a = χ ⬝ᵥ a :=
  ⟨T ᵥ* .of fun z => Fin.cons 1 z, fun a => by
    rw [← dotProduct_mulVec]
    exact congrArg _ (funext fun z => dotProduct_comm ..)⟩

theorem pr_odd_le {μ : Law (Test n)} (small : μ.SmallBias β) (hβ : 0 ≤ β) (T : Assignments n) :
    (μ.pr fun a => T ⬝ᵥ test a = 1) ≤ (1 + β) / 2 := by
  obtain ⟨χ, eq⟩ := exists_parity_eq T
  have : -β ≤ μ.bias χ := by
    by_cases zero : χ = 0
    · rw [zero, μ.bias_zero]; linarith
    · exact (abs_le.1 (small χ zero)).1
  simp only [eq]
  linarith [μ.bias_eq_pr χ]

theorem le_pr_odd {μ : Law (Test n)} (small : μ.SmallBias β) {T : Assignments n} (visible : T ∉ invisible n 1) :
    (1 - β) / 2 ≤ μ.pr fun a => T ⬝ᵥ test a = 1 := by
  obtain ⟨χ, eq⟩ := exists_parity_eq T
  have nonzero : χ ≠ 0 := fun zero => visible <| mem_invisible.2 fun f hf => by
    obtain ⟨a, rfl⟩ := exists_test hf
    rw [eq, zero, zero_dotProduct]
  simp only [eq]
  linarith [μ.bias_eq_pr χ, (abs_le.1 (small χ nonzero)).2]

/-! ## The word of a set -/

variable {Ω : Type}

/-- The word of a set (the paper's `Enc`), for `r` tests from the list `S`. -/
def word (S : Ω → Test n) (r : ℕ) : Assignments n →ₗ[F2] (Fin r → Ω) → F2 where
  toFun T ω := T ⬝ᵥ fun z => ∏ i, test (S (ω i)) z
  map_add' _ _ := funext fun _ => add_dotProduct ..
  map_smul' _ _ := funext fun _ => smul_dotProduct ..

theorem word_apply (S : Ω → Test n) (T : Assignments n) (ω : Fin r → Ω) :
    word S r T ω = T ⬝ᵥ fun z => ∏ i, test (S (ω i)) z := rfl

/-- A disguise does not change the word. -/
theorem word_eq_of_disguise (S : Ω → Test n) {T T' : Assignments n} (h : T - T' ∈ invisible n r) :
    word S r T = word S r T' := by
  rw [← sub_eq_zero, ← map_sub]
  exact funext fun ω => mem_invisible.1 h _ ((HasDegreeLEIn.prod fun i _ => degree_test (S (ω i))).mono (by simp))

variable [Fintype Ω] [Nonempty Ω]

section
variable {S : Ω → Test n}

/-- The word of a set consists of the words of its survivors under each first test. -/
theorem rwt_word_succ (T : Assignments n) : rwt (word S (r + 1) T) = (law S).ex fun a => rwt (word S r (T * test a)) := by
  simp only [rwt_eq_pr]
  rw [← pr_law (word S (r + 1) T) (· = 1), law_finCons]
  simp only [Law.pr_bind, pr_law, ex_law, word_apply, mul_dotProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem rwt_word_one (T : Assignments n) : rwt (word S 1 T) = (law S).pr fun a => T ⬝ᵥ test a = 1 := by
  simp only [rwt_eq_pr, word_apply, Fin.prod_univ_one, unif_pi, pr_law]
  exact Law.pr_pi_apply (fun _ : Fin 1 => unif Ω) 0 fun ω => T ⬝ᵥ test (S ω) = 1

/-- **Lemma 5.1 (i).** The word of a lone assignment is light. -/
theorem rwt_word_only (small : (law S).SmallBias β) (hβ : 0 ≤ β) (z : Word n) :
    rwt (word S r (only z)) ≤ ((1 + β) / 2) ^ r := calc
  _ = (unif (Fin r → Ω)).pr fun ω => ∀ i, test (S (ω i)) z = 1 := (rwt_eq_pr _).trans <| Law.pr_congr _ fun ω => by
    rw [word_apply, only_dotProduct, ← F2.prod_eq_ite (c := ∀ i, test (S (ω i)) z = 1) _ _ (by simp)]
    simp
  _ = ((law S).pr fun a => only z ⬝ᵥ test a = 1) ^ r := by simp [pr_unif_forall fun ω => test (S ω) z = 1]
  _ ≤ _ := pow_le_pow_left₀ (Law.pr_nonneg ..) (pr_odd_le small hβ _) r

/-- **Lemma 5.1 (ii).** No word has much more than half ones. -/
theorem rwt_word_le (small : (law S).SmallBias β) (hβ : 0 ≤ β) (T : Assignments n) :
    rwt (word S (r + 1) T) ≤ (1 + β) / 2 := by
  induction r generalizing T with
  | zero => exact (rwt_word_one T).trans_le (pr_odd_le small hβ T)
  | succ r ih => exact (rwt_word_succ T).trans_le (Law.ex_le_const _ fun a => ih _)

end

variable {Q : QuadraticSystem} {S : Ω → Test Q.n} {T : Assignments Q.n}

/-- **Lemma 5.1 (iii).** The word of a spurious set is heavy. -/
theorem Spurious.le_rwt_word (unique : Q.solutions.Subsingleton) (small : (law S).SmallBias β) (hβ : β ≤ 1)
    (h : Spurious Q (r + 1) T) : γ (r + 1) * (1 - β) ^ (r + 1) ≤ rwt (word S (r + 1) T) := by
  classical
  induction r generalizing T with
  | zero =>
    rw [rwt_word_one]
    exact le_trans (by norm_num [γ]; linarith) (le_pr_odd small fun k => h.2 (invisible_le_honest k))
  | succ r ih =>
    have survives : (1 - 1 / 2 ^ (r + 2)) * (1 - β) ≤ (law S).pr fun a => Spurious Q (r + 1) (T * test a) :=
      (pr_avoids small hβ (h.codim_spoiling unique)).trans (Law.pr_mono _ fun a ha => ⟨survivors_plausible h.1 a, ha⟩)
    calc γ (r + 2) * (1 - β) ^ (r + 2) = (1 - 1 / 2 ^ (r + 2)) * (1 - β) * (γ (r + 1) * (1 - β) ^ (r + 1)) := by
          rw [γ_succ (r + 1)]; ring
      _ ≤ ((law S).pr fun a => Spurious Q (r + 1) (T * test a)) * (γ (r + 1) * (1 - β) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_right survives (mul_nonneg (γ_nonneg _) (pow_nonneg (sub_nonneg.2 hβ) _))
      _ = (law S).ex fun a => if Spurious Q (r + 1) (T * test a) then γ (r + 1) * (1 - β) ^ (r + 1) else 0 := by
          rw [Law.ex_ite, mul_zero, add_zero]
      _ ≤ (law S).ex fun a => rwt (word S (r + 1) (T * test a)) := Law.ex_mono _ fun a => by
          split_ifs with still
          exacts [ih still, rwt_nonneg _]
      _ = rwt (word S (r + 2) T) := (rwt_word_succ T).symm

/-! ## Even sets are the code -/

/-- The plausible sets of even size. -/
def evenSets (Q : QuadraticSystem) (r : ℕ) : Submodule F2 (Assignments Q.n) :=
  plausible Q r ⊓ (Submodule.span F2 {1}).perp

theorem mem_evenSets : T ∈ evenSets Q r ↔ T ∈ plausible Q r ∧ T ⬝ᵥ 1 = 0 := by
  simp only [evenSets, Submodule.mem_inf, Submodule.mem_perp_span, Set.mem_singleton_iff, forall_eq, dotProduct_comm]

/-- **One light word among heavy ones.** The code consists of the words of the even plausible sets, and the received word is
that of any odd plausible set. -/
theorem reflects_word (small : (law S).SmallBias β) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hT : T ∈ plausible Q (r + 1))
    (odd : T ⬝ᵥ 1 = 1) : Reflects Q ((evenSets Q (r + 1)).map (word S (r + 1))) (word S (r + 1) T)
      (((1 + β) / 2) ^ (r + 1)) (Set.Icc (γ (r + 1) * (1 - β) ^ (r + 1)) ((1 + β) / 2)) := by
  set heavy := Set.Icc (γ (r + 1) * (1 - β) ^ (r + 1)) ((1 + β) / 2)
  -- A plausible set whose word is not heavy has the parity and the word of the empty set or of the solution.
  have notHeavy (unique : Q.solutions.Subsingleton) {A} (hA : A ∈ plausible Q (r + 1)) (out : rwt (word S (r + 1) A) ∉ heavy) :
      A ⬝ᵥ 1 = 0 ∧ word S (r + 1) A = 0 ∨ A ⬝ᵥ 1 = 1 ∧ ∃ z ∈ Q.solutions, word S (r + 1) A = word S (r + 1) (only z) := by
    have : A ∈ honest Q (r + 1) :=
      not_not.1 fun h => out ⟨Spurious.le_rwt_word unique small h1 ⟨hA, h⟩, rwt_word_le small h0 A⟩
    refine (honest_cases unique this).imp (fun h => ⟨mem_invisible.1 h 1 (.const 1), ?_⟩)
      fun ⟨z, hz, h⟩ => ⟨?_, z, hz, word_eq_of_disguise S h⟩
    · exact (word_eq_of_disguise S (T' := 0) (by rwa [sub_zero])).trans (map_zero _)
    · have := mem_invisible.1 h 1 (.const 1)
      rwa [sub_dotProduct, sub_eq_zero, only_dotProduct] at this
  have coset (unique : Q.solutions.Subsingleton) {c} (hc : c ∈ (evenSets Q (r + 1)).map (word S (r + 1)))
      (out : rwt (word S (r + 1) T + c) ∉ heavy) : ∃ z ∈ Q.solutions, word S (r + 1) T + c = word S (r + 1) (only z) := by
    obtain ⟨A, hA, rfl⟩ := hc
    obtain ⟨hA, even⟩ := mem_evenSets.1 hA
    rw [← map_add] at out ⊢
    refine ((notHeavy unique (Submodule.add_mem _ hT hA) out).resolve_left fun h => ?_).2
    rw [add_dotProduct, odd, even] at h
    exact absurd h.1 (by decide)
  refine ⟨fun ⟨z, hz⟩ => ?close, fun unique => ?distance, fun unique c hc c' hc' => ?alone, fun none c hc => ?far⟩
  case close =>
    refine ⟨_, ⟨only z - T, mem_evenSets.2 ⟨Submodule.sub_mem _ (only_mem_plausible hz) hT, ?_⟩, rfl⟩, ?_⟩
    · rw [sub_dotProduct, only_dotProduct, odd]; rfl
    · rw [← map_add, add_sub_cancel]
      exact rwt_word_only small h0 z
  case distance =>
    rintro _ ⟨A, hA, rfl⟩ nonzero
    obtain ⟨hA, even⟩ := mem_evenSets.1 hA
    exact not_not.1 fun out => (notHeavy unique hA out).elim (nonzero ·.2) fun h => zero_ne_one (even.symm.trans h.1)
  case alone =>
    obtain ⟨z, hz, eq⟩ := coset unique hc.1 hc.2
    obtain ⟨z', hz', eq'⟩ := coset unique hc'.1 hc'.2
    exact add_left_cancel (eq.trans (unique hz hz' ▸ eq'.symm))
  case far => exact not_not.1 fun out => by simpa [none] using coset (none ▸ Set.subsingleton_empty) hc out

end DecodingHard
