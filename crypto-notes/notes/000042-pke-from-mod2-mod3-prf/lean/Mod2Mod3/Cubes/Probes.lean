import Mod2Mod3.Cubes.Questions
import Mod2Mod3.Cubes.Repetition
import Shared.Complexity.Math.Counting
import Shared.Probability.RandomLinear

/-! # One list of questions for all keys

Let there be at most 2^a d rows, and take a uniform probe with a directions and 2d + 2 further vectors. A given row survives
with probability 2^-a. If it does, then with probability 1/2 at most 2d others survive, and then with probability 1/2 the
vectors span. By a union bound, a short list of probes catches every row of every key. -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {n a d e : ℕ} {S W : Finset (Str n)} {κ κ' : Str n}

/-! ## Few rows survive -/

theorem pr_dotProduct_eq (nonzero : κ ≠ 0) (c : F2) : ((unif (Str n)).pr fun z => κ ⬝ᵥ z = c) = 1 / 2 := by
  simpa using pr_eq_of_unif (law_dotProduct nonzero) c

theorem pr_forall_dotProduct_eq (nonzero : κ ≠ 0) (c : F2) :
    ((unif (Fin a → Str n)).pr fun z => ∀ i, κ ⬝ᵥ z i = c) = 1 / 2 ^ a := by
  rw [pr_unif_forall (κ ⬝ᵥ · = c), pr_dotProduct_eq nonzero, Fintype.card_fin, one_div_pow]

/-- Distinct nonzero rows survive independently. -/
theorem pr_both_survive_le (nonzero : κ ≠ 0) (distinct : κ' ≠ κ) :
    ((unif (Fin a → Str n)).pr fun z => Survives κ z ∧ Survives κ' z) ≤ 1 / 2 ^ a / 2 ^ a := by
  have other : ((unif (Str n)).pr fun z => κ' ⬝ᵥ z = 1) ≤ 1 / 2 := by
    by_cases zero : κ' = 0
    · simp [zero]
    · exact (pr_dotProduct_eq zero 1).le
  have count : 2 * ((unif (Str n)).pr fun z => κ ⬝ᵥ z = 1 ∧ κ' ⬝ᵥ z = 1) + ((unif (Str n)).pr fun z => (κ' - κ) ⬝ᵥ z = 1) =
      ((unif (Str n)).pr fun z => κ ⬝ᵥ z = 1) + (unif (Str n)).pr fun z => κ' ⬝ᵥ z = 1 := by
    simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add, sub_dotProduct]
    refine congrArg _ (funext fun z => ?_)
    rcases F2.eq_zero_or_one (κ ⬝ᵥ z) with h | h <;> rcases F2.eq_zero_or_one (κ' ⬝ᵥ z) with h' | h' <;>
      simp +decide [h, h', one_add_one_eq_two]
  rw [pr_dotProduct_eq nonzero, pr_dotProduct_eq (sub_ne_zero.2 distinct)] at count
  simp only [Survives, ← forall_and]
  rw [pr_unif_forall fun z => κ ⬝ᵥ z = 1 ∧ κ' ⬝ᵥ z = 1, Fintype.card_fin, ← one_div_pow, ← div_pow]
  gcongr
  linarith

/-- Given that κ survives, at most d other rows survive on average. Apply Markov's inequality. -/
theorem pr_survives_with_few (few : #S ≤ 2 ^ a * d) (nonzero : κ ≠ 0) :
    1 / 2 ^ a / 2 ≤ (unif (Fin a → Str n)).pr fun z => Survives κ z ∧ #{κ' ∈ S.erase κ | Survives κ' z} ≤ 2 * d := by
  have mean : ((unif (Fin a → Str n)).ex fun z => #{κ' ∈ S.erase κ | Survives κ z ∧ Survives κ' z}) ≤ d / 2 ^ a :=
    calc _ = _ := Law.ex_card_filter ..
      _ ≤ #(S.erase κ) • (1 / 2 ^ a / 2 ^ a : ℝ) :=
          sum_le_card_nsmul _ _ _ fun κ' h => pr_both_survive_le nonzero (ne_of_mem_erase h)
      _ ≤ (2 ^ a * d) • (1 / 2 ^ a / 2 ^ a : ℝ) := nsmul_le_nsmul_left (by positivity) (card_erase_le.trans few)
      _ = _ := by simp [field]
  have crowded : ((unif (Fin a → Str n)).pr fun z => Survives κ z ∧ ¬#{κ' ∈ S.erase κ | Survives κ' z} ≤ 2 * d) ≤
      1 / 2 ^ a / 2 :=
    calc _ ≤ (unif (Fin a → Str n)).pr fun z => (2 * d + 1 : ℝ) ≤ #{κ' ∈ S.erase κ | Survives κ z ∧ Survives κ' z} :=
          Law.pr_mono _ fun z ⟨survives, many⟩ => by simp only [survives, true_and]; exact_mod_cast not_le.1 many
      _ ≤ d / 2 ^ a / (2 * d + 1) := (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) (by positivity)).trans (by gcongr)
      _ ≤ _ := by field_simp; linarith
  have total := ((unif (Fin a → Str n)).pr_and_add_pr_and_not (Survives κ)
    fun z => #{κ' ∈ S.erase κ | Survives κ' z} ≤ 2 * d).trans (pr_forall_dotProduct_eq nonzero 1)
  linarith

/-! ## The vectors span -/

/-- If no nonzero combination of the rows is orthogonal to all vectors b, then a row is a linear function of its inner
products with them. -/
theorem spans_of_forall_eq_zero {b : Fin e → Str n}
    (h : ∀ v ∈ Submodule.span F2 (W : Set (Str n)), (∀ j, v ⬝ᵥ b j = 0) → v = 0) : Spans b W := by
  intro i
  let form (x : Str n) := ((dotProductBilin F2 F2).flip x).domRestrict (Submodule.span F2 (W : Set (Str n)))
  have combination : form (Pi.single i 1) ∈ Submodule.span F2 (Set.range fun j => form (b j)) :=
    mem_span_of_iInf_ker_le_ker fun v zero => by simp [form, h v v.2 (by simpa [form] using zero)]
  obtain ⟨c, same⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 combination
  refine ⟨c, fun κ mem => ?_⟩
  simpa [form, corner, dotProduct_sum] using LinearMap.congr_fun same ⟨κ, Submodule.subset_span mem⟩

/-- The rows have at most 2^(e - 1) combinations, and a nonzero one is orthogonal to e uniform vectors with probability 2^-e. -/
theorem pr_spans (few : #W < e) : 1 / 2 ≤ (unif (Fin e → Str n)).pr fun b => Spans b W := by
  classical
  let U := Submodule.span F2 (W : Set (Str n))
  have missed (v : U) : ((unif (Fin e → Str n)).pr fun b => (∀ j, v.1 ⬝ᵥ b j = 0) ∧ v.1 ≠ 0) ≤ 1 / 2 ^ e := by
    by_cases zero : v.1 = 0
    · simp [zero]
    · exact (Law.pr_mono _ fun _ => And.left).trans (pr_forall_dotProduct_eq zero 0).le
  have small : Fintype.card U * 2 ≤ 2 ^ e := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos ((finrank_span_finset_le_card W).trans_lt few)
  have rare : ((unif (Fin e → Str n)).pr fun b => ¬Spans b W) ≤ 1 / 2 :=
    calc _ ≤ (unif (Fin e → Str n)).pr fun b => ∃ v : U, (∀ j, v.1 ⬝ᵥ b j = 0) ∧ v.1 ≠ 0 :=
          Law.pr_mono _ fun b fails => by_contra fun none =>
            fails (spans_of_forall_eq_zero fun v mem zero => by_contra fun nonzero => none ⟨⟨v, mem⟩, zero, nonzero⟩)
      _ ≤ Fintype.card U * (1 / 2 ^ e) := Law.pr_exists_le_card_mul_const _ missed
      _ ≤ 1 / 2 := by field_simp; exact_mod_cast small
  rw [Law.pr_not] at rare
  linarith

/-! ## The list -/

/-- A uniform probe has a fair chance of catching a given row. -/
theorem pr_catches (few : #S ≤ 2 ^ a * d) (nonzero : κ ≠ 0) :
    1 / (4 * 2 ^ a) ≤ (unif (Probe n a (2 * d + 2))).pr fun p => Catches p S κ := by
  calc (1 / (4 * 2 ^ a) : ℝ) = 1 / 2 * (1 / 2 ^ a / 2) := by ring
    _ ≤ 1 / 2 * _ := mul_le_mul_of_nonneg_left (pr_survives_with_few few nonzero) (by norm_num)
    _ ≤ _ := ?_
  rw [pr_unif_prod, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  split_ifs with good
  · rw [filter_erase] at good
    have survivors := pred_card_le_card_erase.trans good.2
    rw [mul_one]
    exact (pr_spans (W := {κ' ∈ S | Survives κ' z}) (by omega)).trans (Law.pr_mono _ fun b spans => ⟨good.1, spans⟩)
  · rw [mul_zero]
    exact Law.pr_nonneg ..

/-- One list of probes catches every nonzero row among any 2^a d rows. -/
theorem exists_probes (n a d : ℕ) {N : ℕ} (long : 4 * 2 ^ a * ((n + 1) * (2 ^ a * d) + n) ≤ N) :
    ∃ probe : Fin N → Probe n a (2 * d + 2), ∀ S κ, #S ≤ 2 ^ a * d → κ ≠ 0 → ∃ i, Catches (probe i) S κ := by
  let demands := {S ∈ (univ : Finset (Str n)).powerset | #S ≤ 2 ^ a * d} ×ˢ (univ.erase (0 : Str n))
  have count : #demands < 2 ^ ((n + 1) * (2 ^ a * d) + n) := by
    rw [card_product, pow_add, pow_mul]
    refine Nat.mul_lt_mul_of_le_of_lt ((card_filter_powerset_card_le ..).trans (Nat.pow_le_pow_left ?_ _))
      (by simp) (by positivity)
    simpa using Nat.pow_lt_pow_right one_lt_two n.lt_succ_self
  have rare := (unif (Fin N → Probe n a (2 * d + 2))).pr_exists_mem_le_card_mul demands
    (E := fun demand probe => ∀ i, ¬Catches (probe i) demand.1 demand.2) fun ⟨S, κ⟩ mem => by
      obtain ⟨few, nonzero⟩ : #S ≤ 2 ^ a * d ∧ κ ≠ 0 := by simpa [demands] using mem
      exact pr_misses_le (E := (Catches · S κ)) (by positivity) (by simpa using pr_catches few nonzero) long
  obtain ⟨probe, -, good⟩ := Law.exists_not_of_pr_lt_one _ (rare.trans_lt (by field_simp; exact_mod_cast count))
  exact ⟨probe, fun S κ few nonzero => not_forall_not.1 fun missed => good ⟨(S, κ), by simp [demands, few, nonzero], missed⟩⟩

end Mod2Mod3
