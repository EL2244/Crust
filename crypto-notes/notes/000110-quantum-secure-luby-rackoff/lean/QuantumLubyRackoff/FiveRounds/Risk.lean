import Shared.Quantum.Permutation.Oracles
import QuantumLubyRackoff.FiveRounds.Averages
import QuantumLubyRackoff.FiveRounds.Decompression
import QuantumLubyRackoff.FiveRounds.Extending

/-! # Draw the key last

The amplitudes of an ideal state do not depend on the key. So the probabilities that Section 11.2 computes for one database
become bounds on the mean squared norm of the part of the state that a new entry makes bad. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum IdealOracle

variable {G : Type} [Fintype G]
local notation "N" => Fintype.card G

variable (G) in
/-- So few entries that the bound of the theorem is below 1. -/
structure Few (t : ℕ) : Prop where
  linear : (t / N : ℝ) ≤ 1 / 144
  cubic : (t ^ 3 / N : ℝ) ≤ 1 / 36

theorem Few.mono {m t : ℕ} (h : Few G t) (le : m ≤ t) : Few G m :=
  ⟨le_trans (by gcongr) h.linear, le_trans (by gcongr) h.cubic⟩

variable [DecidableEq G] [AddCommGroup G] {k : Key G} {keys : Law (Key G)} {s : Bool} {x : G × G} {t : ℕ}
  {I J : Finset (Entry G)} {φ ψ : Ket (Finset (Entry G))}

/-- The database is good, and the query's word a is new to it. -/
def Safe (k : Key G) (s : Bool) (x : G × G) (J : Finset (Entry G)) : Prop := Good k J ∧ ¬Repeats k s x J

theorem Good.safe (good : Good k I) (h : I ∈ extensions ((ideal G).forget (s, x)) J) : Safe k s x J := by
  obtain ⟨new, y, rfl⟩ := exists_answer h
  refine ⟨good.mono (subset_insert _ _), fun ⟨e, he, same⟩ => new ⟨y, ?_⟩⟩
  rwa [← good.1.injOn s (mem_insert_of_mem he) (mem_insert_self _ J) (by rw [same, word, pick_entry])]

theorem IsRigid.isDatabase (h : IsRigid k I) : (ideal G).IsDatabase I := isDatabase_permutation.2 fun _ he _ he' =>
  ⟨fun same => congrArg _ (h.injOn false he he' (congrArg (mix k false) same)),
    fun same => congrArg _ (h.injOn true he he' (congrArg (mix k true) same))⟩

open Classical in
/-- The answers that a permutation cannot give are among the bad ones, so leaving them out only lowers the risk. -/
theorem Safe.fraction_le (safe : Safe k s x J) (new : ¬(ideal G).Defined (s, x) J) :
    (#{I ∈ extensions ((ideal G).forget (s, x)) J | ¬Good k I} / #(extensions ((ideal G).forget (s, x)) J) : ℝ) ≤
      risk k s x J := by
  have compare {b g b' g' : ℕ} (good : g ≤ g') (all : g' + b' ≤ g + b) : (b' / (g' + b' : ℕ) : ℝ) ≤ b / (g + b : ℕ) := by
    rcases Nat.eq_zero_or_pos (g' + b') with zero | pos
    · rw [zero, Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (mod_cast pos) (mod_cast pos.trans_le all)]
      exact_mod_cast (by nlinarith [Nat.mul_le_mul (show b' ≤ b by omega) good] : b' * (g + b) ≤ b * (g' + b'))
  have answers := card_filter_add_card_filter_not (s := univ) fun y => Good k (insert ((ideal G).entry (s, x) y) J)
  have possible := card_filter_add_card_filter_not (s := extensions ((ideal G).forget (s, x)) J) (Good k)
  rw [risk, ite_eq_left (show _ ∧ _ from safe), ← Nat.cast_pow, sq, ← Fintype.card_prod, ← card_univ, ← answers, ← possible]
  refine compare (card_le_card_of_injOn _ (fun y hy => ?_) (insert_entry_injective new).injOn) ?_
  · have good := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨insert_mem_extensions new (mem_answers.2 good.1.isDatabase), good⟩
  · rw [answers, possible, card_extensions_forget new]
    exact card_le_univ _

variable [Module (ZMod 2) G]

/-- Little of the state has an entry whose word a the query repeats. -/
theorem Universal.repeating_le (universal : Universal keys) (h : Absent (ideal G) (s, x) t φ) :
    (keys.ex fun k => normSq (proj (fun J => Good k J ∧ Repeats k s x J) *ᵥ φ)) ≤ 1 * (t / N) * normSq φ := by
  classical
  refine le_trans (keys.ex_mono fun k => sum_le_sum fun J _ => ?_)
    (ex_weighted_le (w := fun k J => if Repeats k s x J then 1 else 0) fun J ne => ?_)
  · rw [proj_mulVec]
    by_cases good : Good k J <;> by_cases repeats : Repeats k s x J <;> simp [good, repeats]
  · rw [← Law.pr_eq, one_mul]
    exact (universal.pr_repeats_le (h J ne).2.1).trans (by gcongr; exact (h J ne).2.2)

/-- Little of the rest is made bad by its new entry. -/
theorem Universal.turning_bad_le (universal : Universal keys) (few : Few G t) (h : Absent (ideal G) (s, x) t φ) :
    (keys.ex fun k => normSq (proj (¬Good k ·) *ᵥ fill (ideal G) (s, x) *ᵥ proj (Safe k s x) *ᵥ φ)) ≤
      5.085 * (t / N) * normSq φ := by
  classical
  simp only [fill, normSq_proj_spread disjoint_extensions]
  refine le_trans (keys.ex_mono fun k => sum_le_sum fun J _ => ?_) (ex_weighted_le (w := fun k => risk k s x) fun J ne => ?_)
  · rw [proj_mulVec]
    by_cases zero : φ J = 0
    · simp [zero]
    split_ifs with safe
    · exact mul_le_mul_of_nonneg_right (safe.fraction_le (h J zero).2.1) (sq_nonneg _)
    · simpa using mul_nonneg risk_nonneg (sq_nonneg ‖φ J‖)
  · have size : (#J : ℝ) ≤ t := mod_cast (h J ne).2.2
    rw [← mul_div_assoc]
    refine universal.ex_risk_le.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    linarith [mul_le_mul size (few.mono (h J ne).2.2).cubic (by positivity) t.cast_nonneg, t.cast_nonneg (α := ℝ)]

/-- **Lemma 11.7.** Decompression hardly changes the norm of the bad part of an ideal state. -/
theorem bad_databases (universal : Universal keys) (few : Few G t) (h : IdealState (ideal G) (s, x) t ψ) :
    |(rms keys fun k => proj (¬Good k ·) *ᵥ (ideal G).compress (s, x) *ᵥ ψ) - rms keys fun k => proj (¬Good k ·) *ᵥ ψ| ≤
      2.47 * √(t / N) * ‖ψ‖₂ := by
  classical
  have split (k : Key G) (φ : Ket (Finset (Entry G))) :
      normSq (proj (¬Good k ·) *ᵥ fill (ideal G) (s, x) *ᵥ proj (Good k) *ᵥ φ) ≤
        normSq (proj (fun J => Good k J ∧ Repeats k s x J) *ᵥ φ) +
          normSq (proj (¬Good k ·) *ᵥ fill (ideal G) (s, x) *ᵥ proj (Safe k s x) *ᵥ φ) := by
    rw [fill, normSq_proj_spread disjoint_extensions, normSq_proj_spread disjoint_extensions, normSq,
      ← sum_add_distrib]
    refine sum_le_sum fun J _ => ?_
    rw [proj_mulVec, proj_mulVec, proj_mulVec]
    by_cases good : Good k J
    · by_cases repeats : Repeats k s x J
      · simpa [Safe, good, repeats] using mul_le_of_le_one_left (sq_nonneg ‖φ J‖) (div_le_one_of_le₀
          (Nat.cast_le.2 (card_filter_le (extensions ((ideal G).forget (s, x)) J) (¬Good k ·))) (Nat.cast_nonneg _))
      · simp [Safe, good, repeats]
    · simp [Safe, good]
  have absent := absent_of_ideal h
  have small := rms_le_mul_sqrt (C := 6.085) (u := t / N) (φ := proj (¬(ideal G).Defined (s, x) ·) *ᵥ ψ) 2.47 <|
    (keys.ex_mono fun k => split k (proj (¬(ideal G).Defined (s, x) ·) *ᵥ ψ)).trans <| by
      rw [Law.ex_add]
      linarith [universal.repeating_le absent, universal.turning_bad_le few absent]
  refine le_trans ?_ (small.trans (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ ψ) (by positivity)))
  have change (k : Key G) := abs_sub_le_iff.1 (norm_outside_compress h (P := Good k) Good.mono)
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (rms_le_add fun k => sub_le_iff_le_add.1 (change k).1),
    sub_le_iff_le_add.2 (rms_le_add fun k => sub_le_iff_le_add.1 (change k).2)⟩

end QuantumLubyRackoff.Five
