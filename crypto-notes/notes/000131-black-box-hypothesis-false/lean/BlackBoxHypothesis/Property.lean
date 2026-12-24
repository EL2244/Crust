import BlackBoxHypothesis.Family
import BlackBoxHypothesis.Tests

/-!
# The counterexample (Definition 5.1 and Lemma 5.2)

A key *matches* a function if the errors of the function, as judged by the key, pass all the tests. The property asks: is there a
matching key, and does it begin with 1? Circuits do not enter into this, so the language is semantic.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography

/-- The string begins with 1. -/
def BeginsWithOne {n : ℕ} (w : Str n) : Prop := (List.ofFn w).head? = some 1

@[ptime] theorem pdec_beginsWithOne {α : Type} {e : α → Tree} {n : α → ℕ} {w : ∀ a, Str (n a)} (hw : PTime e w) :
    PDec e fun a => BeginsWithOne (w a) := by
  have length := PTime.of_listed_fin hw.listed
  unfold BeginsWithOne
  ptime

namespace ExtractableFamily

variable (F : ExtractableFamily) (A : DiscrepancySets) {n : ℕ} {h : BoolFun}

/-- The key `k` matches `h` if `err_{k,h̃}` lies in `Z_{δ/2}`. That `h` has `N'` inputs is asked in `property`. -/
def Matches (k : F.Key n) (h : BoolFun) : Prop := F.err k (F.vector n h) ∈ A.nearlyZero (1 / (2 * F.q n : ℕ))

/-- **Definition 5.1.** The property `Π` of being matched by a key that begins with 1. -/
def property : Set BoolFun := {h | ∃ n, h.inputs = F.arity n ∧ ∃ k : F.Key n, F.Matches A k h ∧ BeginsWithOne k.1}

/-- A key matches its own functions. -/
theorem matches_member (k : F.Key n) (ρ) : F.Matches A k (F.member k ρ) := by
  rw [Matches, vector_member]
  exact DiscrepancySets.mem_nearlyZero_of_eq_zero (by have := F.q_pos n; positivity) (F.err_eval k ρ)

/-- The thresholds use up only half of the extractor's tolerance. -/
theorem half_add_half (n : ℕ) : (1 / (2 * F.q n : ℕ) + 1 / (2 * F.q n : ℕ) : ℝ) = 1 / F.q n := by
  push_cast
  ring

variable {F A}

theorem Matches.errorRate_le {k : F.Key n} (matched : F.Matches A k h) : F.errorRate k (F.vector n h) ≤ 1 / (2 * F.q n : ℕ) :=
  F.acceptance_err k _ ▸ DiscrepancySets.acceptance_le_of_mem_nearlyZero matched

/-- **Lemma 5.2.** The extractor finds a matching key in any circuit for the function. -/
theorem Matches.extracted {k : F.Key n} (matched : F.Matches A k h) {C} (computes : Netlist.run C = F.vector n h) :
    9 / 10 ≤ (unif _).pr fun r => F.extract ⟨n, C⟩ r = k := by
  refine F.extracts n k C ?_
  rw [computes, ← F.half_add_half]
  exact le_add_of_le_of_nonneg matched.errorRate_le (by positivity)

/-- **Lemma 5.2.** No function is matched by two keys for the same `n`, since the extractor would have to output both. -/
theorem Matches.unique {k k' : F.Key n} (first : F.Matches A k h) (second : F.Matches A k' h) : k = k' := by
  obtain ⟨C, computes⟩ := hasCirc_iff_run.1 (HasCirc.table (F.vector n h))
  have both := Law.le_pr_and (unif _) (F.extract ⟨n, _, C⟩ · = k) (F.extract ⟨n, _, C⟩ · = k')
  obtain ⟨r, rfl, rfl⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le
    (by linarith [first.extracted (C := ⟨_, C⟩) computes, second.extracted (C := ⟨_, C⟩) computes]) both)
  rfl

variable (F A)

/-- On the family, the property is the first bit of the key. -/
theorem member_mem_property (k : F.Key n) (ρ) : F.member k ρ ∈ F.property A ↔ BeginsWithOne k.1 := by
  refine ⟨?_, fun one => ⟨n, rfl, k, F.matches_member A k ρ, one⟩⟩
  rintro ⟨n', inputs, k', matched, one⟩
  obtain rfl : n = n' := F.arity_strictMono.injective inputs
  rwa [(F.matches_member A k ρ).unique matched]

end ExtractableFamily

end BlackBoxHypothesis
