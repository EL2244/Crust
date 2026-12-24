import BlackBoxHypothesis.Circuits
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Budget
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-!
# The outputs of a generator are a discrepancy set

Below, "polynomial time from the code `budget id`" is the library's way to say "time `2 ^ O(j)` on the input `j`".
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset Filter

/-- The list of the outputs of `G`, one for each seed. -/
def outputs {Ω : Type} [Coded Ω] [Finite Ω] {M : ℕ} (G : Ω → Str M) : List (List F2) := (allOf Ω).map fun ω => List.ofFn (G ω)

section
variable {Ω : Type} [Coded Ω] [Fintype Ω] {M : ℕ} (G : Ω → Str M)

theorem length_of_mem_outputs : ∀ x ∈ outputs G, x.length = M := by simp [outputs]

variable [Nonempty Ω]

theorem outputs_ne_nil : outputs G ≠ [] :=
  List.ne_nil_of_mem (List.mem_map.2 ⟨Classical.ofNonempty, mem_allOf _, rfl⟩)

theorem averageOn_outputs (g : BoolFun) : g.averageOn (outputs G) = (law G).pr fun y => g.onString (List.ofFn y) = 1 := by
  classical
  have all : (allOf Ω).toFinset = univ := by ext; simp
  rw [pr_law, pr_unif, ← all, nodup_allOf.card_eq_countP]
  simp [BoolFun.averageOn, outputs, length_allOf, Function.comp_def]

/-- A function of size `M` has at most `M` inputs, so it is one of the tests that the generator fools. -/
theorem accurate_outputs {G : Ω → Str M} {ε : ℝ} (fools : Pseudorandom (law G) M ε) {g : BoolFun} (small : g.HasSize M) :
    |g.averageOn (outputs G) - g.acceptance| ≤ ε := by
  obtain ⟨gates, circ, size⟩ := BoolFun.hasSize_iff.1 small
  have fits : g.inputs ≤ M := by omega
  rw [averageOn_outputs, BoolFun.acceptance, ← pr_unif_comp (law_restrict (Fin.castLE_injective fits))]
  simp only [BoolFun.onString_ofFn_of_le fits]
  exact fools _ ((circ.comp_proj (f := fun (y : Str M) i => y (Fin.castLE fits i)) (by fun_prop)).mono (by omega))

end

/-- **Generators with `2 ^ O(j)` seeds give explicit discrepancy sets.** For the finitely many `j` at which the generator may
fail, the set consists of all strings. -/
theorem exists_explicit_of_generator {Ω : ℕ → Type} [∀ j, Coded (Ω j)] [∀ j, Fintype (Ω j)] [∀ j, Nonempty (Ω j)]
    (G : ∀ j, Ω j → Str (2 ^ j)) (table : PTime (budget id) G)
    (fools : ∀ᶠ j in atTop, Pseudorandom (law (G j)) (2 ^ j) (1 / 2 ^ j)) : ∃ A : DiscrepancySets, A.IsExplicit := by
  obtain ⟨j₀, fools⟩ := eventually_atTop.1 fools
  let everything (j : ℕ) := outputs fun x : Str (2 ^ j) => x
  let set (j : ℕ) := if j₀ ≤ j then outputs (G j) else everything j
  have level := ptime_level
  have size := ptime_two_pow
  have seeds := table.listed
  have time : PTime (budget id) set := by
    obtain ⟨first, hfirst⟩ : ∃ first, first = (List.range j₀).map everything := ⟨_, rfl⟩
    refine PTime.congr (f := fun j => if j₀ ≤ j then outputs (G j) else first.getD j []) (by unfold outputs; polytime) fun j => ?_
    by_cases h : j₀ ≤ j
    · simp [set, h]
    · simp [set, h, hfirst, not_le.1 h]
  have explicit : PolyTimeIn (fun j => 2 ^ j) set := (polyTimeIn_pow_iff (.const 2) .self).2 time
  refine ⟨⟨set, fun j => ?_, fun j => ?_, ?_, fun j g small => ?_⟩, explicit⟩
  · simp only [set]
    split_ifs <;> exact outputs_ne_nil _
  · simp only [set]
    split_ifs <;> exact length_of_mem_outputs _
  · obtain ⟨c, short⟩ := (pbound_paddedBy_iff (T := fun j : ℕ => 2 ^ j)).1 time.length.pbound
    refine ⟨2 * c, fun j => (short j).trans ?_⟩
    rw [mul_right_comm, pow_mul, codeLength_eq, size_enc_nat]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.pow_le_pow_right two_pos (by omega : j + 2 ≤ 2 * (j + 1)))) c
    have := @Nat.lt_two_pow_self j
    rw [pow_add]
    omega
  · simp only [set]
    split_ifs with h
    · exact accurate_outputs (fools j h) small
    · exact accurate_outputs ((Indist.of_eq law_id).mono le_rfl (by positivity)) small

end BlackBoxHypothesis.ImpagliazzoWigderson
