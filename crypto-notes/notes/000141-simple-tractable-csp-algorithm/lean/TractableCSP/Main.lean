import TractableCSP.Statements
import TractableCSP.Languages
import TractableCSP.Induction
import TractableCSP.Siggers
import TractableCSP.Bits
import TractableCSP.RunningTime
import TractableCSP.Hardness
import TractableCSP.RankLogic

/-!
# The theorems

Everything in `Statements.lean`, put together from the sections.
-/

namespace TractableCSP
open Finset Complexity

/-! ## The algorithm is correct -/

section
variable {D : Type} [Fintype D] [Nonempty D] {Γ : ConstraintLanguage D}

/-- **With a Taylor polymorphism of arity ℓ, the algorithm is correct from the level K + M N on.** -/
theorem correct_of_taylor {ℓ d r k : ℕ} {w₀ : (Fin ℓ → D) → D} (two_le_d : 2 ≤ d) (two_le_r : 2 ≤ r)
    (small : Fintype.card D ≤ d) (arity : ∀ i, Γ.arity i ≤ r) (polymorphism : IsPolymorphism Γ w₀) (taylor : IsTaylor w₀)
    (level : levelFor ℓ d r ≤ k) {V : Type} [Fintype V] [DecidableEq V] (I : Instance Γ V) :
    Accepts k d I ↔ HasSolution I := by
  -- The polymorphism makes a part A of the domain a Taylor algebra.
  obtain ⟨A, _, _, ⟨R⟩⟩ := exists_taylorRetract polymorphism taylor
  have small : Nat.card A ≤ d := (Finite.card_le_of_embedding R.val).trans (by simpa using small)
  -- The survivors give a stable family over A, and the induction turns that into a solution.
  exact ⟨R.hasSolution two_le_d arity fun _ _ family =>
    multisorted_theorem two_le_r (fun _ => R.taylor) (fun _ => small) (family.lower level), (·.accepts k d)⟩

/-- So the algorithm, with suitable constants, solves every tractable language. -/
theorem Tractable.exists_level (tractable : Tractable Γ) :
    ∃ k d, ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), Accepts k d I ↔ HasSolution I := by
  obtain ⟨ℓ, w₀, polymorphism, taylor⟩ := tractable
  exact ⟨_, _, fun V _ _ => correct_of_taylor (le_max_left 2 _) (le_max_left 2 (univ.sup Γ.arity)) (le_max_right 2 _)
    (fun i => le_max_of_le_right (le_sup (mem_univ i))) polymorphism taylor le_rfl⟩

end

/-- For the arity 4, the level K + M N is the bound of Remark 5.3. -/
theorem levelFor_four (d r : ℕ) : levelFor 4 d r = levelBound d r := by
  have votes : voteArity d 4 = 4 ^ d := max_eq_left (by induction d <;> grind [Nat.one_le_pow])
  rw [levelFor, votes, listLength, mul_right_comm, ← mul_pow]
  rfl

/-- By Siggers's theorem, the Taylor polymorphism can be taken to have the arity 4. -/
theorem explicit_level : ExplicitLevel := by
  intro d r two_le_d two_le_r k level D _ _ Γ ⟨small, arity, tractable⟩ V _ _
  obtain ⟨s, polymorphism, taylor⟩ := tractable.exists_arity_four
  exact correct_of_taylor two_le_d two_le_r small arity polymorphism taylor (levelFor_four d r ▸ level)

theorem main_theorem : MainTheorem :=
  fun d r two_le_d two_le_r => ⟨levelBound d r, explicit_level d r two_le_d two_le_r⟩

theorem level_three_for_bits : LevelThreeForBits := fun k level _ _ _ _ ⟨small, arity, tractable⟩ _ _ _ _ =>
  ⟨hasSolution_of_bits small arity tractable level, (·.accepts k 2)⟩

/-! ## The dichotomy

The theorems `running_time` and `polynomial_time` are in `RunningTime.lean`. -/

theorem dichotomy : Dichotomy := by
  refine fun D _ _ Γ => ⟨fun tractable => ?_, np_complete⟩
  obtain ⟨k, d, correct⟩ := tractable.exists_level
  have solves : {I : Input Γ | Accepts k d I.2} = CSP Γ := Set.ext fun I => correct _ I.2
  exact csp_mem_P (solves ▸ polynomial_time D Γ k d)

/-! ## What the test means -/

theorem mistakes_cancel : MistakesCancel := by
  intro D V _ _ _ _ p k Z z prime size
  have : NeZero p := ⟨prime.ne_zero⟩
  have one_row (m : ℕ) : (m : ZMod p) = 1 ↔ m % p = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt prime.one_lt]
  simp only [extendable_iff_table size, one_row, sum_boole, ZMod.natCast_eq_zero_iff]
  unfold Contains
  congr!

/-! ## The corollaries -/

theorem weakening : Weakening := fun _ _ _ _ _ _ _ k d => ⟨(·.cohomologicalAccepts k), (·.accepts d)⟩

theorem cohomological_corollary : CohomologicalCorollary := by
  intro d r two_le_d two_le_r k level D _ _ Γ tractable V _ _ I
  have correct := explicit_level d r two_le_d two_le_r k level D Γ tractable V I
  exact ⟨fun accepts => correct.1 (accepts.accepts d), (·.cohomologicalAccepts k)⟩

theorem rank_logic_corollary : RankLogicCorollary := by
  intro D _ _ Γ tractable
  obtain ⟨k, d, correct⟩ := tractable.exists_level
  obtain ⟨φ, defines⟩ := accepts_definable Γ k d
  classical
  exact ⟨φ, fun V _ I => (defines V I).trans (correct V I)⟩

end TractableCSP
