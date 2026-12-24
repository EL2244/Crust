import QuantumIdealCipher.Square.AllQueries
import QuantumIdealCipher.Convert.RankTest

/-! # A guard for the size of the simulator's memory

After `j` calls, all the simulator's entries arise by completions from at most `j` of them, however many queries went to
the cipher (Lemma 14.1 of the paper). The guard checks the real database, converts it, and tests this. It also tests
that the pool has not moved further than `j` calls could move it. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {J : Joint net} {V : Type} [AddCommGroup V] {t j H δ : ℕ}

/-- A run on sketches stays in a set of control values that no step leaves. -/
theorem TestCircuit.Preserves.foldl_mem {C W : Type} [Fintype W] [DecidableEq W] {T : TestCircuit C W} {A : Set C}
    (h : T.Preserves A) {u : C × Knowledge W V} (start : u.1 ∈ A) :
    (T.foldl (fun state S => S.runKnowledge state) u).1 ∈ A :=
  T.foldlRecOn (motive := fun u : C × Knowledge W V => u.1 ∈ A) _ start fun u inside S mem => by
    cases S <;> exact h _ mem _ inside u.2.Passes

namespace Joint
open Classical
variable [Module F2 V] {F : Oracle net.roundShape V} {K : Submodule F2 V} {Ψ : J.Circuit}

variable (J) in
/-- The real database is proper with at most `t` entries, and the ideal world is as small as after `j` calls. -/
structure Ranked (t j H : ℕ) ⦃V : Type⦄ [AddCommGroup V] [Module F2 V] (F : Oracle net.roundShape V)
    (K : Submodule F2 V) : Prop where
  proper : Proper t (F.held K)
  rank : RankAtMost F (ideal F K) j
  height : J.HeightAtMost F K H

/-- Tests whether three cells of the simulator's table hold consecutive entries of a chain. -/
def linkTest (k : Fin J.cells × Fin J.cells × Fin J.cells) : Form J.Register :=
  let cell (i : Fin J.cells) (p : net.roundShape.Part) : Form J.Register := .reg (.rounds (i, p))
  Sim.link (cell k.1) (cell k.2.1) (cell k.2.2)

variable (J) in
/-- Records whether the simulator's table has rank at most `j` and the pool has height at most `H`. -/
def rankStep (j H : ℕ) : Step J.Control J.Register :=
  checkStep .ranked .equality (fun _ => linkTest) fun c linked =>
    Convert.RankTest c.rounds.1 (linked ·) j ∧ ∃ h : ℤ, |h| ≤ H ∧ Pool.flags J.pool h = c.pool

def rankGuard (Ψ : J.Circuit) (t j H : ℕ) : Guard J.Control J.Register where
  circuit := (J.check t).circuit ++ (Ψ ++ [J.rankStep j H])
  verdict c := (J.check t).verdict c && c.passed .ranked

theorem sums_linkTest (Y : J.Contents V) (a b c : Fin J.cells) :
    Sums Y.words (linkTest (a, b, c))
      (Sim.link (fun p => Y.rounds.2 (a, p)) (fun p => Y.rounds.2 (b, p)) fun p => Y.rounds.2 (c, p)) := by
  have word (k) : Sums Y.words (.reg (.rounds k)) (Y.rounds.2 k) := .reg rfl
  refine .add (.add ?_ (word _)) (word _)
  split_ifs
  · exact word _
  · exact (word _).add (word _)

/-- On the ideal database, the last step finds what it should. -/
theorem rankStep_moves {Y : J.Contents V} (holds : Y.IsIdeal F K) (fits : FitsIn F K J.cells) (room : H ≤ J.pool)
    (passed : Criterion → Bool) :
    TestCircuit.Moves [J.rankStep j H] K (Y.sketch passed)
      ((Y.control passed).record .ranked (RankAtMost F (ideal F K) j ∧ |Y.height| ≤ H), Y.words) := by
  have height : (∃ h : ℤ, |h| ≤ H ∧ Pool.flags J.pool h = Pool.flags J.pool Y.height) ↔ |Y.height| ≤ H :=
    ⟨fun ⟨h, low, same⟩ => Pool.height_eq_of_flags (by omega) holds.height same ▸ low, fun low => ⟨_, low, rfl⟩⟩
  have rank : Convert.RankTest Y.rounds.1.1 (fun k => (knowledge K Y.words).Passes .equality (linkTest k)) j ↔
      RankAtMost F (ideal F K) j := by
    refine Convert.rankTest_iff holds.rounds (fits.generic.ideal_subset_entries fits.fg) saturated_ideal
      fits.ideal_cycles fun a b c => ?_
    rw [decide_eq_true_eq, Knowledge.equality_iff]
    exact ⟨fun zero => (sums_linkTest Y a b c).2.symm.trans zero.2, (· ▸ sums_linkTest Y a b c)⟩
  rw [← height, ← rank]
  exact checkStep_moves ..

/-- What follows the check does not touch its records. -/
theorem admits_check_of_rankGuard (converts : Converts Ψ δ) {m : Sketch J.Control J.Register V}
    (admits : (rankGuard Ψ t j H).Admits K m) : (J.check t).Admits K m := by
  by_contra rejects
  have map : Ψ.Preserves {c | ¬(J.check t).verdict c} := fun S mem c rejected passes => by
    have same : (S.next passes c).passed = c.passed := converts.records c.passed S mem c rfl passes
    simpa only [Set.mem_ofPred_eq, check, same] using rejected
  have last : TestCircuit.Preserves [J.rankStep j H] {c | ¬(J.check t).verdict c} :=
    checkStep_preserves _ _ _ _ fun c rejected => by simpa [check, Control.pass_apply] using rejected
  have accepted := (Bool.and_eq_true_iff.1 admits).1
  rw [rankGuard, List.foldl_append] at accepted
  exact (map.append last).foldl_mem rejects accepted

/-- On a proper real database, the guard runs to its end and gives the right verdict. -/
theorem rankGuard_moves (converts : Converts Ψ δ) (pool : H + δ ≤ J.pool) {X : J.Contents V}
    (real : X.IsReal (F.held K)) (proper : Proper t (F.held K)) (fits : FitsIn F K J.cells) :
    ∃ m, (rankGuard Ψ t j H).circuit.Moves K X.sketch m ∧ ((rankGuard Ψ t j H).verdict m.1 ↔ J.Ranked t j H F K) := by
  obtain ⟨Y, holds, -, moves⟩ := converts.forward fits real (by omega)
  refine ⟨_, (real.passes proper (F.reduced_held K)).append ((moves _).append (rankStep_moves holds fits (by omega) _)),
    ?_⟩
  calc _ ↔ RankAtMost F (ideal F K) j ∧ |Y.height| ≤ H := by simp [rankGuard, check, Contents.control, findings]
    _ ↔ _ := ⟨fun ⟨rank, low⟩ => ⟨proper, rank, heightAtMost_of_moves real holds (moves _) low⟩,
        fun ranked => ⟨ranked.rank, ranked.height X Y real holds ⟨_, moves _⟩⟩⟩

theorem recognizes_rankGuard (converts : Converts Ψ δ) (pool : H + δ ≤ J.pool) (cells : net.capacity t ≤ J.cells) :
    Recognizes (rankGuard Ψ t j H) (J.Ranked t j H) where
  checks _ _ accepted :=
    ⟨t, Guard.accepts_iff_admits.2 (admits_check_of_rankGuard converts (Guard.accepts_iff_admits.1 accepted))⟩
  sound generic fg real admits := by
    have proper := (real.admits_iff.1 (admits_check_of_rankGuard converts admits)).1
    obtain ⟨m, moves, verdict⟩ := rankGuard_moves (j := j) converts pool real proper
      ((generic.fitsIn fg proper.good proper.size).of_le cells)
    exact verdict.1 ((Guard.admits_iff moves).1 admits)
  complete generic fg real ranked := by
    obtain ⟨m, moves, verdict⟩ := rankGuard_moves (j := j) converts pool real ranked.proper
      ((generic.fitsIn fg ranked.proper.good ranked.proper.size).of_le cells)
    exact ⟨m, moves, verdict.2 ranked⟩

theorem rankStep_cost (kind : TestKind) : TestCircuit.cost [J.rankStep j H] kind ≤ (J.cells ^ 2 : ℕ) := by
  refine (checkStep_cost ..).trans (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩)
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_self J.cells)).trans_eq (by ring)

namespace Bridge
variable (B : J.Bridge)

theorem watches_rankGuard (pool : H + B.draws ≤ J.pool) (cells : net.capacity t ≤ J.cells)
    (cost : ∀ kind, (J.check t).circuit.cost kind + (B.Ψ.cost kind + (J.cells ^ 2 : ℕ)) ≤ B.small kind) :
    B.Watches (rankGuard B.Ψ t j H) (J.Ranked t j H) where
  toRecognizes := recognizes_rankGuard B.converts pool cells
  preserves := check_preserves.append (B.converts.few_ciphers.append (checkStep_preserves _ _ _ _ fun _ few => few))
  cost kind := by
    rw [rankGuard, TestCircuit.cost_append, TestCircuit.cost_append]
    exact (add_le_add le_rfl (add_le_add le_rfl (rankStep_cost kind))).trans (cost kind)

/-- Before the first query there is nothing to rank, and the check alone is enough. -/
theorem watches_first : B.Watches (J.check 0) (J.Ranked 0 0 H) := by
  refine ⟨⟨recognizes_check.checks, fun {V} _ _ F K X generic fg real admits => ?_,
    fun generic fg real ranked => recognizes_check.complete generic fg real ranked.proper⟩,
    check_preserves, B.check_cost 0⟩
  have proper := (real.admits_iff.1 admits).1
  have nothing := generic.nothingHeld fg proper
  refine ⟨proper, ⟨F.held K, generic.held_finite fg, proper.size, ?_⟩, ?_⟩
  · rw [nothing.rounds, (Set.ncard_eq_zero (generic.generated_finite fg)).1 (Nat.le_zero.1 nothing.fits.rounds)]
  · refine heightAtMost_of_moves real ?_ (.refl _) (by simp [real.level])
    rw [Contents.IsIdeal, nothing.rounds, nothing.ciphers]
    exact (nothing.real ▸ real).toHolds

end Bridge
end Joint
end QuantumIdealCipher
