import RigidMatrices.Halving.Last
import RigidMatrices.Halving.Stages
import RigidMatrices.Prover.Rules

/-!
# Proofs by repeated halving

A proof is a sequence of systems. The first expresses the given constraints, each of the others replaces the one before
it by a round of halving, and the last is small enough to be solved. Such proofs are sound, the verifier can afford to
check them, and the prover finds them or aborts.
-/

noncomputable section

namespace RigidMatrices.HalvingReduction

variable {K F : Type} [Field K] [Fintype K] [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} {H : HalvingReduction K}
  {A q : ℕ}

/-- One system for each number of remaining rounds. -/
abbrev Instance.Stages (x : H.Instance A) : Type := ∀ t : Fin (x.rounds + 1), x.Stage t

variable (H A) in
/-- An instance, with a sequence of systems that may or may not be a proof. -/
abbrev Attempt : Type := Σ x : H.Instance A, x.Stages

namespace Start

variable (I : H.Start A q)

/-- The rounds have been carried out until `r` of them remain, and the system at that point has a solution. -/
def Reached (x : H.Instance A) (r : Fin (x.rounds + 1)) (S : x.Stages) : Prop :=
  I.Expresses x (S (.last _)) ∧
    (∀ t : Fin x.rounds, r.val ≤ t → H.Reduces (j := H.κ * t) x.tables (S t.succ) (S t.castSucc)) ∧
    (S r).Satisfiable x.tables

/-- In a complete proof, no round remains. -/
def HasProof (x : H.Instance A) : Prop := ∃ S, I.Reached x 0 S

/-- A solution of the last system unfolds into a solution of the first. -/
theorem HasProof.sound {x : H.Instance A} (h : I.HasProof x) (valid : H.Valid x.tables) :
    x.constraints.Satisfiable q :=
  have ⟨S, first, rounds, last⟩ := h
  I.sound first <| Fin.induction (motive := fun t => (S t).Satisfiable x.tables) last
    (fun t => H.sound valid (rounds t (Nat.zero_le _))) _

/-- The prover begins with the first system. -/
theorem reached_last {x : H.Instance A} (large : (H.sizes A).Large x.ν) (h : x.constraints.Satisfiable q) :
    ∃ S, I.Reached x (.last _) S := by
  obtain ⟨s, first, solved⟩ := I.complete large h
  have arbitrary : x.Stages := fun _ => Classical.choice (System.nonempty (Nat.two_pow_pos _))
  exact ⟨Function.update arbitrary (.last _) s, by rwa [Function.update_self], fun t le => absurd t.2 (not_lt.2 le),
    by rwa [Function.update_self]⟩

/-- It appends the result of each round. -/
theorem Reached.next {x : H.Instance A} {t : Fin x.rounds} {S} (h : I.Reached x t.succ S) {s : x.Stage t}
    (reduces : H.Reduces (j := H.κ * t) x.tables (S t.succ) s) (solved : s.Satisfiable x.tables) :
    I.Reached x t.castSucc (Function.update S t.castSucc s) := by
  obtain ⟨first, earlier, -⟩ := h
  have kept {u : Fin _} (lt : t.val < u) : Function.update S t.castSucc s u = S u :=
    Function.update_of_ne (Fin.ne_of_val_ne lt.ne') ..
  refine ⟨by rwa [kept t.2], fun u (le : t.val ≤ u) => ?_, by rwa [Function.update_self]⟩
  rw [kept (u := u.succ) (Nat.lt_succ_of_le le)]
  rcases le.lt_or_eq with lt | same
  · rw [kept (u := u.castSucc) lt]
    exact earlier u lt
  · obtain rfl := Fin.ext same
    rwa [Function.update_self]

variable (char : (q : K) = 0)
include char

/-- Each round that remains doubles the size of the verifier. -/
theorem hasSize_reached : HasSize q (fun z : Σ y : H.Attempt A, Fin (y.1.rounds + 1) => (H.sizes A).m z.1.1.ν + z.2)
    fun z => I.Reached z.1.1 z.2 z.1.2 := by
  have round : Checkable (fun z : Σ y : H.Attempt A, Fin y.1.rounds => (H.sizes A).m z.1.1.ν + 2 * z.1.1.ν)
      fun z => H.Reduces (j := H.κ * z.2) z.1.1.tables (z.1.2 z.2.succ) (z.1.2 z.2.castSucc) := by
    refine (H.sizes A).checkable (fun z : Σ y : H.Attempt A, Fin y.1.rounds => z.2) (·.2.2.le) ?_
    apply H.checks <;> checkable
  refine .and (.of_checkable (by checkable [I.checks])) (.and (.of_checkable (by checkable)) ?_)
  apply System.hasSize_satisfiable char
  case equations | dense =>
    rintro ⟨⟨x, _⟩, r⟩
    have := Nat.mul_le_mul_left H.κ r.is_le
    simp only [Rounds.m, Instance.rounds, Rounds.rounds] at this ⊢
    omega
  all_goals checkable

/-- **The verifier can afford to check a complete proof.** -/
theorem hasSize_hasProof : HasSize q (fun x : H.Instance A => (H.sizes A).m x.ν) I.HasProof :=
  .guess (by checkable) <|
    (I.hasSize_reached char).comp (fun y : H.Attempt A => ⟨y, 0⟩) (by checkable)

variable (decomposes : Decomposes K Hard H.c)
include decomposes

/-- The oracle finds the proof so far, and the prover carries out one more round. -/
theorem prover_round : ∃ ν₀, OrAborts Hard fun y : Σ x : H.Instance A, Fin x.rounds =>
    (∃ S, I.Reached y.1 y.2.succ S) → ν₀ ≤ y.1.ν → H.Valid y.1.tables → ∃ S, I.Reached y.1 y.2.castSucc S := by
  obtain ⟨ν₀, halves⟩ := H.complete ((7 + 2 * H.κ) * A)
  have inNP := (I.hasSize_reached char).inNP (by checkable)
  have halves := halves decomposes (Γ := Σ y : Σ x : H.Instance A, Fin x.rounds, y.1.Stages)
    (j := fun z => H.κ * z.1.2) (W' := fun z => (H.sizes A).equations z.1.1.ν z.1.2)
    (V' := fun z => (H.sizes A).dense z.1.1.ν z.1.2) (T := fun z => z.1.1.tables) (s := fun z => z.2 z.1.2.succ)
  refine ⟨ν₀, .search (by checkable) (by checkable) (.mono (halves ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?next)⟩
  case next =>
    rintro ⟨⟨x, t⟩, S⟩ halves reached large valid
    obtain ⟨s, reduces, solved⟩ := halves large x.n.2 valid (Rounds.roundSizes (σ := H.sizes A) I.many_rounds t.2)
      (Rounds.total_le (σ := H.sizes A) t.2.le) reached.2.2
    exact ⟨_, reached.next I reduces solved⟩
  all_goals checkable

/-- **For satisfiable constraints the prover finds a proof, or aborts.** -/
theorem prover : ∃ ν₀, OrAborts Hard fun x : H.Instance A =>
    ν₀ ≤ x.ν → H.Valid x.tables → x.constraints.Satisfiable q → I.HasProof x := by
  obtain ⟨ν₁, round⟩ := I.prover_round char decomposes
  obtain ⟨ν₂, large⟩ := Filter.eventually_atTop.1 (H.sizes A).eventually_large
  have all : OrAborts Hard fun x : H.Instance A => ∀ t : Fin x.rounds,
      (∃ S, I.Reached x t.succ S) → ν₁ ≤ x.ν → H.Valid x.tables → ∃ S, I.Reached x t.castSucc S := .forall round
  refine ⟨ν₁ + ν₂, all.mono fun x rounds le valid satisfiable => ?_⟩
  exact Fin.reverseInduction (motive := fun r => ∃ S, I.Reached x r S)
    (I.reached_last (large x.ν (by omega)) satisfiable) (fun t reached => rounds t reached (by omega) valid) 0

end Start

end RigidMatrices.HalvingReduction
