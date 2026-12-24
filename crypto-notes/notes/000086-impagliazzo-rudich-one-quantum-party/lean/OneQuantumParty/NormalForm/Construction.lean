import OneQuantumParty.NormalForm.Padding
import OneQuantumParty.NormalForm.Simulation
import OneQuantumParty.NormalForm.Runs

/-!
# The normal form of a protocol (Remark 7.2)

Each of Alice's computations is padded, and each of Bob's is imitated classically. The result of a computation is a
message or a key, so it lies in `M ⊕ K`.
-/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum Function
variable {X Y M K : Type} [Fintype M] [Fintype K]

theorem atMost_mono {A B : Type} [Fintype A] [DecidableEq A] {S : Steps X Y A B M K} {m n : ℕ} (few : S.AtMost m)
    (le : m ≤ n) : S.AtMost n := by
  induction S generalizing m n with
  | aliceComputes _ _ _ ih | bobComputes _ _ ih => exact ih few le
  | aliceSends _ _ _ ih | bobSends _ _ ih => exact fun message => ih message (few message) le
  | aliceQueries _ ih | bobQueries _ _ _ ih => exact ⟨few.1.trans le, ih few.2 (by omega)⟩
  | finish => trivial

variable [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [DecidableEq M] [DecidableEq K] [Inhabited M] [Inhabited K] (P : QuantumProtocol X Y M K)

/-- The message in a result, if there is one. -/
def messageOf : Option (M ⊕ K) → M
  | some (.inl m) => m
  | _ => default

/-- The key in a result, if there is one. -/
def keyOf : Option (M ⊕ K) → K
  | some (.inr k) => k
  | _ => default

/-- Steps with the padded memory for Alice and the classical one for Bob. -/
abbrev NormalSteps := Steps X Y (Padded X Y P.alice.Work (M ⊕ K)) (Notes X Y P.bob.Work (M ⊕ K)) M K

/-- Both parties output the keys that they have computed. -/
def output : NormalSteps P :=
  .finish _ (isInstrument_announce keyOf).exists_povm.choose_spec.1 fun b => keyOf b.1.getRight?

open Classical in
theorem prob_output (H : X → Y) (τ : K → Op (Memory X Y P.alice.Work)) (b : K) (σ) (E : Event M K) :
    (output P).prob H (parked .inr τ) (.inr (.inr b), σ) E = ∑ a, if E [] a b then (τ a).trace.re else 0 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expectation, ← (isInstrument_announce keyOf).exists_povm.choose_spec.2, announce_parked _ fun _ => rfl,
    (isChannel_store _).trace_eq]
  rfl

/-- The steps that remain when there are `r` messages to come after the transcript `t`. -/
def steps : ℕ → List M → NormalSteps P
  | r + 1, t =>
    match P.speaker t with
    | .alice => pad .inl P.alice (P.alice.message t) <|
      .aliceSends _ (isInstrument_announce messageOf) fun m => steps r (t ++ [m])
    | .bob => simulate .inl (P.bob.message t) <|
      .bobSends (fun b => messageOf b.1.getRight?) fun m => steps r (t ++ [m])
  | 0, t => pad .inr P.alice (P.alice.key t) <| simulate .inr (P.bob.key t) <| output P

theorem atMost_steps (r : ℕ) (t : List M) : (steps P r t).AtMost (P.queriesFrom r t) := by
  induction r generalizing t with
  | zero =>
    exact atMost_mono (atMost_pad _ _ (atMost_simulate _ _ (n := 0) trivial))
      (by rw [QuantumProtocol.queriesFrom]; omega)
  | succ r ih =>
    have later (m : M) : (steps P r (t ++ [m])).AtMost (Finset.univ.sup fun m => P.queriesFrom r (t ++ [m])) :=
      atMost_mono (ih _) (Finset.le_sup (f := fun m => P.queriesFrom r (t ++ [m])) (Finset.mem_univ m))
    cases h : P.speaker t <;> simp only [steps, QuantumProtocol.queriesFrom, h]
    · exact atMost_pad _ _ later
    · exact atMost_simulate _ _ later

theorem prob_steps (classical : P.bob.queriesClassically) (H : X → Y) (E : Event M K) (r : ℕ) (t : List M) (ρ b) :
    (steps P r t).prob H (store none ρ) b (fun rest => E (t ++ rest)) = P.probFrom H E r t ρ b.2 := by
  have query : P.bob.query H = classicalQuery H := ite_eq_left classical
  induction r generalizing t ρ b with
  | zero =>
    rw [steps, prob_pad, P.probFrom_zero, query]
    refine prob_simulate _ _ (fun _ => isLinear_mul_trace _) (fun key σ => ?_) b
    rw [prob_output, σ.2.re_trace, mul_one, List.append_nil]
  | succ r ih =>
    have later (m : M) (ρ b) := ih (t ++ [m]) ρ b
    simp only [List.append_assoc, List.singleton_append] at later
    cases h : P.speaker t <;> simp only [steps, QuantumProtocol.probFrom, h]
    · rw [prob_pad]
      exact Finset.sum_congr rfl fun m _ => by rw [announce_parked _ fun _ => rfl, later]
    · rw [query]
      exact prob_simulate _ _ (fun m => P.isLinear_bob H E r (t ++ [m]) ρ) (fun m σ => later m ρ _) b

end OneQuantumParty.NormalForm
