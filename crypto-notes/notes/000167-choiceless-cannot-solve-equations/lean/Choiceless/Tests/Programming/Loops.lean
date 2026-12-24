import Choiceless.Tests.Programming.Numbers
/-! The loop "`X := 0`; until `done X` do `X := next X`; answer `yes X`" is a program. -/
namespace Choiceless.Tests
open Finset HF
noncomputable section

variable {τ δ : Vocabulary} {A : Type}

theorem successor_graph (S S' : State δ A) : successor S {u | u.2 = S' u.1} = S' := funext fun l => by
  have h : ¬Clash {u : Location δ A × HF A | u.2 = S' u.1} ∧ ∃ y, (l, y) ∈ {u : Location δ A × HF A | u.2 = S' u.1} :=
    ⟨fun ⟨_, _, _, e, e', ne⟩ => ne (Eq.trans e (Eq.symm e')), S' l, rfl⟩
  exact (dite_eq_left h).trans h.2.choose_spec

/-- The state with the given contents of the three registers. -/
def contents (halt output memory : HF A) : State registers A
  | ⟨.halt, _⟩ => halt
  | ⟨.output, _⟩ => output
  | ⟨.memory, _⟩ => memory

/-- A rule can assign to all three registers at once, with values that depend on the memory. -/
theorem exists_rule {f g h : ∀ 𝔄 : FinStructure τ, HF 𝔄.Elem → HF 𝔄.Elem} (hf : Expressible fun 𝔄 α => f 𝔄 (α ()))
    (hg : Expressible fun 𝔄 α => g 𝔄 (α ())) (hh : Expressible fun 𝔄 α => h 𝔄 (α ())) :
    ∃ R : Rule τ registers 0, ∀ 𝔄 a b X,
      successor (contents a b X) (R.updates 𝔄 (contents a b X) Fin.elim0) = contents (f 𝔄 X) (g 𝔄 X) (h 𝔄 X) := by
  obtain ⟨halt, hf⟩ := hf 2 fun _ => 1
  obtain ⟨output, hg⟩ := hg 2 fun _ => 1
  obtain ⟨memory, hh⟩ := hh 2 fun _ => 1
  obtain ⟨three, h3⟩ := ExpressibleNat.const (τ := τ) (V := Empty) 3 1 Empty.elim
  -- forall X ∈ {memory} do forall i ∈ {0, 1, 2} do assign to register number i
  refine ⟨.forAll (.static .pair fun _ => .dynamic .memory Fin.elim0) <| .forAll three <|
    .ifThenElse (.static .not fun _ => .var 0) (.assign .halt Fin.elim0 halt) <|
    .ifThenElse (.var 0) (.assign .output Fin.elim0 output) (.assign .memory Fin.elim0 memory), fun 𝔄 a b X => ?_⟩
  refine (congrArg (successor _) (Set.ext ?_)).trans (successor_graph _ _)
  rintro ⟨⟨F, x⟩, y⟩
  have elems : (num 3 : HF 𝔄.Elem).elems = {num 2, 1, 0} := by simp [elems_num, range_add_one]
  have two : (num 2 : HF 𝔄.Elem) ≠ 0 ∧ (num 2 : HF 𝔄.Elem) ≠ 1 :=
    ⟨num_injective.ne (a₂ := 0) (by omega), num_injective.ne (a₂ := 1) (by omega)⟩
  cases F <;>
    simp [Rule.updates, Term.value, Static.apply, contents, hf, hg, hh, h3, elems, two, eq_iff_true_of_subsingleton]

/-- **Loops.** If the condition `done` is met within `n` rounds, then the program halts after at most `n + 1` steps, and
only the values of `X` contribute to its active objects. -/
theorem exists_loop {next : ∀ 𝔄 : FinStructure τ, HF 𝔄.Elem → HF 𝔄.Elem}
    {done yes : ∀ 𝔄 : FinStructure τ, HF 𝔄.Elem → Prop} (hnext : Expressible fun 𝔄 α => next 𝔄 (α ()))
    (hdone : ExpressibleProp fun 𝔄 α => done 𝔄 (α ())) (hyes : ExpressibleProp fun 𝔄 α => yes 𝔄 (α ())) :
    ∃ P : Program τ, ∀ 𝔄 n, done 𝔄 ((next 𝔄)^[n] 0) → ∃ i ≤ n, done 𝔄 ((next 𝔄)^[i] 0) ∧
      P.HaltsAt 𝔄 (i + 1) ∧ (P.Accepts 𝔄 ↔ yes 𝔄 ((next 𝔄)^[i] 0)) ∧
      ∀ D, IsDomain D → (∀ j ≤ n + 1, (next 𝔄)^[j] 0 ∈ D) → P.activeInRun 𝔄 ⊆ D := by
  classical
  obtain ⟨R, hR⟩ := exists_rule (f := fun 𝔄 X => truth (done 𝔄 X)) (g := fun 𝔄 X => truth (yes 𝔄 X)) hdone hyes hnext
  let P : Program τ := { dynamic := registers, halt := .halt, output := .output, rule := R }
  refine ⟨P, fun 𝔄 n hn => ?_⟩
  have state (j : ℕ) : P.state 𝔄 (j + 1) =
      contents (truth (done 𝔄 ((next 𝔄)^[j] 0))) (truth (yes 𝔄 ((next 𝔄)^[j] 0))) ((next 𝔄)^[j + 1] 0) := by
    induction j with
    | zero =>
      have initial : P.state 𝔄 0 = contents 0 0 0 := funext (by rintro ⟨_ | _ | _, _⟩ <;> rfl)
      rw [Program.state, initial]; exact hR ..
    | succ j ih => rw [Program.state, ih, Function.iterate_succ_apply' _ (j + 1)]; exact hR ..
  have halt (j : ℕ) (x) : P.state 𝔄 (j + 1) ⟨P.halt, x⟩ = truth (done 𝔄 ((next 𝔄)^[j] 0)) := congrFun (state j) _
  have output (j : ℕ) (x) : P.state 𝔄 (j + 1) ⟨P.output, x⟩ = truth (yes 𝔄 ((next 𝔄)^[j] 0)) := congrFun (state j) _
  -- The program halts one step after the first round `i` in which the condition is met.
  have ex : ∃ n, done 𝔄 ((next 𝔄)^[n] 0) := ⟨n, hn⟩
  obtain ⟨i, le, hi, first⟩ : ∃ i ≤ n, done 𝔄 ((next 𝔄)^[i] 0) ∧ ∀ j < i, ¬done 𝔄 ((next 𝔄)^[j] 0) :=
    ⟨Nat.find ex, Nat.find_min' ex hn, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  have halts : P.HaltsAt 𝔄 (i + 1) := by
    refine ⟨?_, (halt i _).trans (truth_eq_one.2 hi)⟩
    rintro (_ | j) lt h
    · exact zero_ne_one (α := HF 𝔄.Elem) h
    · exact first j (by omega) (truth_eq_one.1 ((halt j _).symm.trans h))
  have inRun {j : ℕ} (h : P.InRun 𝔄 j) : j ≤ i + 1 := not_lt.1 fun lt => h _ lt halts.2
  refine ⟨i, le, hi, halts, ⟨?_, fun h => ⟨_, halts, (output i _).trans (truth_eq_one.2 h)⟩⟩, ?_⟩
  · rintro ⟨j, hj, h⟩
    obtain rfl : j = i + 1 := (inRun hj.1).antisymm (not_lt.1 fun lt => halts.1 _ lt hj.2)
    exact truth_eq_one.1 ((output i _).symm.trans h)
  · rintro D hD values x ⟨j, hj, hx⟩
    have truths (Q : Prop) : truth Q ∈ D := by unfold truth; split; exacts [hD.one, hD.zero]
    refine tc_subset hD.transitive ?_ hx
    rintro _ ((⟨a, rfl⟩ | rfl | rfl) | ⟨⟨F, x⟩, -, rfl | ⟨k, -⟩⟩)
    · exact hD.atom a
    · exact hD.zero
    · exact hD.one
    · obtain _ | j := j
      · exact hD.zero
      rw [state]
      obtain _ | _ | _ := F
      exacts [truths _, truths _, values _ (by have := inRun hj; omega)]
    · obtain _ | _ | _ := F <;> exact Fin.elim0 k

end
end Choiceless.Tests
