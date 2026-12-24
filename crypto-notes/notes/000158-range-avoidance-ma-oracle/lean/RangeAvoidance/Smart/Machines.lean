import RangeAvoidance.Smart.Stable
import Shared.Complexity.Classes.Amplification
import Shared.Complexity.PolyTime.Bridge

/-!
# Machines with smart access

As a function of the oracle `A` that Arthur may query, the run of a machine with smart access is stable, with a bound
that is polynomial in its input. There are only countably many such machines.
-/

noncomputable section

namespace RangeAvoidance.Smart

open Complexity

/-- An oracle, as a function. -/
abbrev Oracle : Type := List Bool → Bool

/-- An input string, the advice, and the padding. -/
abbrev Input : Type := List Bool × List Bool × ℕ

/-- An algorithm, together with the verifier that gives its questions their meaning. -/
structure Machine : Type where
  main : OracleAlgorithm Input (List Bool) Bool Bool
  arthur : OracleAlgorithm (List Bool × List Bool × List Bool) (List Bool) Bool Bool
  /-- The polynomial that bounds the witness and gives the number of coins. -/
  degree : ℕ
  main_fast : main.IsPolyTime
  arthur_fast : arthur.IsPolyTime

/-! ## There are countably many machines -/

theorem countable_turingMachine : Countable TuringMachine := by
  have : Finite Move := Finite.of_surjective (fun m : Option Bool => m.elim Move.stay (cond · .left .right))
    fun | .stay => ⟨none, rfl⟩ | .left => ⟨some true, rfl⟩ | .right => ⟨some false, rfl⟩
  have (s t : ℕ) : Finite (TuringMachine.Action s t) :=
    Finite.of_injective (fun a => (a.next, a.inputMove, a.write, a.move, a.print)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  exact Function.Surjective.countable
    (f := fun M : Σ s t, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t) =>
      ⟨M.1, M.2.1, M.2.2.1, M.2.2.2⟩) fun M => ⟨⟨_, _, M.start, M.action⟩, rfl⟩

theorem countable_polyTime (α β : Type) [Coded α] [Coded β] : Countable {f : α → β // PolyTime f} := by
  have := countable_turingMachine
  choose M c computes using fun f : {f : α → β // PolyTime f} => f.2
  exact Function.Injective.countable (f := M) fun f g eq => Subtype.ext <| funext fun a =>
    encode_injective ((computes f a).unique (eq ▸ computes g a))

theorem countable_isPolyTime (α : Type) [Coded α] :
    Countable {M : OracleAlgorithm α (List Bool) Bool Bool // M.IsPolyTime} := by
  have := countable_polyTime
  refine Function.Injective.countable (β := {f : α → ℕ // PolyTime f} × {f : α × List Bool → List Bool // PolyTime f} ×
    {f : α × List Bool → Bool // PolyTime f}) (f := fun M => (⟨_, M.2.rounds⟩, ⟨_, M.2.query⟩, ⟨_, M.2.output⟩)) ?_
  intro M M' eq
  exact Subtype.ext (congrArg (fun f => OracleAlgorithm.mk f.1.1 (fun x l => f.2.1.1 (x, l)) fun x l => f.2.2.1 (x, l)) eq)

instance : Countable Machine :=
  have := countable_isPolyTime
  Function.Surjective.countable (f := fun M : Subtype OracleAlgorithm.IsPolyTime × Subtype OracleAlgorithm.IsPolyTime × ℕ =>
    ⟨M.1.1, M.2.1.1, M.2.2, M.1.2, M.2.1.2⟩) fun M => ⟨(⟨_, M.main_fast⟩, ⟨_, M.arthur_fast⟩, M.degree), rfl⟩

/-! ## A smart run is stable -/

theorem local_oracleAlgorithm {α X Y Z : Type} (M : OracleAlgorithm α X Y Z) (a : α) {q : ℕ} (le : M.rounds a ≤ q) :
    Local q (M.run · a) := fun A => by
  refine ⟨(List.range (M.rounds a)).map fun k => M.query a (M.answers A a k), by simpa using le, fun A' same => ?_⟩
  have (k : ℕ) (hk : k ≤ M.rounds a) : M.answers A' a k = M.answers A a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [OracleAlgorithm.answers, ih (by omega), same _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)]
      rfl
  exact congrArg (M.output a) (this _ le_rfl)

namespace Machine

variable (M : Machine)

/-- Relative to `A`, the question `y` satisfies the promise and has the given answer. -/
def Answers (A : Oracle) (y : List Bool) : Bool → Prop :=
  Answer (fun w : {w : List Bool // w.length ≤ poly M.degree (codeLength y)} =>
    coinProb (poly M.degree (codeLength y)) fun r => M.arthur.run A (y, w.1, r) = true)

/-- The first `k` questions on the input `x` satisfy the promise, and `l` is the list of their answers. -/
def SmartUpTo (x : Input) : ℕ → Oracle → List Bool → Prop
  | 0, _, l => l = []
  | k + 1, A, l => ∃ l', SmartUpTo x k A l' ∧ ∃ b, M.Answers A (M.main.query x l') b ∧ l = l' ++ [b]

/-- All questions on the input `x` satisfy the promise, and the output is `b`. -/
def SmartlyOutputs (x : Input) (A : Oracle) (b : Bool) : Prop :=
  ∃ l, M.SmartUpTo x (M.main.rounds x) A l ∧ b = M.main.output x l

theorem length_of_smartUpTo {x : Input} {k : ℕ} {A : Oracle} {l : List Bool} (h : M.SmartUpTo x k A l) : l.length = k := by
  induction k generalizing l with
  | zero => exact congrArg List.length h
  | succ k ih =>
    obtain ⟨l, h, b, -, rfl⟩ := h
    simp [ih h]

/-- In each question, Arthur makes polynomially many queries. -/
theorem exists_bound : ∃ q : Input → ℕ, PBound enc q ∧ ∀ x l (w r : List Bool), l.length < M.main.rounds x →
    w.length ≤ poly M.degree (codeLength (M.main.query x l)) → r.length ≤ poly M.degree (codeLength (M.main.query x l)) →
      M.arthur.rounds (M.main.query x l, w, r) ≤ q x := by
  let Short (x : Input) (l : List Bool) := {w : List Bool // w.length ≤ poly M.degree (codeLength (M.main.query x l))}
  let Call := Σ (x : Input) (l : {l : List Bool // l.length < M.main.rounds x}), Short x l × Short x l
  obtain ⟨c, short⟩ := M.main_fast.short
  have question : PBound (fun p : Call => enc p.1) fun p => codeLength (M.main.query p.1 p.2.1.1) :=
    ⟨c, fun p => codeLength_eq p.1 ▸ short _ _ p.2.1.2⟩
  have long := (question.pow M.degree).add (.const M.degree)
  obtain ⟨d, le⟩ := M.arthur_fast.rounds.ptime.pbound.pull_of_size (e' := fun p : Call => enc p.1)
    (fun p => (M.main.query p.1 p.2.1.1, p.2.2.1.1, p.2.2.2.1)) <| PSize.pair (question.of_le fun _ => (codeLength_eq _).ge) <|
      PSize.pair ((Bounded.const Bool).psize_list (long.of_le fun p => p.2.2.1.2))
        ((Bounded.const Bool).psize_list (long.of_le fun p => p.2.2.2.2))
  exact ⟨_, (PBound.size.add (.const 1)).pow d, fun x l w r hl hw hr => le ⟨x, ⟨l, hl⟩, ⟨w, hw⟩, r, hr⟩⟩

theorem stable : ∃ n : Input → ℕ, PBound enc n ∧ ∀ x, Stable (n x) (M.SmartlyOutputs x) := by
  obtain ⟨q, hq, le⟩ := M.exists_bound
  refine ⟨fun x => 3 * q x * M.main.rounds x, ((PBound.const 3).mul hq).mul M.main_fast.rounds.ptime.pbound, fun x => ?_⟩
  have one (l : List Bool) (hl : l.length < M.main.rounds x) : Stable (3 * q x) (M.Answers · (M.main.query x l)) := by
    simp only [Answers, coinProb_eq_pr]
    exact .question (fun (w : Subtype _) r A => M.arthur.run A (M.main.query x l, w.1, List.ofFn r))
      fun w r => local_oracleAlgorithm _ _ (le x l _ _ hl w.2 (by simp))
  have many (k : ℕ) (hk : k ≤ M.main.rounds x) : Stable (3 * q x * k) (M.SmartUpTo x k) := by
    induction k with
    | zero => exact .const []
    | succ k ih =>
      exact (ih (by omega)).bind fun _ l smart =>
        (one l (M.length_of_smartUpTo smart ▸ hk)).bind (n' := 0) fun _ b _ => .const (l ++ [b])
  exact (many _ le_rfl).bind (n' := 0) fun _ l _ => .const (M.main.output x l)

/-- With the advice `u`, the machine is smart on all inputs of length `m`, and its truth table is `z`. -/
def Tabulates (m : ℕ) (u : List Bool) (A : Oracle) (z : (Fin m → Bool) → Bool) : Prop :=
  ∀ x, M.SmartlyOutputs (List.ofFn x, u, 2 ^ m) A (z x)

/-- The whole truth table at the length `m` is stable, with the bound `2 ^ O(m)`. -/
theorem stable_tabulates (j : ℕ) : ∃ c, ∀ m u, u.length ≤ m * j → Stable (2 ^ ((m + 2) * c)) (M.Tabulates m u) := by
  obtain ⟨n, hn, stable⟩ := M.stable
  let Run := Σ m, (Fin m → Bool) × {u : List Bool // u.length ≤ m * j}
  have time : PBound (fun p : Run => enc (2 ^ p.1)) fun p => 2 ^ p.1 := PTime.pbound PTree.self
  have length := time.of_le fun p => (Nat.lt_two_pow_self (n := p.1)).le
  obtain ⟨c, le⟩ := hn.pull_of_size (e' := fun p : Run => enc (2 ^ p.1)) (fun p => (List.ofFn p.2.1, p.2.2.1, 2 ^ p.1)) <|
    PSize.pair ((Bounded.const Bool).psize_list (length.of_le (by simp))) <|
      PSize.pair ((Bounded.const Bool).psize_list ((length.mul (.const j)).of_le fun p => p.2.2.2)) time.size_enc_nat
  refine ⟨c + 1, fun m u hu => (Stable.pi (n := 2 ^ ((m + 2) * c)) fun x : Fin m → Bool =>
    (stable (List.ofFn x, u, 2 ^ m)).mono ((le ⟨m, x, u, hu⟩).trans ?_) fun _ _ h => h).mono ?_ fun _ _ h => h⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by simp only [size_enc_nat, Nat.pow_add]; have := Nat.two_pow_pos m; omega) c
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by rw [Nat.mul_add_one]; omega)

end Machine

end RangeAvoidance.Smart
