import SmallMemory.Definitions.Construction
import SmallMemory.Parties.Storage
import Shared.Complexity.Classes.Oracle

/-!
# Polynomial time with the hash

The library's calculus for algorithms with an oracle, applied to the hash. Such an algorithm can be run one query at a time, by a
party that keeps only its input and the answers so far (`exists_stepwise`).
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography

/-- The hash as a function on codes. -/
def onCodes {n : ℕ} (H : Hash n) (q : Tree) : Tree := enc (H ((ofCode (Input n) q).getD 0))

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {H : ∀ a, Hash (n a)} {β : α → Type} [∀ a, Coded (β a)]

/-- Given the code `e a`, one algorithm computes `f a` in polynomial time with queries to `H a`. -/
abbrev HashTime (e : α → Tree) (H : ∀ a, Hash (n a)) (f : ∀ a, β a) : Prop := OTime e f fun a => onCodes (H a)

theorem ptime_blankInput (hn : PTime e n) : PTime e fun a => (0 : Input (n a)) := by
  show PTime e fun a (_ : Fin (n a + 8)) (_ : Fin (n a ^ 2)) => (0 : F2)
  ptime

theorem ptime_blankOutput (hn : PTime e n) : PTime e fun a => (0 : Output (n a)) := by
  show PTime e fun a => (fun _ : Fin (n a + 1) => (0 : F2), fun _ : Fin (n a ^ 2) => (0 : F2))
  ptime

theorem psize_onCodes (hn : PTime e n) (q : α → Tree) : PSize e fun a => onCodes (H a) (q a) :=
  Bounded.psize (β := fun a => Output (n a)) (by ptime) _

theorem hashTime_query (hn : PTime e n) {x : ∀ a, Input (n a)} (hx : PTime e x) : HashTime e H fun a => H a (x a) :=
  ((OTime.ask_of_short (O := fun a => onCodes (H a)) (q := fun a => enc (x a)) hx (psize_onCodes hn _)).apply
    (fun a y => (ofCode (Output (n a)) y).getD 0) (by ptime [ptime_blankOutput])).congr fun _ => by simp [onCodes]

theorem ptime_code {f : ∀ a, β a} (hf : PTime e f) : PTime e fun a => enc (f a) := hf

theorem hashTime_ite {c : α → Prop} [∀ a, Decidable (c a)] {f g : ∀ a, β a} (hc : PDec e c) (hf : HashTime e H f)
    (hg : HashTime e H g) : HashTime e H fun a => if c a then f a else g a :=
  (hf.pair hg).apply fun a y => if c a then y.1 else y.2

/-- The query may itself be computed with the hash. -/
theorem hashTime_hash (hn : PTime e n) {x : ∀ a, Input (n a)} (hx : HashTime e H x) : HashTime e H fun a => H a (x a) :=
  hx.bind H (hashTime_query (e := ext e fun a => Input (n a)) (H := fun p => H p.1) hn.weaken .var)

theorem hashTime_ofFn {k : α → ℕ} {f : ∀ a, Fin (k a) → β a} (hk : PTime e k)
    (hf : HashTime (ext e fun a => Fin (k a)) (fun p => H p.1) fun p => f p.1 p.2) : HashTime e H fun a => List.ofFn (f a) :=
  (OTime.map (O := fun a => onCodes (H a)) (f := f) (l := fun a => List.ofFn fun i => i) (by ptime) hf).congr fun _ => by
    rw [List.map_ofFn]; rfl

/-- A loop of polynomially many steps on a number that stays below a bound written in binary. -/
theorem hashTime_loop {x : α → ℕ → ℕ} (f : α → ℕ → ℕ → ℕ) {k bound : α → ℕ} (step : ∀ a i, x a (i + 1) = f a i (x a i))
    (small : ∀ a i, x a i ≤ bound a) (hk : PTime e k) (hbound : BTime e bound) (start : BTime e fun a => x a 0)
    (hf : HashTime (ext (ext e fun _ => ℕ) fun _ => Binary ℕ) (fun p => H p.1.1) fun p => Binary.mk (f p.1.1 p.1.2 p.2.val)) :
    HashTime e H fun a => Binary.mk (x a (k a)) :=
  let ⟨_, hb, le⟩ := SmallIf.le_binary hbound
  OTime.recurrence_of_small (O := fun a => onCodes (H a)) (σ := fun a i => Binary.mk (x a i)) (fun a i y => ⟨f a i y.val⟩)
    (fun a i _ => congrArg _ (step a i)) hk start hf hb fun a i _ => le a _ (small a i)

end

/-! ## One query at a time -/

/-- One algorithm, which sees only the input `x a`, works for all the hashes. -/
theorem exists_algorithm {α X : Type} [Coded X] {x : α → X} {n : α → ℕ} {H : ∀ a, Hash (n a)} {β : α → Type} [∀ a, Coded (β a)]
    {f : ∀ a, β a} (hn : PTime (fun a => enc (x a)) n) (hf : HashTime (fun a => enc (x a)) H f) :
    ∃ M : OracleAlgorithm X Tree Tree Tree, M.IsPolyTime ∧ ∀ a, M.run (onCodes (H a)) (x a) = enc (f a) := by
  have codes : HashTime (fun a => enc (x a)) H fun a => enc (f a) := hf
  have idle := psize_onCodes (H := H) hn fun _ => .nil
  obtain ⟨M, fast, computes, -⟩ := OTime.exists_algorithm_of_short codes .nil .nil idle .tree .tree
  exact ⟨M, fast, computes⟩

/-- The first `j` answers, when `ask` chooses each query from the answers so far. -/
def answers {X Y : Type} (ask : List Y → X) (H : X → Y) : ℕ → List Y
  | 0 => []
  | j + 1 => answers ask H j ++ [H (ask (answers ask H j))]

@[simp] theorem length_answers {X Y : Type} (ask : List Y → X) (H : X → Y) (j : ℕ) : (answers ask H j).length = j := by
  induction j <;> simp [answers, *]

theorem take_answers {X Y : Type} (ask : List Y → X) (H : X → Y) {j k : ℕ} (le : j ≤ k) :
    (answers ask H k).take j = answers ask H j := by
  induction k, le using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ k le ih => rw [answers, List.take_append_of_le_length (by simpa), ih]

/-- A way to compute `f` by exactly `k` queries, from the input and the list of the answers. -/
structure Stepwise {n : ℕ} {I : Type} (f : Hash n → I → Output n) (k : ℕ) where
  ask : I × List (Output n) → Input n
  result : I × List (Output n) → Output n
  result_eq : ∀ H x, result (x, answers (fun l => ask (x, l)) H k) = f H x

section
variable {I : ℕ → Type} (M : OracleAlgorithm (Σ n, I n) Tree Tree Tree)

/-- The next query of an algorithm that works on codes. -/
def askOf (n : ℕ) (p : I n × List (Output n)) : Input n := (ofCode _ (M.query ⟨n, p.1⟩ (p.2.map enc))).getD 0

/-- Its output. Answers beyond those that it wants are ignored. -/
def resultOf (n : ℕ) (p : I n × List (Output n)) : Output n :=
  (ofCode _ (M.output ⟨n, p.1⟩ ((p.2.take (M.rounds ⟨n, p.1⟩)).map enc))).getD 0

theorem resultOf_answers {n k : ℕ} (H : Hash n) (x : I n) (enough : M.rounds ⟨n, x⟩ ≤ k) :
    resultOf M n (x, answers (fun l => askOf M n (x, l)) H k) = (ofCode _ (M.run (onCodes H) ⟨n, x⟩)).getD 0 := by
  have same (j : ℕ) : (answers (fun l => askOf M n (x, l)) H j).map enc = M.answers (onCodes H) ⟨n, x⟩ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [answers, List.map_append, OracleAlgorithm.answers, ← ih]; rfl
  rw [resultOf, take_answers _ _ enough, same, OracleAlgorithm.run]

variable [∀ n, Coded (I n)] {M}

theorem efficient_askOf_resultOf (fast : M.IsPolyTime) : Efficient (askOf M) ∧ Efficient (resultOf M) := by
  obtain ⟨rounds, query, output, -⟩ := fast
  constructor <;> refine efficient_iff.2 ?_ <;> polytime [ptime_blankInput, ptime_blankOutput, ptime_code]

/-- An algorithm with short inputs can be padded to any large enough polynomial number of queries, and run one query at a time. -/
theorem exists_stepwise (short : Bounded enc I) (f : ∀ n, Hash n → I n → Output n)
    (hf : ∀ {α : Type} {e : α → Tree} {n : α → ℕ} (H : ∀ a, Hash (n a)) {x : ∀ a, I (n a)},
      PTime e n → PTime e x → HashTime e H fun a => f (n a) (H a) (x a)) :
    ∃ k₀ : ℕ → ℕ, PTime enc k₀ ∧ ∀ k : ℕ → ℕ, (∀ n, k₀ n ≤ k n) →
      ∃ σ : ∀ n, Stepwise (f n) (k n), Efficient (fun n => (σ n).ask) ∧ Efficient fun n => (σ n).result := by
  -- The algorithm is given the code of the input, and not the hash.
  let code (p : Σ x : Σ n, I n, Hash x.1) : Tree := enc p.1
  have input : PTime code fun p => p.1 := PTree.self
  have hn : PTime code fun p => p.1.1 := by ptime
  have hx : PTime code fun p => p.1.2 := by ptime
  have computed := hf (e := code) (n := fun p => p.1.1) (fun p => p.2) hn hx
  obtain ⟨M, fast, computes⟩ := exists_algorithm (x := Sigma.fst) hn computed
  obtain ⟨b, hb, rounds_le⟩ := PBound.exists_forall_le (e := enc) (β := I) (m := M.rounds) fast.rounds.ptime.pbound short
  obtain ⟨k₀, hk₀, le⟩ := hb.exists_ptime
  refine ⟨k₀, hk₀, fun k enough => ⟨fun n => ⟨askOf M n, resultOf M n, fun H x => ?_⟩, efficient_askOf_resultOf fast⟩⟩
  rw [resultOf_answers M H x ((rounds_le ⟨n, x⟩).trans ((le n).trans (enough n))), computes ⟨⟨n, x⟩, H⟩,
    ofCode_enc, Option.getD_some]

end
end SmallMemory.Parties
