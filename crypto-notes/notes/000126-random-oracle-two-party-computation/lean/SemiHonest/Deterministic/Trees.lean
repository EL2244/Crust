import Shared.ProofSystems.Communication.Rectangles
import SemiHonest.Background.LookAlike
import SemiHonest.Deterministic.Tests

/-!
# From ways of cutting up the table to a protocol

Alice announces a random index into a list of deterministic protocols, and the parties run the one that it names. A party's view
is then determined by its input and the transcript. So two adjacent cells look alike unless the chosen protocol separates them.

In our model the parties strictly take turns. A party that has nothing to say in its turn sends a 0.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Communication.Protocol (announce cost_bind_le cost_announce_le)

/-- A deterministic protocol without an oracle, as in communication complexity. -/
abbrev Tree := Communication.Protocol

variable {X Y O J : Type}

/-- The two cells lie in different rectangles of the tree. -/
def Separates (T : Tree X Y O) (e e' : X × Y) : Prop := T.transcript e.1 e.2 ≠ T.transcript e'.1 e'.2

namespace Turns

/-- The node that follows, if message number `n` is `b`. -/
def move (n : ℕ) (b : Bool) : Tree X Y O → Tree X Y O
  | .alice bit next => if n % 2 = 0 then next b else .alice bit next
  | .bob bit next => if n % 2 = 0 then .bob bit next else next b
  | .output o => .output o

def node (T : Tree X Y O) (t : List Bool) : Tree X Y O := t.zipIdx.foldl (fun T e => move e.2 e.1 T) T

def sayA (x : X) : Tree X Y O → Bool
  | .alice bit _ => bit x
  | _ => false

def sayB (y : Y) : Tree X Y O → Bool
  | .bob bit _ => bit y
  | _ => false

def firstLeaf : Tree X Y O → O
  | .output o => o
  | .alice _ next | .bob _ next => firstLeaf (next false)

def say (x : X) (y : Y) (n : ℕ) (T : Tree X Y O) : Bool := if n % 2 = 0 then sayA x T else sayB y T

def talk (T : Tree X Y O) (x : X) (y : Y) : ℕ → List Bool
  | 0 => []
  | n + 1 => talk T x y n ++ [say x y n (node T (talk T x y n))]

variable (T : Tree X Y O) (x : X) (y : Y)

theorem node_succ (n : ℕ) :
    node T (talk T x y (n + 1)) = move n (say x y n (node T (talk T x y n))) (node T (talk T x y n)) := by
  have : (talk T x y n).length = n := by induction n <;> simp [talk, *]
  simp [talk, node, List.zipIdx_append, this]

theorem run_node (n : ℕ) : (node T (talk T x y n)).run x y = T.run x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [node_succ, ← ih]
    cases node T (talk T x y n) <;> simp only [move, say] <;> split_ifs <;> rfl

/-- In every two turns the parties go down at least one level. -/
theorem cost_node (n : ℕ) : (node T (talk T x y (2 * n))).cost ≤ T.cost - n := by
  have le (n b) (T : Tree X Y O) : (move n b T).cost ≤ T.cost := by
    cases T <;> cases b <;> simp only [move, le_rfl] <;> split_ifs <;> simp only [Communication.Protocol.cost] <;> omega
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, node_succ]
    generalize say x y (2 * n + 1) _ = b'
    rw [node_succ]
    generalize node T (talk T x y (2 * n)) = S at ih ⊢
    generalize say x y (2 * n) S = b
    suffices (move (2 * n + 1) b' (move (2 * n) b S)).cost ≤ S.cost - 1 by omega
    cases S with
    | output => exact le_rfl
    | alice => exact (le ..).trans (by cases b <;> simp [move, Communication.Protocol.cost])
    | bob => cases b' <;> simp [move, Communication.Protocol.cost]

theorem firstLeaf_node {c : ℕ} (h : T.cost ≤ c) : firstLeaf (node T (talk T x y (2 * c + 1))) = T.run x y := by
  have leaf := cost_node T x y c
  rw [← run_node T x y (2 * c), node_succ]
  generalize node T (talk T x y (2 * c)) = S at leaf
  cases S <;> first | rfl | (simp only [Communication.Protocol.cost] at leaf; omega)

theorem talk_congr {x' : X} {y' : Y} (same : T.transcript x y = T.transcript x' y') (n : ℕ) : talk T x y n = talk T x' y' n := by
  suffices talk T x y n = talk T x' y' n ∧
    (node T (talk T x y n)).transcript x y = (node T (talk T x y n)).transcript x' y' from this.1
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    obtain ⟨before, same⟩ := ih
    rw [node_succ, talk, talk, ← before]
    generalize node T (talk T x y n) = S at same
    cases S <;> by_cases even : n % 2 = 0 <;>
      simp only [move, say, sayA, sayB, even, ite_true, ite_false, Communication.Protocol.transcript] at same ⊢ <;> grind

/-- The protocol that walks down a tree, in which Alice's input includes her coins. -/
@[reducible] def protocol [Finite J] (coins : Law J) (T : Tree (X × J) Y O) (c : ℕ) : Protocol X Y O O where
  Point := Empty
  width := 0
  Message := Bool
  messages := 2 * c + 1
  messages_pos := Nat.succ_pos _
  alice := { Tape := J, tape := coins, say x j t := .ret (sayA (x, j) (node T t)), output _ _ t := .ret (firstLeaf (node T t)) }
  bob := { Tape := Unit, tape := .pure (), say y _ t := .ret (sayB y (node T t)), output _ _ t := .ret (firstLeaf (node T t)) }

theorem execute_protocol [Finite J] (coins : Law J) {T : Tree (X × J) Y O} {c : ℕ} (h : T.cost ≤ c) :
    (protocol coins T c).execute x y = coins.map fun j =>
      let t := talk T (x, j) y (2 * c + 1)
      ⟨Empty.elim, t, ⟨x, j, t, []⟩, ⟨y, (), t, []⟩, T.run (x, j) y, T.run (x, j) y⟩ := by
  have history (H j n) : (protocol coins T c).history H x j y () n = talk T (x, j) y n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Protocol.history, ih]; rfl
  have none (l : List Empty) : l = [] := Subsingleton.elim _ _
  refine Eq.trans (Law.bind_congr _ fun H => Law.bind_congr _ fun j => ?_) (Law.bind_const (unif (Empty → Word 0)) _)
  obtain rfl : H = Empty.elim := Subsingleton.elim _ _
  refine congrArg Law.pure ?_
  simp only [history, Party.view, none (Party.asked ..), List.map_nil, Cryptography.QueryAlg.run, firstLeaf_node _ _ _ h]

end Turns

/-- Alice announces a uniform index `j` of `b` bits, and the parties run `T j`. -/
theorem exists_of_trees {dom : Set (X × Y)} {f : X → Y → O} {b c : ℕ} {δ : ℝ} (T : Fin (2 ^ b) → Tree X Y O)
    (cost : ∀ j, (T j).cost ≤ c) (computes : ∀ j, ∀ e ∈ dom, (T j).run e.1 e.2 = f e.1 e.2)
    (rarely : ∀ i e e', Adjacent dom f i e e' → ((unif _).pr fun j => Separates (T j) e e') ≤ δ) :
    ∃ Q : Protocol X Y O O, Q.NoOracle ∧ Q.Correct dom f f 0 ∧ Q.Private dom f f 0 δ ∧ Q.SendsAtMost (2 * (b + c) + 1 : ℕ) := by
  let S : Tree (X × Fin (2 ^ b)) Y O := (announce (·.2.val) b).bind fun j => (T (.ofNat _ j)).comap Prod.fst id
  have short : S.cost ≤ b + c := (cost_bind_le _ fun j => by simpa using cost _).trans
    (Nat.add_le_add_right (cost_announce_le ..) c)
  have index (j : Fin (2 ^ b)) := Nat.mod_eq_of_lt j.isLt
  have announced (j : Fin (2 ^ b)) (e e' : X × Y) (n : ℕ) :
      (announce (fun a : X × Fin (2 ^ b) => a.2.val) n).transcript (e.1, j) e.2 =
        (announce (fun a : X × Fin (2 ^ b) => a.2.val) n).transcript (e'.1, j) e'.2 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [announce, Communication.Protocol.transcript, ih]
  have alike {α : Type} {i e e'} (adjacent : Adjacent dom f i e e') (view : Fin (2 ^ b) → List Bool → α) :
      Close δ ((unif _).map fun j => view j (Turns.talk S (e.1, j) e.2 (2 * (b + c) + 1)))
        ((unif _).map fun j => view j (Turns.talk S (e'.1, j) e'.2 (2 * (b + c) + 1))) := by
    refine Close.mono (close_map_map _ _ _) (le_trans (Law.pr_mono _ ?_) (rarely i e e' adjacent))
    intro j differ (same : (T j).transcript e.1 e.2 = (T j).transcript e'.1 e'.2)
    exact differ (congrArg (view j) (Turns.talk_congr S (e.1, j) e.2 (by simp [S, index, same, announced j e e']) _))
  refine ⟨Turns.protocol (unif _) S (b + c), ⟨Empty.elim⟩, fun x y mem => ?_, ⟨?_, ?_⟩, by simp, le_rfl⟩
  · rw [Turns.execute_protocol _ _ _ short]
    simp [S, index, computes _ _ mem]
  · intro x y y' left right value
    rw [Turns.execute_protocol _ _ _ short, Turns.execute_protocol _ _ _ short]
    exact .of_close (alike (i := false) ⟨left, right, rfl, value⟩ fun j t =>
      ((Empty.elim, ⟨x, j, t, []⟩) : (Empty → Word 0) × (Turns.protocol (unif _) S (b + c)).alice.View))
  · intro x x' y left right value
    rw [Turns.execute_protocol _ _ _ short, Turns.execute_protocol _ _ _ short]
    exact .of_close (alike (i := true) ⟨left, right, rfl, value⟩ fun _ t =>
      ((Empty.elim, ⟨y, (), t, []⟩) : (Empty → Word 0) × (Turns.protocol (unif _) S (b + c)).bob.View))

end SemiHonest.Deterministic
