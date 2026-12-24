import OneWayActions.Machines.Programs
import OneWayActions.Machines.Calculus

/-!
# A machine with an oracle unrolls into a straight-line program

The library has this for machines without an oracle. The one new point is that the length of a query is not known in advance.
So the program asks about every prefix of the wires that hold the query, and then picks out the answer that it wanted.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography StraightLine

variable {α : Type} {e : α → Tree} {k : α → ℕ} {O : Oracle}

/-- From the code `e a` one can write down, in polynomial time, a program that computes `f a` on lists of length `k a`. -/
def Unrolls (O : Oracle) (e : α → Tree) (k : α → ℕ) (f : α → List Bool → List Bool) : Prop :=
  ∃ P : α → StraightLine, PTime e P ∧ ∀ a x, x.length = k a → (P a).Turns O x (f a x)

/-- A computation without the oracle. -/
theorem unrolls_of_ptime (f : α → List Bool → List Bool) (hk : PTime e k)
    (hf : PTime (ext e fun _ => List Bool) fun p => f p.1 p.2) : Unrolls O e k f := by
  obtain ⟨m, hm, short⟩ := exists_bound_of_length (f := fun a x => (f a x).length) hk hf.length
  obtain ⟨N, hN, computes⟩ :=
    PTime.exists_netlist (e := e) (f := fun a (x : Str (k a)) => strOfList (m a) (f a (listOfStr x))) (by ptime)
  refine ⟨fun a => ofGates (N a).2, ptime_ofGates hm hN.sigmaFst hN.sigmaSnd, fun a x length w top => ?_⟩
  have turns : (ofGates (N a).2).Turns O _ (listOfStr ((N a).run _)) := turns_ofGates (N a).2 (strOfList (k a) x)
  simp only [computes, listOfStr_strOfList length] at turns
  exact (prefix_listOfStr_strOfList (short a x length)).trans (turns w top)

/-- The instructions that ask about the first 0, 1, ..., `n - 1` wires below the top `k`. -/
def askPrefixes (k n : ℕ) : List Instruction := (List.range n).map fun l => .inr ((List.range l).map (k + ·))

/-- One of these prefixes is the query. -/
theorem getElem?_askPrefixes (x query rest : List Bool) {n : ℕ} (short : query.length < n) :
    ((askPrefixes x.length n).map (Instruction.value O (x ++ query ++ rest)))[query.length]? = some (O query) := by
  simp only [askPrefixes, List.map_map, List.getElem?_map, List.getElem?_range short, Option.map_some, Function.comp,
    Instruction.value]
  refine congrArg (some <| O ·) (List.ext_getElem (by simp) fun i _ lt => ?_)
  simp [List.getElem?_append_right, List.getElem?_append_left lt, lt]

/-- One query: write it down, ask about all the prefixes, and pick out the right answer. -/
theorem unrolls_ask (query : α → List Bool → List Bool) (hk : PTime e k)
    (hquery : PTime (ext e fun _ => List Bool) fun p => query p.1 p.2) : Unrolls O e k fun a x => x ++ [O (query a x)] := by
  obtain ⟨n, hn, short⟩ := exists_bound_of_length (f := fun a x => (query a x).length + 1) hk hquery.length.succ
  obtain ⟨write, hwrite, writes⟩ := unrolls_of_ptime (O := O) (fun a x => x ++ query a x) hk (PTime.var.append hquery)
  obtain ⟨pick, hpick, picks⟩ := unrolls_of_ptime (O := O)
    (fun a y => y.drop (n a) ++ [y.getD (query a (y.drop (n a))).length false]) (hn.addNat hk) (by ptime)
  refine ⟨fun a => write a ++ (layer (askPrefixes (k a) (n a)) ++ pick a), by unfold askPrefixes; ptime,
    fun a x length => (writes a x length).append ?_⟩
  rintro _ ⟨rest, rfl⟩
  have wanted := getElem?_askPrefixes (O := O) x (query a x) rest (short a x length)
  rw [run_append, run_layer]
  rw [length] at wanted
  generalize hanswers : (askPrefixes (k a) (n a)).map _ = answers at wanted
  have count : answers.length = n a := by simp [← hanswers, askPrefixes]
  have inRange : (query a x).length < answers.length := count ▸ short a x length
  simpa [← count, List.getElem?_append_left inRange, wanted] using
    picks a (answers ++ x) (by simp [count, length]) (answers ++ (x ++ query a x ++ rest)) (by simp)

/-- Further queries do not change the earlier answers. -/
theorem take_answers {X Q A Y : Type} (M : OracleAlgorithm X Q A Y) (O : Q → A) (x : X) {i j : ℕ} (le : i ≤ j) :
    (M.answers O x j).take i = M.answers O x i := by
  induction le with
  | refl => exact List.take_of_length_le (M.length_answers O x i).le
  | step le ih => rwa [OracleAlgorithm.answers, List.take_append_of_le_length (by rwa [M.length_answers])]

/-- **Every machine with an oracle unrolls.** The program keeps the input and the answers so far on top of its wires. -/
theorem unrolls_of_oTime (f : α → List Bool → List Bool) (hk : PTime e k)
    (hf : OTime (ext e fun _ => List Bool) (fun p => f p.1 p.2) fun _ => O) : Unrolls O e k f := by
  obtain ⟨M, hM, computes⟩ := OTime.exists_algorithm (x := fun p : Σ _ : α, List Bool => (e p.1, p.2)) (Y := List Bool) hf
  have code : PTime e e := PTree.self
  have query : Efficient M.query := efficient_iff.2 (hM.query.ptime.pull (fun p : Σ _, _ => (p.1, p.2)) PTree.self)
  have output : Efficient M.output := efficient_iff.2 (hM.output.ptime.pull (fun p : Σ _, _ => (p.1, p.2)) PTree.self)
  -- The program makes the same number of queries on every input, and the last part discards the answers that are too many.
  obtain ⟨rounds, hrounds, enough⟩ := exists_bound_of_length (f := fun a x => M.rounds (e a, x)) hk
    (hM.rounds.ptime.pull (fun p : Σ _ : α, List Bool => (e p.1, p.2)) PTree.self)
  obtain ⟨round, hround, asks⟩ := unrolls_ask (O := O) (e := ext e fun _ => ℕ)
    (fun p s => M.query (e p.1, s.take (k p.1)) (s.drop (k p.1))) (hk.weaken.addNat .var) (by ptime [query.call])
  obtain ⟨finish, hfinish, outputs⟩ := unrolls_of_ptime (O := O)
    (fun a s => M.output (e a, s.take (k a)) ((s.drop (k a)).take (M.rounds (e a, s.take (k a))))) (hk.addNat hrounds)
    (output.call (by ptime) (.take (hM.rounds.ptime.pull _ (code.weaken.pair (.take hk.weaken .var))) (by ptime)))
  refine ⟨fun a => ((List.range (rounds a)).flatMap fun i => round ⟨a, i⟩) ++ finish a,
    (PTime.flatMap (f := fun a i => round ⟨a, i⟩) hrounds.range hround).append hfinish, fun a x length => ?_⟩
  -- After `i` rounds, the input and the first `i` answers are on top.
  have loop := turns_flatMap (O := O) (P := fun i => round ⟨a, i⟩) (fun i => x ++ M.answers O (e a, x) i)
    (fun i => by simpa [← length, OracleAlgorithm.answers] using asks ⟨a, i⟩ (x ++ M.answers O (e a, x) i)) (rounds a)
  have last := outputs a (x ++ M.answers O (e a, x) (rounds a)) (by simp [length])
  rw [← computes ⟨a, x⟩, OracleAlgorithm.run]
  simpa [← length, OracleAlgorithm.answers, take_answers M O _ (enough a x length)] using loop.append last

end OneWayActions
