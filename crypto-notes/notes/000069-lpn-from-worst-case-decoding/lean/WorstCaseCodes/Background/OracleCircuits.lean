import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Cryptography.Basic
import WorstCaseCodes.Definitions

/-!
# A circuit in place of the oracle

An algorithm that runs in polynomial time, and whose oracle is a small circuit, is a small randomized circuit. The gates of
the oracle are given to it as advice, and polynomial time with advice gives polynomial size.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography

private theorem answers_of_deterministic {Q A : Type} (oracle : Q → A) (query : List A → Q) (t : ℕ) :
    answers (fun q => .pure (oracle q)) query t = .pure ((fun past => past ++ [oracle (query past)])^[t] []) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [answers, ih, Function.iterate_succ_apply']; rfl

variable {γ : Type} {e : γ → Tree}

/-- If the oracle can be computed in polynomial time, then the algorithm can do without it. -/
theorem RandomizedOracleAlgorithm.IsPolyTime.psample_run {α : Type} {Q A Y : α → Type} [Coded α] [∀ a, Coded (Q a)]
    [∀ a, Coded (A a)] [∀ a, Coded (Y a)] {M : RandomizedOracleAlgorithm α Q A Y} (fast : M.IsPolyTime) {a : γ → α}
    (input : PTime e a) (oracle : ∀ c, Q (a c) → A (a c)) (easy : PTime (ext e fun c => Q (a c)) fun p => oracle p.1 p.2)
    (short : Bounded e fun c => A (a c)) : PSample e fun c => M.run (a c) fun q => .pure (oracle c q) := by
  let Coins (c : γ) := Str (M.coins (a c))
  let ask (p : Σ c, Coins c) (past : List (A (a p.1))) := past ++ [oracle p.1 (M.query (a p.1) (p.2, past))]
  have length (p t) : ((ask p)^[t] []).length = t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', List.length_append, ih, List.length_singleton]
  have calls : PTime (ext e Coins) fun p => M.calls (a p.1) := (fast.calls.ptime.pull a input).weaken
  have question : PTime (ext (ext e Coins) fun p => List (A (a p.1))) fun q => M.query (a q.1.1) (q.1.2, q.2) :=
    fast.query.call input.weaken.weaken (PTime.var.weaken.pair .var)
  have answer := easy.pull (fun q : Σ p : Σ c, Coins c, List (A (a p.1)) => ⟨q.1.1, M.query (a q.1.1) (q.1.2, q.2)⟩)
    (PTree.node (by exact PTree.self.fst.fst) question)
  have all : PTime (ext e Coins) fun p => (ask p)^[M.calls (a p.1)] [] :=
    .iterate_of_invariant (.length_le calls.pbound (short.pull _ ptree_ext)) (fun p t le => (length p t).trans_le le)
      (PTime.var.append (answer.cons .nil)) calls .nil
  refine ⟨fun c => M.coins (a c), fun c ρ => M.output (a c) (ρ, (ask ⟨c, ρ⟩)^[M.calls (a c)] []),
    fast.coins.ptime.pull a input, fast.output.call input.weaken (PTime.var.pair all), fun c => ?_⟩
  simp only [RandomizedOracleAlgorithm.run, answers_of_deterministic]
  rfl

/-- A map that can be sampled in polynomial time has randomized circuits of polynomial size. -/
theorem hasRandomCirc_of_psample {X Y : γ → Type} [∀ c, Bits (X c)] [∀ c, Coded (X c)] [∀ c, Coded (Idx (X c))]
    [∀ c, Bits (Y c)] [∀ c, Coded (Y c)] [∀ c, Coded (Idx (Y c))] {f : ∀ c, X c → Law (Y c)}
    (fast : PSample (ext e X) fun p => f p.1 p.2) (hX : PSpace e X) (hY : PSpace e Y) (short : Bounded e X) :
    ∃ s, PBound e s ∧ ∀ c, HasRandomCirc (f c) (s c) := by
  obtain ⟨coins, g, hcoins, hg, eq⟩ := fast.common (Z := fun c _ => Y c) short
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := e) (f := fun c (p : X c × Str (coins c)) => g c p.1 p.2) (by ptime)
    (by ptime) hY
  exact ⟨_, hcoins.pbound.add hs, fun c => ⟨coins c, Nat.le_add_right .., _, (circ c).mono (Nat.le_add_left ..), eq c⟩⟩

/-- The sizes of a decoder's input, and a solver for it that has a circuit of size `T`. -/
private structure SolverCircuit where
  (n m T : ℕ)
  solver : Equations (n / 2) m → Str (n / 2)
  small : HasCirc solver T

/-- A decoder that runs in polynomial time turns the circuit of a solver into a randomized circuit of polynomial size. -/
theorem hasRandomCirc_run {M : DecoderWithSolver} (fast : M.IsPolyTime) :
    ∃ c : ℕ, ∀ (n m T : ℕ) (solver : Equations (n / 2) m → Str (n / 2)), HasCirc solver T →
      HasRandomCirc (Y := Str n)
        (fun p : Matrix (Fin n) (Fin n) F2 × Str n => M.run ⟨n, m, T, p.1, p.2⟩ fun q => .pure (solver q))
        ((2 * (n + m + T) + 6) ^ c) := by
  let sizes (S : SolverCircuit) : Tree := enc (S.n, S.m, S.T)
  have hn : PTime sizes (·.n) := PTree.self.fst
  have hm : PTime sizes (·.m) := PTree.self.snd.fst
  -- The code `e` holds the sizes and the gates of the solver.
  obtain ⟨e, known, short, easy⟩ := exists_advice (e := sizes) (f := fun S => S.solver) (fun S => S.small)
    (PTime.pbound PTree.self.snd.snd) (by ptime) (by ptime)
  replace hn : PTime e (·.n) := known.fst
  replace hm : PTime e (·.m) := known.snd.fst
  have hT : PTime e (·.T) := known.snd.snd
  let X (S : SolverCircuit) := Matrix (Fin S.n) (Fin S.n) F2 × Str S.n
  have input : PTime (ext e X) fun p => (⟨p.1.n, p.1.m, p.1.T, p.2.1, p.2.2⟩ : Input) :=
    hn.weaken.pair (hm.weaken.pair (hT.weaken.pair .var))
  obtain ⟨s, hs, circ⟩ := hasRandomCirc_of_psample (e := e) (X := fun S => Matrix (Fin S.n) (Fin S.n) F2 × Str S.n)
    (Y := fun S => Str S.n) (f := fun S p => M.run ⟨S.n, S.m, S.T, p.1, p.2⟩ fun q => .pure (S.solver q))
    (fast.psample_run input (fun p => p.1.solver) (easy.pull _ (ptree_ext.ext_map _))
      (Bounded.pull (β := fun S : SolverCircuit => Str (S.n / 2)) (by ptime) _ ptree_ext)) (by ptime) (by ptime) (by ptime)
  obtain ⟨c, le⟩ := hs.pull_of_size id short
  refine ⟨c, fun n m T solver small => (circ ⟨n, m, T, solver, small⟩).mono ((le _).trans_eq ?_)⟩
  change ((enc n).size + ((enc m).size + (enc T).size + 1) + 1 + 1) ^ c = _
  simp only [size_enc_nat]
  exact congrArg (· ^ c) (by ring)

end WorstCaseCodes
