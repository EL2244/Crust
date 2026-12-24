import Shared.Complexity.Classes.Oracle
import Shared.Complexity.PolyTime.Binary.Int

/-!
# The time of a recursive algorithm

If each level of a recursion takes polynomial time, given an oracle for the level below, and if all arguments and results are
short, then `d` levels take time `n ^ O(d)`. (Treating each level as a polynomial-time subroutine of the next would give only
`n ^ 2 ^ O(d)`.) The proof is the usual one, with a stack of the calls that are under way.
-/

noncomputable section

namespace ParityInterpolation

open Complexity

/-! ## A stack machine -/

namespace Stack

variable {X : Type} (M : OracleAlgorithm (ℕ × X) X X X)

/-- The last result, and the calls that are under way. A call has a level, an argument and the answers so far. -/
abbrev State (X : Type) := X × List ((ℕ × X) × List X)

/-- The result `y` is handed to the caller, if there is one. -/
def hand (y : X) : List ((ℕ × X) × List X) → State X
  | [] => (y, [])
  | caller :: rest => (y, (caller.1, caller.2 ++ [y]) :: rest)

/-- The newest call asks its next question or returns. -/
def step (σ : State X) : State X :=
  match σ.2 with
  | [] => (σ.1, [])
  | call :: rest =>
    if call.2.length < M.rounds call.1 then (σ.1, ((call.1.1 - 1, M.query call.1 call.2), []) :: call :: rest)
    else hand (M.output call.1 call.2) rest

/-- If a call asks at most `B` questions, then a call of level `i` returns in fewer than `(B + 2) ^ (i + 1)` steps. -/
theorem returns {F : ℕ → X → X} (eq : ∀ i x, F i x = M.run (F (i - 1)) (i, x)) (bottom : ∀ x, M.rounds (0, x) = 0) {B i : ℕ}
    (few : ∀ j ≤ i, ∀ x, M.rounds (j, x) ≤ B) (x y : X) (rest : List ((ℕ × X) × List X)) :
    ∃ n < (B + 2) ^ (i + 1), (step M)^[n] (y, ((i, x), []) :: rest) = hand (F i x) rest := by
  induction i using Nat.strong_induction_on generalizing x y rest with | _ i ih
  have asked : ∀ k ≤ M.rounds (i, x), ∃ n ≤ k * (B + 2) ^ i, ∃ y',
      (step M)^[n] (y, ((i, x), []) :: rest) = (y', ((i, x), M.answers (F (i - 1)) (i, x) k) :: rest) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, Nat.zero_le _, y, rfl⟩
    | succ k earlier =>
      obtain ⟨n, hn, y', before⟩ := earlier (by omega)
      have pos : i ≠ 0 := by rintro rfl; simp [bottom] at hk
      obtain ⟨m, hm, call⟩ :=
        ih (i - 1) (by omega) (fun j hj => few j (by omega)) (M.query (i, x) (M.answers (F (i - 1)) (i, x) k)) y'
        (((i, x), M.answers (F (i - 1)) (i, x) k) :: rest)
      rw [Nat.sub_add_cancel (by omega)] at hm
      refine ⟨m + (n + 1), by rw [Nat.succ_mul]; omega, F (i - 1) (M.query (i, x) (M.answers (F (i - 1)) (i, x) k)), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', before]
      simp only [step, M.length_answers, ite_eq_left (Nat.lt_of_succ_le hk)]
      exact call
  obtain ⟨n, hn, y', before⟩ := asked _ le_rfl
  refine ⟨n + 1, ?_, ?_⟩
  · have := Nat.mul_le_mul_right ((B + 2) ^ i) (few i le_rfl x)
    have : 0 < (B + 2) ^ i := Nat.pow_pos (by omega)
    rw [pow_succ', Nat.add_mul]
    omega
  · rw [Function.iterate_succ_apply', before, eq i x]
    simp [step, OracleAlgorithm.run]

/-- The state grows slowly. -/
theorem size_le (d n : ℕ) (x : X) : ((step M)^[n] (x, [((d, x), [])])).2.length ≤ n + 1 ∧
    ∀ call ∈ ((step M)^[n] (x, [((d, x), [])])).2, call.1.1 ≤ d ∧ call.2.length ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (step M)^[n] (x, [((d, x), [])]) = σ at ih ⊢
    obtain ⟨y, _ | ⟨call, rest⟩⟩ := σ
    · simp [step]
    simp only [step]
    split_ifs
    · grind
    · cases rest <;> grind [hand]

end Stack

variable {α : Type} {e : α → Tree}

/-- A recursion of depth `d` in which each call makes at most `B` calls takes time polynomial in `B ^ d`. -/
theorem ptime_of_recursive {X : α → Type} [∀ a, Coded (X a)] (hX : Bounded e X)
    (M : ∀ a, OracleAlgorithm (ℕ × X a) (X a) (X a) (X a)) {F : ∀ a, ℕ → X a → X a}
    (eq : ∀ a i x, F a i x = (M a).run (F a (i - 1)) (i, x)) (bottom : ∀ a x, (M a).rounds (0, x) = 0)
    (step : PTime (ext e fun a => Stack.State (X a)) fun p => Stack.step (M p.1) p.2)
    {B d : α → ℕ} (few : ∀ a, ∀ i ≤ d a, ∀ x, (M a).rounds (i, x) ≤ B a) (time : PBound e fun a => (B a + 2) ^ (d a + 1))
    {x : ∀ a, X a} (hd : PTime e d) (hx : PTime e x) : PTime e fun a => F a (d a) (x a) := by
  obtain ⟨t, ht, enough⟩ := time.exists_ptime
  have any : SmallIf e fun a (_ : X a) => True := .of_bounded hX
  refine (PTime.iterate_of_invariant (f := fun a => Stack.step (M a)) (z := fun a => (x a, [((d a, x a), [])]))
    (any.prod (.list ht.succ.pbound (((SmallIf.le hd.pbound).prod any).prod (.length_le ht.pbound hX))))
    (fun a n hn => ?_) step ht (by polytime)).fst.congr fun a => ?_
  · obtain ⟨length, calls⟩ := Stack.size_le (M a) (d a) n (x a)
    exact ⟨trivial, length.trans (Nat.succ_le_succ hn), fun call h => ⟨⟨(calls call h).1, trivial⟩, (calls call h).2.trans hn⟩⟩
  · obtain ⟨n, hn, done⟩ := Stack.returns (M a) (eq a) (bottom a) (few a) (x a) (x a) []
    rw [← Nat.sub_add_cancel (hn.le.trans (enough a)), Function.iterate_add_apply, done, Function.iterate_fixed rfl]
    rfl

/-! ## From oracles to recursion -/

/-- A code of length at most `b + 1`. -/
abbrev Short (b : ℕ) := {t : Tree // codeLength t ≤ b + 1}

/-- A code that is too long is replaced. This does not happen to the codes that matter. -/
def clip (b : ℕ) (t : Tree) : Short b :=
  ⟨if codeLength t ≤ b then t else .nil, by split_ifs; exacts [by omega, Nat.le_add_left 1 b]⟩

theorem clip_enc {β : Type} [Coded β] {b : ℕ} {x : β} (h : (enc x).size ≤ b) : (clip b (enc x)).1 = enc x :=
  ite_eq_left ((codeLength_eq _).trans_le h)

/-- One algorithm for all levels, with the parameters `c`: it runs `base` at level 0 and `M` at the others. -/
def allLevels (base : Tree → Tree) (M : OracleAlgorithm (Tree × ℕ × Tree) Tree Tree Tree) (c : Tree) (b : ℕ) :
    OracleAlgorithm (ℕ × Short b) (Short b) (Short b) (Short b) where
  rounds x := if x.1 = 0 then 0 else M.rounds (c, x.1 - 1, x.2.1)
  query x l := clip b (M.query (c, x.1 - 1, x.2.1) (l.map (·.1)))
  output x l := clip b (if x.1 = 0 then base (enc (c, x.2.1)) else M.output (c, x.1 - 1, x.2.1) (l.map (·.1)))

def runLevels {X : Type} (M : OracleAlgorithm (ℕ × X) X X X) : ℕ → X → X
  | 0, x => M.output (0, x) []
  | i + 1, x => M.run (runLevels M i) (i + 1, x)

theorem allLevels_run {base : Tree → Tree} {M : OracleAlgorithm (Tree × ℕ × Tree) Tree Tree Tree} {c : Tree} {b i : ℕ}
    (O : Short b → Short b) (x : Short b) :
    (allLevels base M c b).run O (i + 1, x) = clip b (M.run (fun q => (O (clip b q)).1) (c, i, x.1)) := by
  have (k : ℕ) : ((allLevels base M c b).answers O (i + 1, x) k).map (·.1) =
      M.answers (fun q => (O (clip b q)).1) (c, i, x.1) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OracleAlgorithm.answers, OracleAlgorithm.answers, List.map_append, ← ih]; rfl
  rw [OracleAlgorithm.run, OracleAlgorithm.run, ← this]
  rfl

variable {X : α → ℕ → Type} [∀ a i, Coded (X a i)] {Y : ∀ a i, X a i → Type} [∀ a i x, Coded (Y a i x)]

/-- A call of level `i + 1`, together with any oracle that answers the calls of level `i` correctly. -/
structure Call (d : α → ℕ) (F : ∀ a i x, Y a i x) where
  a : α
  i : ℕ
  lt : i < d a
  argument : X a (i + 1)
  oracle : Tree → Tree
  correct : ∀ x : X a i, oracle (enc x) = enc (F a i x)

/-- What the algorithm sees of a call. -/
def Call.code {d : α → ℕ} {F : ∀ a i x, Y a i x} (e : α → Tree) (p : Call d F) : Tree := enc (e p.a, p.i, p.argument)

/-- **Recursion.** Let each level take polynomial time, given an oracle for the level below, and let all arguments and results
have polynomial length. Then level `d` takes time polynomial in `n ^ d`, where `n` is the length of the parameters. -/
theorem ptime_of_levels {d b : α → ℕ} (F : ∀ a i x, Y a i x) (hd : PTime e d) (hb : PBound e b)
    (small : ∀ a i x, (enc x).size ≤ b a ∧ (enc (F a i x)).size ≤ b a)
    (base : PTime (ext e (X · 0)) fun p => F p.1 0 p.2)
    (step : OTime (Call.code e) (fun p : Call d F => F p.a (p.i + 1) p.argument) Call.oracle)
    {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun p => e (φ p)) {x : ∀ p, X (φ p) (d (φ p))} (hx : PTime e' x)
    (time : PBound e' fun p => ((e (φ p)).size + 1) ^ d (φ p)) : PTime e' fun p => F (φ p) (d (φ p)) (x p) := by
  obtain ⟨b, hb, small⟩ : ∃ b, PTime e b ∧ ∀ a i x, (enc x).size ≤ b a ∧ (enc (F a i x)).size ≤ b a :=
    let ⟨b, hb, le⟩ := hb.exists_ptime
    ⟨b, hb, fun a i x => ⟨(small a i x).1.trans (le a), (small a i x).2.trans (le a)⟩⟩
  -- The two algorithms, as they act on arbitrary codes.
  obtain ⟨first, hfirst, first_eq⟩ := PTime.exists_on_trees (f := fun p : Σ a, X a 0 => enc (F p.1 0 p.2)) base .nil
  let Idle := {p : Call d F // (p.oracle .nil).size ≤ b p.a + 1}
  obtain ⟨M, hM, run_eq, -⟩ := OTime.exists_algorithm_of_short (x := fun p : Idle => (e p.1.a, p.1.i, enc p.1.argument))
    (f := fun p => enc (F p.1.a (p.1.i + 1) p.1.argument)) (O := fun p => p.1.oracle) (OTree.reindex step Subtype.val) .nil .nil
    ((hb.succ.pbound.pull (fun p : Idle => p.1.a) PTree.self.fst).of_le fun p => p.2)
  let A (a : α) := allLevels first M (e a) (b a)
  have correct (a) : ∀ i ≤ d a, ∀ x : X a i, (runLevels (A a) i (clip (b a) (enc x))).1 = enc (F a i x) := by
    intro i hi
    induction i with
    | zero =>
      intro x
      rw [← clip_enc (small a 0 x).2, ← first_eq ⟨a, x⟩]
      exact congrArg (fun t => (clip (b a) (first (.node (e a) t))).1) (clip_enc (small a 0 x).1)
    | succ i ih =>
      intro x
      rw [runLevels, allLevels_run, clip_enc (small a _ x).1, ← clip_enc (small a _ x).2,
        ← run_eq ⟨⟨a, i, hi, x, fun q => (runLevels (A a) i (clip (b a) q)).1, ih (by omega)⟩,
          (codeLength_eq (β := Tree) _).ge.trans (runLevels (A a) i _).2⟩]
  -- A call makes polynomially many calls.
  have short : Bounded e fun a => Short (b a) := ⟨_, hb.succ.pbound, fun _ t => (codeLength_eq t.1).ge.trans t.2⟩
  have code : PTime e e := PTree.self
  obtain ⟨B, hB, few⟩ := PBound.exists_forall_le (e := e) (β := fun a => Fin (d a + 1) × Short (b a))
    (m := fun p => (A p.1).rounds (p.2.1.val, p.2.2))
      (PTime.pbound (by simp only [A, allLevels]; polytime [hM.rounds])) (by ptime)
  have total : PBound e' fun p => (B (φ p) + 2) ^ (d (φ p) + 1) := by
    obtain ⟨c, le⟩ := hB.add (.const 2)
    refine PBound.mul ((time.pow c).of_le fun p => ?_) ((hB.add (.const 2)).pull φ hφ)
    exact (Nat.pow_le_pow_left (le _) _).trans_eq (pow_right_comm ..)
  have hb' := hb.pull φ hφ
  have code' : PTime e' fun p => e (φ p) := hφ
  have hx' : PTime e' fun p => enc (x p) := hx
  have hfirst' : PolyTime fun q : Tree × Tree => first (enc q) := (hfirst.pull (enc : Tree × Tree → Tree) .self).polyTime
  refine PTree.congr (ptime_of_recursive (short.pull φ hφ) (fun p => A (φ p)) (F := fun p => runLevels (A (φ p)))
    (fun _ i _ => by cases i <;> rfl) (fun _ _ => rfl) ?_ (fun p i hi t => few ⟨φ p, ⟨i, Nat.lt_succ_of_le hi⟩, t⟩) total
    (x := fun p => clip _ (enc (x p))) (hd.pull φ hφ) (by polytime)) fun p => (correct _ _ le_rfl _).symm
  simp only [Stack.step, A, allLevels]
  polytime [hM.rounds, hM.query, hM.output]

end ParityInterpolation
