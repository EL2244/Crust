import CollisionNP.Corollaries
import Shared.Complexity.PolyTime.Machine.Turing

/-!
# An oracle machine is a reduction

A `Reduction` is described by what it asks next, and its queries have a type. A reader may prefer a machine with a finite
control, whose queries and answers are plain strings. Here we show that every such machine is a `Reduction`, and deduce the
title, the barrier for one family and Theorem 1.2 for these machines. Nothing in this file is used in the proofs.
-/

noncomputable section

namespace CollisionNP.Sanity

open Complexity PromiseProblem

/-- What a machine does in one step: its next state, whether it calls the oracle, and for each stack whether to pop it and
what to push. -/
abbrev Action (states stackCount : ℕ) : Type := Fin states × Bool × (Fin stackCount → Bool × Option Bool)

/-- A machine with a finite control and at least four stacks of bits. Stack 0 holds the query, stack 1 receives the answer,
stack 2 starts with the input and stack 3 with the coins. -/
structure OracleMachine where
  (states workStacks : ℕ)
  start : Fin states
  accept : Fin states → Bool
  /-- The action depends on the state and on the top of each stack. -/
  action : Fin states × (Fin (workStacks + 4) → Option Bool) → Action states (workStacks + 4)

namespace OracleMachine

variable (M : OracleMachine)

/-- The state and the stacks. -/
abbrev Config : Type := Fin M.states × (Fin (M.workStacks + 4) → List Bool)

/-- The first configuration, from the input and the coins. -/
def init (x : List Bool × List Bool) : M.Config :=
  (M.start, fun i => if i.val = 2 then x.1 else if i.val = 3 then x.2 else [])

/-- The result of the action `t`, if the oracle would answer `a`. -/
def perform (t : Action M.states (M.workStacks + 4)) (c : M.Config) (a : List Bool) : M.Config :=
  (t.1, fun i => if t.2.1 = true ∧ i.val = 1 then a
    else (t.2.2 i).2.toList ++ if (t.2.2 i).1 = true then (c.2 i).tail else c.2 i)

/-- One step, if the oracle would answer `a`. -/
def step (c : M.Config) (a : List Bool) : M.Config := M.perform (M.action (c.1, fun i => (c.2 i).head?)) c a

/-- The verdict after `poly T n` steps with as many coins, on an input of length `n`. -/
def verdict (T : ℕ) (O : List Bool → List Bool) (x : List Bool) : Law Bool :=
  law fun ρ : Fin (poly T x.length) → Bool =>
    M.accept ((fun c : M.Config => M.step c (O (c.2 0)))^[poly T x.length] (M.init (x, List.ofFn ρ))).1

/-- The same, when each call is answered with a fresh sample from `O`. -/
def verdictFresh (T : ℕ) (O : List Bool → Law (List Bool)) (x : List Bool) : Law Bool :=
  (unif (Fin (poly T x.length) → Bool)).bind fun ρ =>
    ((Law.pure (M.init (x, List.ofFn ρ))).steps (fun c => (O (c.2 0)).map (M.step c)) (poly T x.length)).map
      fun c => M.accept c.1

/-! ## The machine can be run again on recorded answers -/

/-- A step adds at most one bit to a stack, unless it writes an answer there. -/
theorem length_step (c : M.Config) (a : List Bool) (i : Fin (M.workStacks + 4)) :
    ((M.step c a).2 i).length ≤ (c.2 i).length + 1 ∨ i.val = 1 ∧ (M.step c a).2 i = a := by
  rw [step]
  generalize M.action _ = t
  have pushed : (t.2.2 i).2.toList.length ≤ 1 := Option.length_toList_le
  simp only [perform]
  split_ifs with answered
  · exact .inr ⟨answered.2, rfl⟩
  all_goals exact .inl (by simp only [List.length_append, List.length_tail]; omega)

/-- So the queries are short, however long the answers are. -/
theorem length_query (c : M.Config) (l : List (List Bool)) :
    ((l.foldl M.step c).2 0).length ≤ (c.2 0).length + l.length := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons a l ih =>
    have first := (M.length_step c a 0).resolve_right fun h => by simp at h
    have later := ih (M.step c a)
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem polyTime_step : PolyTime fun p : M.Config × List Bool => M.step p.1 p.2 := by
  have tops : PTime enc fun p : M.Config × List Bool => (p.1.1, fun i => (p.1.2 i).head?) := by polytime
  have effect : PolyTime fun p : Action M.states (M.workStacks + 4) × M.Config × List Bool => M.perform p.1 p.2.1 p.2.2 := by
    unfold perform
    polytime
  exact (effect.call ((tops.table M.action).pair PTime.self)).polyTime

/-- The configuration can be computed from the input, the coins and the answers so far. -/
theorem polyTime_replay : PolyTime fun p : (List Bool × List Bool) × List (List Bool) => p.2.foldl M.step (M.init p.1) := by
  -- After `j` steps, no stack is longer than `N p + j`.
  let N (p : (List Bool × List Bool) × List (List Bool)) := p.1.1.length + p.1.2.length + p.2.flatten.length
  have hN : PTime enc fun p => N p + p.2.length := by unfold N; polytime
  refine PTime.polyTime (PTime.foldl_of_invariant (e := enc) (l := fun p : (List Bool × List Bool) × List (List Bool) => p.2)
    (f := fun _ => M.step) (z := fun p => M.init p.1) (fun p j (c : M.Config) => ∀ i, (c.2 i).length ≤ N p + j)
    ?short (fun p i => ?initially) (fun p j c a ha h i => ?kept) (by ptime) (by unfold init; polytime)
    (M.polyTime_step.call (x := fun p : Σ _ : Σ _, M.Config, List Bool => (p.1.2, p.2)) (by ptime)))
  case short =>
    have strings : Bounded enc fun p => {w : List Bool // w.length ≤ N p + p.2.length} := .list (.const Bool) hN.pbound
    have forget : PTime (ext enc fun p =>
        Fin M.states × (Fin (M.workStacks + 4) → {w : List Bool // w.length ≤ N p + p.2.length}))
        fun z => ((z.2.1, fun i => (z.2.2 i).1) : M.Config) := by polytime
    obtain ⟨B, hB, fits⟩ := exists_uniform_bound forget.codeLength.pbound (by ptime)
    exact ⟨B, hB.pbound, fun p c ⟨j, hj, h⟩ => (codeLength_eq c).ge.trans
      (fits ⟨p, c.1, fun i => ⟨c.2 i, (h i).trans (Nat.add_le_add_left hj _)⟩⟩)⟩
  case initially =>
    simp only [init, N, apply_ite List.length, List.length_nil]
    split_ifs <;> omega
  case kept =>
    obtain le | ⟨-, eq⟩ := M.length_step c a i
    · exact le.trans (Nat.succ_le_succ (h i))
    · rw [eq]
      exact (List.sublist_flatten_of_mem ha).length_le.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

/-- The machine as an algorithm that sends its query at every step, and ignores the answers that it did not call for. -/
def algorithm (T : ℕ) : OracleAlgorithm (List Bool × List Bool) (List Bool) (List Bool) Bool where
  rounds x := poly T x.1.length
  query x l := (l.foldl M.step (M.init x)).2 0
  output x l := M.accept (l.foldl M.step (M.init x)).1

theorem isPolyTime_algorithm (T : ℕ) : (M.algorithm T).IsPolyTime where
  rounds := show PolyTime fun x : List Bool × List Bool => poly T x.1.length by polytime
  query := ((show PolyTime fun c : M.Config => c.2 0 by polytime).call M.polyTime_replay.ptime).polyTime
  output := (M.polyTime_replay.ptime.fst.table M.accept).polyTime
  short := by
    obtain ⟨c, hc⟩ := (show PTime enc fun x : List Bool × List Bool => 4 * poly T x.1.length + 1 by polytime).size
    refine ⟨c, fun x l (early : _ < poly T x.1.length) => ?_⟩
    have short : ((M.algorithm T).query x l).length ≤ 0 + l.length := M.length_query (M.init x) l
    simp only [size_enc_nat] at hc
    simp only [codeLength_eq]
    exact (Tree.size_ofBits_le _).trans (le_trans (by omega) (hc x))

/-- **Every randomized polynomial-time oracle machine is a reduction.** -/
theorem exists_reduction (T : ℕ) :
    ∃ R : Reduction (List Bool) (List Bool) (List Bool),
      (∀ O, R.verdict O = M.verdict T O) ∧ ∀ O, R.verdictFresh O = M.verdictFresh T O := by
  refine ⟨⟨fun x => poly T x.length, M.algorithm T, by polytime, M.isPolyTime_algorithm T⟩,
    fun O => funext fun x => Law.bind_congr _ fun ρ => ?_, fun O => funext fun x => Law.bind_congr _ fun ρ => ?_⟩
  · have same (x k) : ((M.algorithm T).answers O x k).foldl M.step (M.init x) =
        (fun c : M.Config => M.step c (O (c.2 0)))^[k] (M.init x) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ← ih, OracleAlgorithm.answers, List.foldl_append]; rfl
    exact congrArg (fun c : M.Config => Law.pure (M.accept c.1)) (same _ _)
  · have same (x k) : (process (fun l => O ((M.algorithm T).query x l)) k).map (·.foldl M.step (M.init x)) =
        (Law.pure (M.init x)).steps (fun c : M.Config => (O (c.2 0)).map (M.step c)) k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Law.steps_succ, ← ih, process_succ]
        simp only [Law.bind_map, Law.map_bind, Law.map_map, List.foldl_append]
        rfl
    exact congrArg (Law.map · fun c : M.Config => M.accept c.1) (same _ _)

end OracleMachine

/-! ## An adaptive machine -/

/-- Ask for the first bit of the input, put the first bit of the answer before it, ask again, and accept if the second answer
starts with 1. -/
def twoQueries : OracleMachine where
  states := 7
  workStacks := 0
  start := 0
  accept state := state = 5
  action
    | (0, top) => (1, false, fun i => (false, if i = 0 then top 2 else none))
    | (1, _) => (2, true, fun _ => (false, none))
    | (2, top) => (3, false, fun i => (false, if i = 0 then top 1 else none))
    | (3, _) => (4, true, fun _ => (false, none))
    | (4, top) => (if top 1 = some true then 5 else 6, false, fun _ => (false, none))
    | (state, _) => (state, false, fun _ => (false, none))

theorem verdict_twoQueries (O : List Bool → List Bool) (x : List Bool) :
    twoQueries.verdict 5 O x = .pure (decide ((O ((O x.head?.toList).head?.toList ++ x.head?.toList)).head? = some true)) := by
  let next (c : twoQueries.Config) := twoQueries.step c (O (c.2 0))
  have idle (k) (c : twoQueries.Config) (done : c.1 = (5 : Fin 7) ∨ c.1 = (6 : Fin 7)) : (next^[k] c).1 = c.1 := by
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      have stays : (next c).1 = c.1 := by obtain ⟨_, s⟩ := c; obtain rfl | rfl := done <;> rfl
      rw [Function.iterate_succ_apply, ih _ (stays ▸ done), stays]
  have last (ρ) : (next^[5] (twoQueries.init (x, ρ))).1 =
      if (O ((O x.head?.toList).head?.toList ++ x.head?.toList)).head? = some true then (5 : Fin 7) else (6 : Fin 7) := by
    conv_rhs => rw [← List.append_nil x.head?.toList]
    rfl
  refine (law_congr fun ρ => ?_).trans (Law.bind_const _ _)
  show twoQueries.accept (next^[x.length ^ 5 + 5] _).1 = _
  rw [Function.iterate_add_apply, idle _ _
    ((em _).imp (fun h => (last _).trans (ite_eq_left h)) fun h => (last _).trans (ite_eq_right h)), last]
  split_ifs with h <;> simp [h] <;> rfl

/-! ## The title, for machines and strings -/

/-- Finding collisions as a problem about strings: if `x` describes a compressing circuit, then `y` describes a collision. -/
def StringCollision (x y : List Bool) : Prop :=
  ∀ C : Circ, x = encode C → C.2.1 < C.1 → ∃ a, IsCollision C.2.2.run 2 a ∧ y = encode a

/-- A string that describes no compressing circuit is replaced by a fixed circuit. -/
theorem inPWPP_stringCollision : InPWPP StringCollision := by
  have fixed : {C : Circ // C.2.1 < C.1} := ⟨⟨1, 0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩, Nat.one_pos⟩
  let parse (x : List Bool) : {C : Circ // C.2.1 < C.1} := (ofPrefix _ x).getD fixed
  have read : Recognized (enc : List Bool → Tree) fun _ => {C : Circ // C.2.1 < C.1} := by polytime
  have hparse : PTime enc parse :=
    (show PolyTime fun o : Option {C : Circ // C.2.1 < C.1} => o.getD fixed by polytime).call (PTime.ofPrefix read .self)
  refine ⟨fun x => (parse x).1, fun p => encode p.2, PTime.polyTime hparse, by polytime,
    fun x n m C (eq : (parse x).1 = _) => ⟨(congrArg (fun C : Circ => C.2.1 < C.1) eq).mp (parse x).2, ?_⟩⟩
  rintro a collision D rfl compresses
  have back : parse (encode D) = ⟨D, compresses⟩ :=
    congrArg (Option.getD · fixed) (ofPrefix_encode (⟨D, compresses⟩ : {C : Circ // C.2.1 < C.1}))
  obtain rfl : D = ⟨n, m, C⟩ := (congrArg Subtype.val back).symm.trans eq
  exact ⟨a, collision, rfl⟩

/-- If one oracle machine decides an NP-hard language with every oracle that finds collisions, the hierarchy collapses. -/
theorem OracleMachine.collapse (M : OracleMachine) (T : ℕ) {L : Lang} (hard : HardFor NP L)
    (decides : ∀ O, (∀ x, StringCollision x (O x)) → Decides (M.verdict T O) (ofSet L) (1 / 3)) : Collapse :=
  let ⟨R, same, _⟩ := M.exists_reduction T
  (pwpp_barrier _ inPWPP_stringCollision _ (ofSet L) ⟨R, fun O hO => same O ▸ decides O hO⟩).2 (npHard_ofSet.2 hard)

/-! ## One family, for machines and strings

The machine may send any string to its oracle, and the codes of keys need not be recognizable. -/

section
variable {K : Type} [Coded K]

/-- Some polynomial-time map on all strings takes the code of each key to the circuit for that key. -/
theorem exists_circuit_of_string (H : Family K) : ∃ circuit : List Bool → Circ, PolyTime circuit ∧
    ∀ k, ∃ C, circuit (encode k) = ⟨H.inputs k, H.outputs k, C⟩ ∧ C.run = H.hash k := by
  obtain ⟨C, hC, run⟩ := H.exists_circuit
  obtain ⟨describe, total, describes⟩ := hC.polyTime.exists_total
  have fixed : Circ := ⟨0, 0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  have read : Recognized (enc : List Bool → Tree) fun _ => Circ := by polytime
  exact ⟨fun x => (ofPrefix _ (describe x)).getD fixed,
    ((show PolyTime fun o : Option Circ => o.getD fixed by polytime).call (PTime.ofPrefix read total.ptime)).polyTime,
    fun k => ⟨C k, by simp [describes k], run k⟩⟩

/-- Every family extends to one in which all strings are keys. -/
theorem exists_extension (H : Family K) : ∃ H' : Family (List Bool), ∀ k,
    (⟨_, _, H'.hash (encode k)⟩ : Σ n m, Str n → Str m) = ⟨_, _, H.hash k⟩ := by
  obtain ⟨circuit, hcircuit, describes⟩ := exists_circuit_of_string H
  have evaluate : PolyTime fun p : Σ C : Circ, Str C.1 => p.1.2.2.run p.2 := by polytime
  refine ⟨⟨fun x => (circuit x).1, fun x => (circuit x).2.1, fun x => (circuit x).2.2.run, by polytime,
    (evaluate.call (x := fun p : Σ x, Str (circuit x).1 => ⟨circuit p.1, p.2⟩) (by polytime)).polyTime⟩, fun k => ?_⟩
  obtain ⟨C, eq, run⟩ := describes k
  exact (congrArg (fun C : Circ => (⟨_, _, C.2.2.run⟩ : Σ n m, Str n → Str m)) eq).trans (by rw [run])

/-- The oracles on strings that answer the code of each key with a `c`-fold collision form a barrier. -/
theorem barrier_on_strings (H : HashFamily K) {c : K → ℕ} (hc : PolyTime c)
    (compresses : ∀ k, 2 ≤ c k ∧ c k * 2 ^ H.outputs k ≤ 2 ^ H.inputs k) :
    Barrier fun O : List Bool → List Bool => ∀ k, ∃ a, IsCollision (H.hash k) (c k) a ∧ O (encode k) = encode a := by
  obtain ⟨circuit, hcircuit, describes⟩ := exists_circuit_of_string H.toFamily
  obtain ⟨count, total, counts⟩ := hc.exists_total
  have read : Recognized (enc : List Bool → Tree) fun _ => ℕ := by polytime
  have hcount : PTime enc fun x => (ofPrefix ℕ (count x)).getD 0 :=
    (show PolyTime fun o : Option ℕ => o.getD 0 by polytime).call (PTime.ofPrefix read total.ptime)
  have solves : SamSolves fun x y : List Bool => ∀ k, x = encode k → ∃ a, IsCollision (H.hash k) (c k) a ∧ y = encode a := by
    refine samSolves_multicollision.of_reduction (fun x => (circuit x, (ofPrefix ℕ (count x)).getD 0)) (fun p => encode p.2)
      (hcircuit.ptime.pair hcount).polyTime (by polytime) ?_
    rintro _ a found k rfl
    obtain ⟨C, eq, run⟩ := describes k
    rw [eq, counts k, ofPrefix_encode, Option.getD_some] at found
    exact ⟨a, run ▸ (ite_eq_left (compresses k)).mp found, rfl⟩
  exact (solves.imitable.mono fun O hO k => hO _ k rfl).barrier

/-- If one oracle machine decides an NP-hard language with every oracle that breaks one hash family, the hierarchy
collapses. -/
theorem OracleMachine.collapse_of_family (H : HashFamily K) (M : OracleMachine) (T : ℕ) {L : Lang} (hard : HardFor NP L)
    (decides : ∀ O, (∀ k, ∃ a, IsCollision (H.hash k) 2 a ∧ O (encode k) = encode a) →
      Decides (M.verdict T O) (ofSet L) (1 / 3)) : Collapse :=
  let ⟨R, same, _⟩ := M.exists_reduction T
  (barrier_on_strings H (c := fun _ => 2) (by polytime)
    (fun k => ⟨le_rfl, (pow_succ' 2 _).ge.trans (Nat.pow_le_pow_right Nat.two_pos (H.compresses k))⟩)
    _ (ofSet L) ⟨R, fun O hO => same O ▸ decides O hO⟩).2 (npHard_ofSet.2 hard)

end

/-! ## Theorem 1.2, for machines and strings -/

/-- If one oracle machine decides a promise problem with every oracle that answers as Sam does to the strings that describe
queries, the problem is in AM ∩ coAM. -/
theorem OracleMachine.inAMAndCoAM (M : OracleMachine) (T : ℕ) {L : PromiseProblem (List Bool)} {δ : ℝ} (bounded : δ < 1 / 2)
    (decides : ∀ O, (∀ q : Query, O (encode q) = (Sam q).map encode) → Decides (M.verdictFresh T O) L δ) :
    InAMAndCoAM L := by
  have fixed : Query := ⟨0, 0, 0, Fin.elim0⟩
  let parse (x : List Bool) : Query := (ofPrefix _ x).getD fixed
  have read : Recognized (enc : List Bool → Tree) fun _ => Query := by polytime
  have hparse : PTime enc parse :=
    (show PolyTime fun o : Option Query => o.getD fixed by polytime).call (PTime.ofPrefix read .self)
  have drawable : Drawable enc fun x => (Sam (parse x)).map encode :=
    (drawable_sam hparse).map (f := fun _ a => encode a) (by polytime)
  obtain ⟨R, -, same⟩ := M.exists_reduction T
  refine Decides.inAMAndCoAM (same _ ▸ decides _ fun q => ?_) bounded (R.provableBelow_of_drawable drawable (by ptime))
  simp [parse]

end CollisionNP.Sanity
