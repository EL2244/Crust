import RangeAvoidance.Oracles.Consistent
import RangeAvoidance.Oracles.Questions
import RangeAvoidance.Oracles.Padding
import Shared.Complexity.Classes.Oracle

/-!
# From procedures to machines

The statements speak of oracle algorithms and of promise problems, and the proof speaks of `Finds`. All the questions of
a procedure belong to one promise problem: an instance is the input together with the answers so far, from which Arthur
works out for himself what he is being asked.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- A computed number has a computed bound that serves for all short lists. -/
theorem exists_bound_on_lists {α : Type} {e : α → Tree} {r : α → ℕ} (m : α → List Bool → ℕ)
    (hm : PTime (ext e fun _ => List Bool) fun p => m p.1 p.2) (hr : PTime e r) :
    ∃ b : α → ℕ, PTime e b ∧ ∀ a l, l.length ≤ r a → m a l ≤ b a := by
  obtain ⟨k, hk, small⟩ := SmallIf.length_le hr.pbound (Bounded.const Bool)
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := m) hm.pbound hk
  obtain ⟨b', hb', le'⟩ := hb.exists_ptime
  exact ⟨b', hb', fun a l short => (le a l (small a l short)).trans (le' a)⟩

/-! ## Algorithms whose questions have the answer yes or no -/

section
variable {X Q Y : Type}

theorem dialogue_answers (M : OracleAlgorithm X Q Bool Y) (O : Q → Bool) (x : X) {ok : List Bool → Bool → Prop}
    (h : ∀ l, ok l (O (M.query x l))) : ∀ n, Dialogue ok (M.answers O x n)
  | 0 => fun _ hk => absurd hk (Nat.not_lt_zero _)
  | n + 1 => fun k hk => by
    simp only [OracleAlgorithm.answers]
    rw [M.length_answers] at hk
    have len := M.length_answers O x n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
      exact dialogue_answers M O x h n k _
    · rw [List.take_left' len, List.getElem_append_right len.le, List.getElem_singleton]
      exact h _

variable [Coded X] [Coded Q] [Coded Y]

/-- With answers of one bit, the questions are short of themselves. -/
theorem isPolyTime_of_ptime {M : OracleAlgorithm X Q Bool Y} (rounds : PTime enc M.rounds)
    (query : PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => M.query p.1 p.2)
    (output : PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => M.output p.1 p.2) : M.IsPolyTime := by
  obtain ⟨b, hb, le⟩ := exists_bound_on_lists (fun x l => codeLength (M.query x l)) query.codeLength rounds
  obtain ⟨c, hc⟩ := hb.pbound
  exact ⟨rounds.polyTime, (query.pull (fun p : X × List Bool => ⟨p.1, p.2⟩) .self).polyTime,
    (output.pull (fun p : X × List Bool => ⟨p.1, p.2⟩) .self).polyTime,
    c, fun x l lt => codeLength_eq x ▸ (le x l lt.le).trans (hc x)⟩

theorem ptime_query {M : OracleAlgorithm X Q Bool Y} (h : M.IsPolyTime) :
    PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => M.query p.1 p.2 :=
  h.query.ptime.pull (fun p : Σ _ : X, List Bool => (p.1, p.2)) .self

theorem ptime_output {M : OracleAlgorithm X Q Bool Y} (h : M.IsPolyTime) :
    PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => M.output p.1 p.2 :=
  h.output.ptime.pull (fun p : Σ _ : X, List Bool => (p.1, p.2)) .self

/-- An oracle algorithm is a procedure. -/
theorem computes_run [Nonempty Q] {Ω : Type} {M : OracleAlgorithm X Q Bool Y} (h : M.IsPolyTime) (O : Ω → Q → Bool) :
    Computes enc (.oracle O) fun x ω => M.run (O ω) x := by
  have rounds := h.rounds.ptime
  refine ⟨M.rounds, fun x l ω b => b = O ω (M.query x l), fun x l => M.output x (l.take (M.rounds x)), rounds,
    ⟨_, ptime_query h, fun _ _ => rfl⟩,
    (ptime_output h).substAlong (f := M.output) Sigma.fst ptree_ext (by ptime), fun x ω l long d => congrArg _ ?_⟩
  generalize M.rounds x = n at long
  induction n with
  | zero => rfl
  | succ n ih => rw [List.take_succ_eq_append_getElem long, d n long, ih (by omega)]; rfl

end

/-! ## Arthur with an oracle -/

/-- Questions to the language `A`. -/
abbrev Questions.to (A : Lang) : Questions Unit := .oracle fun _ => A.boolIndicator

variable {α : Type} {e : α → Tree} {A : Lang}

/-- A procedure with an oracle takes polynomial time with that oracle, in the sense of the shared library. -/
theorem Computes.oTime {f : α → Unit → Bool} (h : Computes e (.to A) f) : OTime e (fun a => f a ()) fun _ => A.boolIndicator := by
  obtain ⟨r, ok, out, hr, ⟨q, hq, asked⟩, hout, right⟩ := h
  let M : OracleAlgorithm α (List Bool) Bool Bool := ⟨r, fun a l => q ⟨a, l⟩, out⟩
  obtain ⟨b, hb, le⟩ := SmallIf.length_le hr.pbound (Bounded.const Bool)
  have answers : OTime e (fun a => M.answers A.boolIndicator a (r a)) fun _ => A.boolIndicator :=
    .recurrence_of_small (σ := M.answers A.boolIndicator) (fun a _ l => l ++ [A.boolIndicator (q ⟨a, l⟩)])
      (fun _ _ _ => rfl) hr .nil
      ((OTime.ask (hq.pull (fun p : Σ _ : Σ _ : α, ℕ, List Bool => ⟨p.1.1, p.2⟩) (by ptree))).apply fun p c => p.2 ++ [c])
      hb fun a i hi => le a _ ((M.length_answers ..).trans_le hi)
  exact (answers.apply out hout).congr fun a =>
    (right a () _ (M.length_answers ..).ge (dialogue_answers M _ a (fun l => asked ⟨a, l⟩ ()) _)).symm

/-- And conversely. -/
theorem computes_of_oTime {f : α → Bool} (h : OTime e f fun _ => A.boolIndicator) : Computes e (.to A) fun a _ => f a :=
  let ⟨_, hM, run⟩ := OTime.exists_algorithm (x := e) h
  ((computes_run hM _).pull e .self).mono fun a _ _ eq => eq.trans (run a)

/-- A family of Merlin–Arthur questions is one problem of `prMA ^ A`, whose instances are the codes of the parameters. -/
theorem exists_problem {ok : α → Unit → Bool → Prop} (h : (Questions.to A).merlin.Askable e ok) :
    ∃ Q ∈ prMAWith A, ∀ O, Q.SolvedBy O → ∀ a, ok a () (O (e a).word) := by
  obtain ⟨n, m, V, hn, hm, hV, right⟩ := h
  obtain ⟨c, room⟩ := (hn.addNat hm).pbound.le_poly_of_size_le (m := fun a => codeLength (e a).word) 1 fun a => by
    have := length_lt_size_enc (e a).word
    rw [Tree.length_word] at this
    rw [codeLength_eq]
    omega
  let code (p : α × List Bool × List Bool) : Tree := enc ((e p.1).word, p.2)
  have base : PTree code fun p => e p.1 := .of_word (PTree.self (e := code)).fst
  have args : PTime code fun p => (List.ofFn (ofBits (n p.1) p.2.1), List.ofFn (ofBits (m p.1) p.2.2)) := by
    have : PTime code fun p => p.2 := (PTree.self (e := code)).snd
    have := hn.pull Prod.fst base
    have := hm.pull Prod.fst base
    ptime
  have arthur : OTime code (fun p => V p.1 () (List.ofFn (ofBits (n p.1) p.2.1)) (List.ofFn (ofBits (m p.1) p.2.2)))
      fun _ => A.boolIndicator := (Computes.oTime hV).pull (e' := code)
    (fun p => ⟨p.1, List.ofFn (ofBits (n p.1) p.2.1), List.ofFn (ofBits (m p.1) p.2.2)⟩) (base.node args)
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := fun p : α × List Bool × List Bool => ((e p.1).word, p.2)) arthur
  let accept (x w : List Bool) := coinProb (poly c (codeLength x)) fun r => M.run A.boolIndicator (x, w, r) = true
  have same (a w) : accept (e a).word w =
      (unif (Str (m a))).pr fun r => V a () (List.ofFn (ofBits (n a) w)) (List.ofFn r) = true := by
    have run (r) : M.run A.boolIndicator ((e a).word, w, r) = V a () (List.ofFn (ofBits (n a) w)) (List.ofFn (ofBits (m a) r)) :=
      run (a, w, r)
    simp only [accept, run]
    exact coinProb_ofBits ((Nat.le_add_left _ _).trans (room a)) fun r => V a () (List.ofFn (ofBits (n a) w)) (List.ofFn r) = true
  refine ⟨⟨{x | ∃ w, w.length ≤ poly c (codeLength x) ∧ 2 / 3 ≤ accept x w}, {x | ∀ w, accept x w ≤ 1 / 3},
    fun x ⟨w, _, hw⟩ no => by have := no w; linarith⟩, ⟨{t | M.run A.boolIndicator t = true}, c, ?_, fun _ h => h, fun _ h => h⟩,
    fun O ⟨yes, no⟩ a => right a () _ ?_⟩
  · change PolyTimeWith A.boolIndicator (Set.boolIndicator _)
    rw [boolIndicator_setOf]
    exact (hM.oTime .self).polyTimeWith
  · cases answer : O (e a).word
    · refine fun τ => not_le.1 fun le => ?_
      have := yes (e a).word ⟨toBits τ, (length_toBits τ).trans_le ((Nat.le_add_right _ _).trans (room a)),
        by rwa [same, ofBits_toBits]⟩
      simp [answer] at this
    · by_contra none
      have := no (e a).word fun w => same a w ▸ not_lt.1 fun lt => none ⟨_, lt⟩
      simp [answer] at this

/-- The empty oracle is no help. -/
theorem ptime_of_oTime_empty {f : α → Bool} (h : OTime e f fun _ => (∅ : Lang).boolIndicator) : PTime e f := by
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := e) h
  have answers (x n) : M.answers (∅ : Lang).boolIndicator x n = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [OracleAlgorithm.answers, ih, List.replicate_succ', boolIndicator_eq_false.2 id]
  have rounds := hM.rounds.ptime
  have : PTime enc fun x => M.output x (List.replicate (M.rounds x) false) :=
    (ptime_output hM).subst (f := M.output) (by ptime)
  exact (this.pull e .self).congr fun a => by rw [← run, OracleAlgorithm.run, answers]

/-- Relative to the empty oracle, nothing changes. -/
theorem prMAWith_empty : prMAWith ∅ = prMA := by
  have same (V : Set (List Bool × List Bool × List Bool)) : CookReduces V (∅ : Lang) ↔ PolyDecidable V :=
    ⟨fun h => (ptime_of_oTime_empty (PolyTimeWith.oTime h)).polyTime, fun h => (PolyTime.ptime h).oTime.polyTimeWith⟩
  exact Set.ext fun Q => exists_congr fun V => exists_congr fun c => and_congr_left' (same V)

/-! ## The machine of a procedure -/

variable {X Y : Type} [Coded X] [Coded Y]

/-- A procedure that asks Merlin–Arthur questions is a machine with loose access to one problem. It asks the same number
of questions. -/
theorem exists_machine {rounds : X → ℕ} {ok : X → List Bool → Unit → Bool → Prop} {out : X → List Bool → Y}
    (hr : PTime enc rounds) (hok : (Questions.to A).merlin.Askable (ext (enc : X → Tree) fun _ => List Bool) fun p => ok p.1 p.2)
    (hout : PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => out p.1 p.2) :
    ∃ Q ∈ prMAWith A, ∃ M : OracleAlgorithm X (List Bool) Bool Y, M.IsPolyTime ∧ M.rounds = rounds ∧
      ∀ O, Q.SolvedBy O → ∀ x, ∃ l, l.length = rounds x ∧ Dialogue (ok x · ()) l ∧ M.run O x = out x l := by
  obtain ⟨Q, hQ, right⟩ := exists_problem hok
  let M : OracleAlgorithm X (List Bool) Bool Y := ⟨rounds, fun x l => encode (x, l), out⟩
  exact ⟨Q, hQ, M, isPolyTime_of_ptime hr (PTime.encode (f := fun p : Σ _ : X, List Bool => (p.1, p.2)) PTree.self) hout, rfl,
    fun O hO x => ⟨_, M.length_answers .., dialogue_answers M O x (fun l => right O hO ⟨x, l⟩) _, rfl⟩⟩

/-- What is computed with Merlin–Arthur questions is in `FP ^ prMA`, relative to `A`. -/
theorem Computes.inFP {f : X → Y} (h : Computes enc (Questions.to A).merlin fun x _ => f x) : InFP (prMAWith A) f := by
  obtain ⟨r, ok, out, hr, hok, hout, right⟩ := h
  obtain ⟨Q, hQ, M, hM, -, run⟩ := exists_machine hr hok hout
  refine ⟨Q, hQ, M, hM, fun O hO => funext fun x => ?_⟩
  obtain ⟨l, len, d, eq⟩ := run O hO x
  exact eq.trans (right x () l len.ge d)

end RangeAvoidance
