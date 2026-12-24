import OneWayHelp.Separation.Padding
import OneWayHelp.Machines.Oracles
import Shared.Complexity.Machines.Universal

/-!
# A universal oracle machine

`simulate O w k x` runs the program with the number `w` on the input `x`, with the oracle `O`, and with the limit `k` on
its memory, its queries and its time between two queries. It takes time polynomial in `k`, whatever the program is.
-/

noncomputable section
namespace OneWayHelp.Simulator
open Complexity Cryptography

variable {Q : Type} [Coded Q]

/-- The memory holds the input and the answers so far. -/
def load {k : ℕ} (s : Str k) : Tree × List Tree := unpadCode (.nil, []) s

variable (Q) in
/-- The next query, or the output. -/
def think (w k : ℕ) (c : Tree × List Tree) : Q ⊕ Tree :=
  (((TuringMachine.ofString ((List.range k).map fun i => w.testBit i)).result (encode c) k).bind
    fun out => ofPrefix (Q ⊕ Tree) out).getD (.inr .nil)

/-- One more answer is stored. -/
def store {k : ℕ} (s : Str k) (answer : Tree) : Str k := padCode k ((load s).1, (load s).2 ++ [answer])

def advance (O : Q → Tree) (w k : ℕ) (s : Str k) : Str k :=
  Sum.elim (fun q => store s (O q)) (fun _ => s) (think Q w k (load s))

def simulate (O : Q → Tree) (w k : ℕ) (x : Tree) : Tree :=
  (think Q w k (load ((advance O w k)^[k] (padCode k (x, ([] : List Tree)))))).getRight?.getD .nil

/-! ## Running time -/

section
variable {α Q' A' : Type} [Coded Q'] [Coded A'] {e : α → Tree} {O' : α → Q' → A'} {w k : α → ℕ}

theorem ptime_think {c : α → Tree × List Tree} (hQ : Recognized (enc : Unit → Tree) fun _ => Q) (hw : PTime e w)
    (hk : PTime e k) (hc : PTime e c) : PTime e fun a => think Q (w a) (k a) (c a) :=
  ((TuringMachine.ptime_ofString_result (by polytime) hc.encode hk).optionBind (f := fun _ => ofPrefix (Q ⊕ Tree))
    (PTime.ofPrefix ((hQ.pull (fun _ => ()) (.const _)).sum .tree) .var)).optionGetD (.const _)

@[polytime] theorem ptime_load {s : ∀ a, Str (k a)} (hk : PTime e k) (hs : PTime e s) :
    PTime e fun a => load (s a) :=
  ptime_unpadCode (Recognized.tree.prod (.list .tree)) hk (.const _) hs

theorem ptime_store {s : ∀ a, Str (k a)} {answer : α → Tree} (hk : PTime e k) (hs : PTime e s) (h : PTime e answer) :
    PTime e fun a => store (s a) (answer a) :=
  have memory := ptime_load hk hs
  ptime_padCode (y := fun a => ((load (s a)).1, (load (s a)).2 ++ [answer a])) hk
    (memory.fst.pair (memory.snd.append (h.cons .nil)))

variable {O : α → Q → Tree} (hQ : Recognized (enc : Unit → Tree) fun _ => Q)
  (hO : OTime (ext e fun _ => Q) (fun p => O p.1 p.2) fun p => O' p.1) (hw : PTime e w) (hk : PTime e k)
include hQ hO hw hk

theorem oTime_advance :
    OTime (ext e fun a => Str (k a)) (fun p => advance (O p.1) (w p.1) (k p.1) p.2) fun p => O' p.1 := by
  have next : PTime (ext e fun a => Str (k a)) fun p => think Q (w p.1) (k p.1) (load p.2) :=
    ptime_think hQ hw.weaken hk.weaken (ptime_load hk.weaken .var)
  unfold advance
  oracletime [ptime_store]

theorem oTime_simulate {x : α → Tree} (hx : PTime e x) : OTime e (fun a => simulate (O a) (w a) (k a) (x a)) O' := by
  have next : PTime (ext e fun a => Str (k a)) fun p => think Q (w p.1) (k p.1) (load p.2) :=
    ptime_think hQ hw.weaken hk.weaken (ptime_load hk.weaken .var)
  have start : PTime e fun a => padCode (k a) (x a, ([] : List Tree)) := by polytime
  have final :=
    OTime.iterate (f := fun a => advance (O a) (w a) (k a)) (by polytime) (oTime_advance hQ hO hw hk) hk start
  unfold simulate
  exact final.apply (fun a s => (think Q (w a) (k a) (load s)).getRight?.getD .nil)
    (next.getRight?.optionGetD (.const Complexity.Tree.nil))

end

/-! ## Every machine is simulated -/

/-- Every Turing machine has a number. -/
theorem exists_number (T : TuringMachine) :
    ∃ w k₀ : ℕ, ∀ k ≥ k₀, TuringMachine.ofString ((List.range k).map fun i => w.testBit i) = T := by
  obtain ⟨d, describes⟩ := T.exists_description
  obtain ⟨w, digits⟩ : ∃ w : ℕ, ∀ i (h : i < d.length), w.testBit i = d[i] :=
    ⟨(BitVec.ofBoolListLE d).toNat, fun i h => by
      simp [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, h, -BitVec.getLsbD_eq_getElem]⟩
  refine ⟨w, d.length, fun k long => ?_⟩
  have begins : ((List.range k).map fun i => w.testBit i).take d.length = d :=
    List.ext_getElem (by simpa using long) fun i _ h => by simpa using digits i h
  rw [← List.take_append_drop d.length ((List.range k).map _), begins, describes]

variable {Ω X Y : Type} [Oracle Ω] [Coded X] [Coded Y]

/-- The memory of a polynomial-time machine has polynomial size. -/
theorem exists_memory (hΩ : ShortAnswers Ω fun r => r) {M : OracleAlgorithm X (Query Ω) (Answer Ω) Y}
    (hM : M.IsPolyTime) :
    ∃ m, PBound enc m ∧ ∀ (O : Ω) x, ∀ i ≤ M.rounds x, (enc (x, M.answers (ask O) x i)).size ≤ m x := by
  obtain ⟨c, queries⟩ := hM.short
  obtain ⟨d, answers⟩ := hΩ.short
  have each (O : Ω) (x : X) (i : ℕ) (hi : i ≤ M.rounds x) :
      ∀ r ∈ M.answers (ask O) x i, (enc r).size ≤ (((enc x).size + 1) ^ c + 1) ^ d := by
    induction i with
    | zero => nofun
    | succ i ih =>
      refine List.forall_mem_append.2 ⟨ih (by omega), List.forall_mem_singleton.2 <|
        (answers (O, _)).trans (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) d)⟩
      simpa only [codeLength_eq] using queries x _ ((M.length_answers (ask O) x i).trans_lt hi)
  refine ⟨_, (PBound.size.add ((hM.rounds.ptime.pbound.mul
    (((((PBound.size.add (.const 1)).pow c).add (.const 1)).pow d).add (.const 1))).add (.const 1))).add (.const 1),
    fun O x i hi => Nat.succ_le_succ (Nat.add_le_add_left ?_ _)⟩
  exact (size_enc_list_le (each O x i hi)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ ((M.length_answers (ask O) x i).trans_le hi)))

/-- **Universality.** A polynomial-time oracle machine has a number, under which it is simulated faithfully as soon as
the limit exceeds some polynomial. -/
theorem exists_program (hΩ : ShortAnswers Ω fun r => r) {f : Ω → X → Y}
    (hf : OTime (fun p : Ω × X => enc p.2) (fun p => f p.1 p.2) fun p => ask p.1) :
    ∃ (w : ℕ) (b : X → ℕ), PBound enc b ∧
      ∀ O x k, b x ≤ k → simulate (fun q => enc (ask O q)) w k (enc x) = enc (f O x) := by
  obtain ⟨M, hM, runs⟩ := hΩ.exists_algorithm (f := fun O x => enc (f O x)) .nil .tree hf
  obtain ⟨m, hm, small⟩ := exists_memory hΩ hM
  let next (p : X × List (Answer Ω)) : Query Ω ⊕ Tree :=
    if p.2.length < M.rounds p.1 then .inl (M.query p.1 p.2) else .inr (M.output p.1 p.2)
  have rounds : PTime (enc : X × List (Answer Ω) → Tree) fun p => M.rounds p.1 := hM.rounds.call PTime.self.fst
  obtain ⟨T, c, computes⟩ : PolyTime next := (PTime.ite (by polytime) hM.query.ptime.inl hM.output.ptime.inr).polyTime
  obtain ⟨w, k₀, number⟩ := exists_number T
  refine ⟨w, fun x => k₀ + m x + (m x + 1) ^ c + M.rounds x,
    (((PBound.const k₀).add hm).add ((hm.add (.const 1)).pow c)).add hM.rounds.ptime.pbound, fun O x k large => ?_⟩
  dsimp only at large
  -- The memory after `i` answers.
  let contents (i : ℕ) : Tree × List Tree := (enc x, (M.answers (ask O) x i).map enc)
  have code (i : ℕ) : enc (contents i) = enc (x, M.answers (ask O) x i) :=
    congrArg (fun l => Complexity.Tree.node (enc x) (.ofList l)) (List.map_id _)
  have loads (i : ℕ) (hi : i ≤ M.rounds x) : load (padCode k (contents i)) = contents i :=
    unpadCode_padCode _ (by have := small O x i hi; rw [code]; omega)
  have thinks (i : ℕ) (hi : i ≤ M.rounds x) : think (Query Ω) w k (contents i) = next (x, M.answers (ask O) x i) := by
    have time : (codeLength (x, M.answers (ask O) x i) + 1) ^ c ≤ k :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ ((codeLength_eq _).trans_le (small O x i hi))) c).trans
        (by rw [Nat.succ_eq_add_one]; omega)
    rw [think, number k (by omega), encode, code, ← encode, TuringMachine.result_eq_some.2 ((computes _).mono time),
      Option.bind_some, ofPrefix_encode, Option.getD_some]
  have steps (i : ℕ) : (advance (fun q => enc (ask O q)) w k)^[i] (padCode k (contents 0)) =
      padCode k (contents (min i (M.rounds x))) := by
    induction i with
    | zero => rw [Nat.zero_min]; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, advance, loads _ (min_le_right ..), thinks _ (min_le_right ..)]
      simp only [next, M.length_answers]
      rcases lt_or_ge i (M.rounds x) with more | done
      · rw [min_eq_left more.le, min_eq_left more, ite_eq_left more, Sum.elim_inl, store, loads i more.le]
        simp [contents, OracleAlgorithm.answers]
      · rw [min_eq_right done, min_eq_right (Nat.le_succ_of_le done), ite_eq_right (lt_irrefl _), Sum.elim_inr]
  refine (congrArg (fun s => (think (Query Ω) w k (load s)).getRight?.getD .nil) (steps k)).trans ?_
  simp only [min_eq_right (show M.rounds x ≤ k by omega), loads _ le_rfl, thinks _ le_rfl, next, M.length_answers,
    lt_irrefl, ite_false]
  exact congrFun (runs O) x

end OneWayHelp.Simulator
