import OneWayActions.Machines.Circuits
import OneWayActions.Models.Assembly

/-!
# The circuits are as strong as they should be

Hardness against our circuits implies hardness against the paper's, which have coins and pay for each wire of an oracle gate.
Circuits of polynomial size can do whatever a polynomial-time machine with the oracle does. So our notions of hardness fail
for a problem that such a machine solves, and the eavesdropper can be made a circuit, as she is in Theorem 5.1(b).
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {O : Oracle} {α : Type}

namespace Oracle

/-! ## The paper's circuits -/

/-- Let every gate cost at least 1, and an oracle gate at least its number of wires. Then a circuit of total cost `S` has size
`S` in our sense. -/
theorem hasCircuit_of_cost {ι κ : Type} {S : ℝ} (C : Circuit ι κ) (cost : Fin C.size → ℕ) (pos : ∀ j, 1 ≤ cost j)
    (gates : ∀ j, (C.gate j).arity ≤ 2 ∨ (C.gate j).arity ≤ cost j ∧ ∀ x, (C.gate j).fn x = O (List.ofFn x))
    (total : (∑ j, cost j : ℕ) ≤ S) : O.HasCircuit S C.eval := by
  have floor : ∑ j, cost j ≤ ⌊S⌋₊ := Nat.le_floor total
  have each (j : Fin C.size) : cost j ≤ ⌊S⌋₊ := (Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans floor
  have size : C.size ≤ ∑ j, cost j := by simpa using Finset.univ.card_nsmul_le_sum cost 1 fun j _ => pos j
  exact ⟨C, fun j => (gates j).imp_right (And.imp_left (each j).trans'), size.trans floor, rfl⟩

section Coins
variable {X Y R : Type} [Bits X] [Bits Y] {S : ℝ} {μ ν : Law X}

/-- Some of the inputs can be wired in as constants. -/
theorem HasCircuit.fix {ι κ : Type} {A : (ι ⊕ R → Bool) → κ → Bool} (small : O.HasCircuit S A) (r : R → Bool) :
    O.HasCircuit S fun x => A (Sum.elim x r) :=
  (MapInSize.subst small (Sum.map id r)).congr fun _ k => congrArg (A · k) (funext fun i => by cases i <;> rfl)

/-- Coins do not help to solve a problem. -/
theorem HardToSolve.with_coins {solves : X → Y → Prop} (hard : O.HardToSolve S μ solves) (coins : Law (R → Bool))
    {A : (Idx X ⊕ R → Bool) → Idx Y → Bool} (small : O.HasCircuit S A) :
    (coins.ex fun r => μ.pr fun x => ∃ y, A (Sum.elim (bitsOf x) r) = bitsOf y ∧ solves x y) ≤ 1 / S :=
  coins.ex_le_const fun r => hard _ (small.fix r)

/-- Nor do they help to tell two laws apart. -/
theorem HardToDistinguish.with_coins (hard : O.HardToDistinguish S μ ν) (coins : Law (R → Bool))
    {D : (Idx X ⊕ R → Bool) → Unit → Bool} (small : O.HasCircuit S D) :
    |(coins.ex fun r => μ.pr fun x => D (Sum.elim (bitsOf x) r) ()) -
      coins.ex fun r => ν.pr fun x => D (Sum.elim (bitsOf x) r) ()| ≤ 1 / S := by
  have each (r : R → Bool) := abs_le.1 (hard _ (small.fix r))
  rw [← Law.ex_sub, abs_le]
  exact ⟨coins.const_le_ex fun r => (each r).1, coins.ex_le_const fun r => (each r).2⟩

end Coins

/-! ## Machines as circuits -/

variable [Coded α] {k m : α → ℕ}

/-- **Machines give circuits** of polynomial size. -/
theorem Efficient.hasCircuit {f : ∀ a, Str (k a) → Str (m a)} (h : O.Efficient f) (hk : PolyTime k) :
    ∃ c : ℕ, ∀ a, ∀ S ≥ (codeLength a + 1 : ℝ) ^ c, ∃ A, O.HasCircuit S A ∧ ∀ x, A (bitsOf x) = bitsOf (f a x) := by
  replace hk := hk.ptime
  have input : PTime (ext enc fun _ : α => List Bool) fun p => strOfList (k p.1) p.2 := by ptime
  have onLists := (h.call PTime.self.weaken input.oTime).apply (γ := fun _ => List Bool) fun _ y => listOfStr y
  obtain ⟨size, ⟨c, small⟩, circuits⟩ :=
    (unrolls_of_oTime (fun a l => listOfStr (f a (strOfList _ l))) hk onLists).hasCircuit
  refine ⟨c, fun a S large => ?_⟩
  obtain ⟨A, hA, computes⟩ := circuits a S (le_trans (by rw [codeLength_eq]; exact_mod_cast small a) large)
  refine ⟨_, (MapInSize.rename hA fun i => ⟨i, ()⟩).reindex fun j : Idx (Str (m a)) => j.1.val, fun x => funext fun j => ?_⟩
  refine (computes (fun i => F2.toBool (x i)) j.1 (by simp)).trans ((List.getElem_ofFn _).trans ?_)
  exact congrArg (fun x => F2.toBool (f a x j.1)) (strOfList_listOfStr x)

/-- A problem that a machine solves is not hard. -/
theorem Efficient.not_hardToSolve {f : ∀ a, Str (k a) → Str (m a)} (h : O.Efficient f) (hk : PolyTime k) :
    ∃ c : ℕ, ∀ a, ∀ S > (codeLength a + 1 : ℝ) ^ c, ∀ (μ : Law (Str (k a))) (solves : Str (k a) → Str (m a) → Prop),
      (∀ x ∈ μ.support, solves x (f a x)) → ¬O.HardToSolve S μ solves := by
  obtain ⟨c, circuits⟩ := h.hasCircuit hk
  refine ⟨c, fun a S large μ solves right hard => ?_⟩
  obtain ⟨A, hA, computes⟩ := circuits a S large.le
  have one : 1 < S := (one_le_pow₀ (by simp)).trans_lt large
  have rarely := hard A hA
  rw [Law.pr_eq_one_iff.2 fun x mem => ⟨_, computes x, right x mem⟩, le_div_iff₀ (by linarith)] at rarely
  linarith

/-- Two laws that a machine tells apart are not hard to distinguish. -/
theorem Efficient.not_hardToDistinguish {f : ∀ a, Str (k a) → Str 1} (h : O.Efficient f) (hk : PolyTime k) :
    ∃ c : ℕ, ∀ a, ∀ S > (codeLength a + 1 : ℝ) ^ c, ∀ μ ν : Law (Str (k a)),
      (∀ x ∈ μ.support, f a x 0 = 1) → (∀ x ∈ ν.support, f a x 0 ≠ 1) → ¬O.HardToDistinguish S μ ν := by
  obtain ⟨c, circuits⟩ := h.hasCircuit hk
  refine ⟨c, fun a S large μ ν accepts rejects hard => ?_⟩
  obtain ⟨A, hA, computes⟩ := circuits a S large.le
  have one : 1 < S := (one_le_pow₀ (by simp)).trans_lt large
  have output (x : Str (k a)) : A (bitsOf x) ⟨0, ()⟩ = true ↔ f a x 0 = 1 := computes x ▸ decide_eq_true_iff
  have close := hard _ (MapInSize.reindex hA fun _ => ⟨0, ()⟩)
  simp only [output] at close
  rw [Law.pr_eq_one_iff.2 accepts, Law.pr_eq_zero_iff.2 rejects, sub_zero, abs_one, le_div_iff₀ (by linarith)] at close
  linarith

end Oracle

/-! ## The eavesdropper as a circuit -/

/-- All the transcripts of a protocol have the same length. -/
theorem CircuitProtocol.exists_length (P : CircuitProtocol) (O : Oracle) :
    ∃ l ≤ P.length, ∀ r ∈ (P.run O).support, r.transcript.length = l := by
  suffices ∃ l ≤ P.length, ∀ r₀, ∀ r ∈ (P.runFrom O r₀).support, r.transcript.length = r₀.transcript.length + l from
    this.imp fun l h => ⟨h.1, fun r mem => (h.2 _ r mem).trans (Nat.zero_add l)⟩
  induction P with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons s P ih =>
    obtain ⟨l, le, length⟩ := ih
    obtain ⟨p, s⟩ := s
    obtain ⟨d, one, step⟩ : ∃ d ≤ 1, ∀ r₀ : Run,
        ∀ r ∈ (r₀.step p O s).support, r.transcript.length = r₀.transcript.length + d := by
      cases s with
      | coin =>
        refine ⟨0, zero_le_one, fun r₀ r mem => ?_⟩
        obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 mem
        rfl
      | send i => exact ⟨1, le_rfl, by simp [Run.step]⟩
      | _ => exact ⟨0, zero_le_one, by simp [Run.step, Run.push]⟩
    refine ⟨d + l, by rw [List.length_cons]; omega, fun r₀ r mem => ?_⟩
    obtain ⟨r₁, first, rest⟩ := Law.mem_support_bind.1 mem
    rw [length r₁ r rest, step r₀ r₁ first, Nat.add_assoc]

/-- **Theorem 5.1(b).** Wire the protocol and the best coins into the universal eavesdropper. The result is a circuit whose
size is polynomial in the length of the protocol's description. -/
theorem Oracle.BreaksEveryProtocol.exists_circuit (breaks : O.BreaksEveryProtocol) :
    ∃ c : ℕ, ∀ P : CircuitProtocol, 0.98 ≤ (P.run O).pr (fun r => r.key alice = r.key bob) →
      ∃ D : (ℕ → Bool) → Unit → Bool, O.HasCircuit ((codeLength P + 1) ^ c) D ∧
        0.6 < (P.run O).pr fun r => D (r.transcript.getD · false) () = r.key bob := by
  obtain ⟨eve, draws, wins⟩ := breaks
  choose l short length using fun P : CircuitProtocol => P.exists_length O
  -- The length of the transcript is advice, and so are the coins.
  let e (P : CircuitProtocol) : Tree := enc (P, l P)
  have hl : PTime e l := PTree.self.snd
  obtain ⟨r, guess, hr, hguess, same⟩ := OSample.exists_common_coins (e := e)
    (f := fun P (t : Str (l P)) => eve (P, listOfStr t))
    (draws.call (.pair PTree.self.fst.fst (ptime_listOfStr .var))) (by ptime)
  choose coins best using fun P : CircuitProtocol => (unif (Str (r P))).exists_ex_le fun ρ =>
    (P.run O).pr fun run => guess P (strOfList _ run.transcript, ρ) = run.key bob
  let e' (P : CircuitProtocol) : Tree := enc (e P, coins P)
  have hl' : PTime e' l := PTree.self.fst.snd
  have withAdvice := (hguess.pull (e' := ext e' fun _ => List Bool) (fun p => ⟨p.1, strOfList _ p.2, coins p.1⟩)
    (PTree.self.fst.fst.node (PTree.node (ptime_strOfList hl'.weaken .var) PTree.self.fst.snd))).apply
      (γ := fun _ => List Bool) fun _ b => [b]
  obtain ⟨size, small, circuits⟩ :=
    (unrolls_of_oTime (fun P t => [guess P (strOfList _ t, coins P)]) hl' withAdvice).hasCircuit
  -- The advice is short, so the size is polynomial in the description alone.
  have he : PBound enc fun P => (e P).size :=
    PSize.pair PBound.size (PBound.size.of_le fun P => (short P).trans (length_lt_size_enc P).le).size_enc_nat
  obtain ⟨c, le⟩ := small.pull_of_size (e' := enc) id (PSize.pair (f := e) he (PBound.pull_of_size
    ((show Bounded e fun P => Str (r P) by ptime).psize coins) id he))
  refine ⟨c, fun P agree => ?_⟩
  obtain ⟨A, hA, computes⟩ := circuits P ((codeLength P + 1) ^ c) (by rw [codeLength_eq]; exact_mod_cast le P)
  refine ⟨_, (MapInSize.rename hA Fin.val).reindex fun _ => 0, (wins P agree).trans_le (le_trans ?_ ((best P).trans ?_))⟩
  · refine le_of_eq (Eq.trans (Law.ex_congr_support _ fun run mem => ?_) (Law.ex_comm _ _ _))
    have law := same P (strOfList _ run.transcript)
    rw [listOfStr_strOfList (length P run mem)] at law
    rw [law]
    rfl
  · refine Law.pr_mono _ fun run right => (computes _ 0 Nat.one_pos).trans (Eq.trans ?_ right)
    exact congrArg (fun t => guess P (t, coins P)) (funext fun i => by simp [strOfList])

end OneWayActions
