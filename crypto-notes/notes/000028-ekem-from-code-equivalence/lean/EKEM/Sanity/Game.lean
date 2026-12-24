import EKEM.Machine.Probability
import EKEM.Background.Strings
import EKEM.Hashing.Oracle
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # The game can be won

A scheme whose shared key is always all ones is correct. An attacker of one line, which asks for a challenge and outputs
its first bit, has advantage one half against it. A second scheme is broken through the decapsulation query. -/

noncomputable section
namespace EKEM
open Shared.Quantum

def constantKEM : HashedKEM where
  Secret := Unit
  keyGen _ := .pure (some ([], ()))
  encaps _ _ := .pure (some ([], first 512 fun _ => true))
  decaps _ _ _ := some (first 512 fun _ => true)

abbrev firstBit : Program Query where
  Line := Unit
  Array := Unit
  Qubit := Empty
  instr _ := .ask .challenge ⟨(), 0, 0⟩ ⟨(), 0, 1⟩
  start := some ()
  next _ := none
  output := ()

theorem probIn_firstBit {State : Type} (H : Hash) (game : Game Query State) (s : State) (input : List Bool) :
    firstBit.probIn H game s input (· 0 = true) =
      (game .challenge [] s).ex fun r => r.elim 0 fun r => if padded r.1 0 then 1 else 0 := by
  refine firstBit.probIn_eq (t := 1) fun u hu => ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hu
  refine Law.ex_congr _ fun r => congrArg (r.elim 0) (funext fun r => firstBit.probFrom_none.trans ?_)
  simp [Instr.effect, Register.read, Register.write, zeros, normSq_ket]

theorem advantage_firstBit : constantKEM.advantage firstBit 1 = 1 / 2 := by
  have fair (m : ℕ) (pos : 0 < m) : ((randomString m).ex fun x => if padded x 0 then 1 else 0) = 1 / 2 := by
    have := congrArg (Law.ex · fun b : Bool => if b then 1 else 0) (law_apply (K := fun _ => Bool) (⟨0, pos⟩ : Fin m))
    simp only [randomString, law, Law.ex_map, padded_ofFn, dite_eq_left pos] at this ⊢
    rw [this]
    simp [ex_unif]
  simp only [HashedKEM.advantage, HashedKEM.acceptance, probIn_firstBit, constantKEM, Law.iid, Law.pi_pure, Law.ex_pure]
  simp [HashedKEM.game, number, maxChallenges_def, padded_first, fair]
  norm_num [abs_of_pos]

theorem constantKEM_insecure : constantKEM.success = 1 ∧ ¬ constantKEM.Secure .classical 128 := by
  refine ⟨by simp [HashedKEM.success, constantKEM, Law.pr], fun secure => ?_⟩
  have := secure firstBit 1 (2 ^ 11) (fun _ => inferInstanceAs (IsEmpty Empty))
    (by rintro _ _ _ _ ⟨⟩; simp [maxQuery_def]) (by omega)
    ⟨_, by simp [Instr.operation, attackerSteps], fun _ => .step (A := firstBit) (l := ()) (t := 0) fun _ => .halt⟩
  norm_num [advantage_firstBit] at this

/-! ## The decapsulation query -/

/-- The ciphertext is empty, and every ciphertext decapsulates to the hash of the empty string. -/
def fixedKEM : HashedKEM where
  Secret := Unit
  keyGen _ := .pure (some ([], ()))
  encaps H _ := .pure (some ([], first 512 (H [])))
  decaps H _ _ := some (first 512 (H []))

/-- Asks for a challenge and for the decapsulation of `length` zeros, and adds the first bits of the two keys. -/
abbrev compareKeys (length : ℕ) : Program Query where
  Line := Fin 3
  Array := Unit
  Qubit := Empty
  instr
    | 0 => .ask .challenge ⟨(), 0, 0⟩ ⟨(), 0, 1⟩
    | 1 => .ask .decapsulate ⟨(), 3, 32 + length⟩ ⟨(), 1, 2⟩
    | 2 => .cnot ((), 2) ((), 0)
  start := some 0
  next l := if l = 2 then none else some (l + 1)
  output := ()

theorem probIn_compareKeys (length : ℕ) (H : Hash) (b : Bool) (input : List Bool) :
    (compareKeys length).probIn H (fixedKEM.game H [([], ())] b) [] input (· 0 = true) =
      (randomString 512).ex fun x =>
        if ((if b then H [] 0 else padded x 0) ^^ (decide (length ≠ 0) && H [] 0)) then 1 else 0 := by
  refine (compareKeys length).probIn_eq (t := 3) fun u hu => ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hu
  have challenge : fixedKEM.game H [([], ())] b .challenge [] [] =
      (randomString 512).map fun x => some (if b then first 512 (H []) else x, [(0, [])]) := by
    simp [HashedKEM.game, fixedKEM, number, maxChallenges_def]
    rfl
  have decapsulate : fixedKEM.game H [([], ())] b .decapsulate (first (32 + length) fun _ => false) [(0, [])] =
      .pure (some (flagged (if length = 0 then none else some (first 512 (H []))), [(0, [])])) := by
    have index : number (first 32 fun _ => false) = 0 := by decide
    have empty : (first length fun _ => false) = [] ↔ length = 0 := by rw [← List.length_eq_zero_iff, length_first]
    simp [HashedKEM.game, fixedKEM, take_first, drop_first, index, empty]
    rfl
  refine (congrArg (Law.ex · _) challenge).trans ((Law.ex_map ..).trans (Law.ex_congr _ fun x => ?_))
  have question (y : ℕ → Bool) : Register.read ⟨(), 3, 32 + length⟩ (Register.write ⟨(), 0, 1⟩ y fun _ => false) =
      first (32 + length) fun _ => false := first_eq_first.2 fun i _ => ite_eq_right (by simp)
  refine (congrArg (Law.ex · _) ((congrArg (fixedKEM.game H _ b .decapsulate · _) (question _)).trans
    decapsulate)).trans (((compareKeys length).probFrom_none).trans ?_)
  obtain rfl | pos := eq_or_ne length 0 <;> cases b <;>
    simp [Instr.effect, Register.write, flagged, padded_first, zeros, normSq_ket, *]

/-- The decapsulation of a ciphertext other than the challenge breaks this scheme, and that of the challenge is
refused. -/
theorem advantage_compareKeys :
    fixedKEM.advantage (compareKeys 1) 1 = 1 / 2 ∧ fixedKEM.advantage (compareKeys 0) 1 = 0 := by
  have accept (length b) : fixedKEM.acceptance (compareKeys length) 1 b = (randomOracle maxQuery).ex fun H =>
      (compareKeys length).probIn H (fixedKEM.game H [([], ())] b) [] [] (· 0 = true) := by
    simp [HashedKEM.acceptance, fixedKEM, Law.iid, Law.pi_pure]
  have sum (c : Bool) : ((randomString 512).ex fun x => if (padded x 0 ^^ c) then 1 else 0) = 1 / 2 := by
    have := congrArg (Law.ex · fun b : Bool => if (b ^^ c) then 1 else 0)
      (law_apply (K := fun _ => Bool) (⟨0, by omega⟩ : Fin 512))
    simp only [randomString, law, Law.ex_map, padded_ofFn, dite_eq_left (show 0 < 512 by omega)] at this ⊢
    rw [this]
    cases c <;> simp [ex_unif]
  have bit : ((randomOracle maxQuery).ex fun H => if H [] 0 then 1 else 0) = 1 / 2 := by
    have := ex_read (L := maxQuery) (e := fun _ : Unit => ([], 0)) (fun _ _ _ => rfl) (by simp [maxQuery_def])
      fun v => if v () then 1 else 0
    rw [this, ← ex_unif_equiv (Equiv.funUnique Unit Bool).symm]
    simp [ex_unif]
  simp only [HashedKEM.advantage, accept, probIn_compareKeys, Bool.false_eq_true, ite_false, ite_true, sum, Law.ex_const]
  simp [bit]

end EKEM
