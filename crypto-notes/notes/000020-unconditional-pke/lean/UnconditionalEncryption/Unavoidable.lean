import UnconditionalEncryption.Guessing
import UnconditionalEncryption.Statements
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Classes.Witness
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Some lower bound is unavoidable (Section 1)

The message is determined by the public key and the ciphertext, and it has the parties' coins as a witness. So whether its first
bit is 1 is a problem in NP, and a circuit for this problem breaks the scheme.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity

/-- The `n` bits of `z` from the place `start` on. -/
def bitsFrom (z : List Bool) (start n : ℕ) : Str n := fun i => F2.ofBool (z.getD (start + i) false)

/-- Two strings are placed at the start of a longer one without any gates. -/
theorem exists_wiring {a b n : ℕ} (fits : a + b ≤ n) : ∃ z : Str a × Str b → Fin n → Bool, IsProj z ∧
    ∀ x y, bitsFrom (.ofFn (z (x, y))) 0 a = x ∧ bitsFrom (.ofFn (z (x, y))) a b = y := by
  refine ⟨fun p i => F2.toBool (if h : i < a then p.1 ⟨i, h⟩ else if h : i - a < b then p.2 ⟨i - a, h⟩ else 0),
    .pi fun i => .toBool ?_, fun x y => ⟨funext fun i => ?_, funext fun i => ?_⟩⟩
  · split_ifs <;> fun_prop
  · simp [bitsFrom, show i < n by omega]
  · simp [bitsFrom, show a + i < n by omega]

namespace Scheme
variable {ℓ : ℕ} (S : Scheme ℓ)

/-- The string `z` begins with a public key and an encryption, under that key, of a message whose first bit is 1. -/
def EncryptsOne (z : List Bool) : Prop :=
  ∃ w : Str S.genCoins × Str ℓ × Str S.encCoins, S.publicKey w.1 = bitsFrom z 0 S.pkLength ∧
    S.encrypt (S.publicKey w.1) w.2.1 w.2.2 = bitsFrom z S.pkLength S.ctLength ∧ ∃ i : Fin ℓ, i.val = 0 ∧ w.2.1 i = 1

variable {S}

/-- A circuit that decides this breaks the scheme, since a ciphertext has only one message. -/
theorem not_secure_of_decides {n s : ℕ} (pos : 0 < ℓ) (small : S.size ≤ n) (correct : S.PerfectlyCorrect)
    {f : (Fin n → Bool) → Bool} (circuit : HasCirc f s) (decides : ∀ z, f z = true ↔ S.EncryptsOne (.ofFn z)) :
    ¬S.Secure s (1 / 4) := by
  obtain ⟨z, wiring, holds⟩ := exists_wiring (show S.pkLength + S.ctLength ≤ n by rw [size] at small; omega)
  refine not_secure_of_guess ⟨0, pos⟩ (circuit.comp_proj wiring).ofBool (fun x m y => ?_) le_rfl (by norm_num)
  suffices f (z (S.publicKey x, S.encrypt (S.publicKey x) m y)) = F2.toBool (m ⟨0, pos⟩) by rw [this, F2.ofBool_toBool]
  rw [Bool.eq_iff_iff, F2.toBool_eq_true, decides, EncryptsOne, (holds _ _).1, (holds _ _).2]
  refine ⟨fun ⟨⟨x', m', y'⟩, key, text, i, first, one⟩ => ?_, fun one => ⟨(x, m, y), rfl, rfl, _, rfl, one⟩⟩
  obtain rfl : m' = m := by rw [← correct x m y, ← text, key, correct]
  exact Fin.ext (b := ⟨0, pos⟩) first ▸ one

/-- The witness is checked by evaluating the circuits for key generation and encryption. -/
theorem encryptsOne_in_NP {α : Type} {e : α → Tree} {ℓ : α → ℕ} {S : ∀ a, Scheme (ℓ a)} {z : α → List Bool} (hS : PTime e S)
    (hz : PTime e z) : PIn e (fun a => (S a).EncryptsOne (z a)) NP := by
  have genCoins : PTime e fun a => (S a).genCoins := PTree.fst hS
  have encCoins : PTime e fun a => (S a).encCoins := (PTree.snd hS).fst
  have pkLength : PTime e fun a => (S a).pkLength := (PTree.snd hS).snd.fst
  have ctLength : PTime e fun a => (S a).ctLength := (PTree.snd hS).snd.snd.snd.fst
  have circuits := (PTree.snd hS).snd.snd.snd.snd
  have gen : PTime e fun a => (S a).gen := circuits.fst
  have enc : PTime e fun a => (S a).enc := circuits.snd.fst
  have dec : PTime e fun a => (S a).dec := circuits.snd.snd
  have length : PTime e ℓ := .of_listed_fin dec.sigmaSnd.gatesOut.listed
  refine PIn.exists_bounded (PDec.pIn ?_)
  unfold encrypt publicKey bitsFrom
  ptime

end Scheme

theorem lower_bound_is_unavoidable : LowerBoundIsUnavoidable := by
  intro ℓ S written
  have scheme : PTime enc fun z : List Bool => S z.length := written.ptime.pull List.length (PTime.length .self)
  refine ⟨{z | (S z.length).EncryptsOne z}, mem_iff_pIn.2 (Scheme.encryptsOne_in_NP scheme .self), ?_⟩
  intro n T pos small correct secure circuit
  refine Scheme.not_secure_of_decides pos small correct circuit.hasCirc (fun z => ?_) secure
  simp only [atLength, decide_eq_true_iff, Set.mem_ofPred]
  rw [List.length_ofFn]

end UnconditionalEncryption
