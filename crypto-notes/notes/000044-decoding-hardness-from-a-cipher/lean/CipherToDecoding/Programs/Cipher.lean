import CipherToDecoding.Cipher.Circuits
import CipherToDecoding.Programs.Rules
import Shared.Complexity.Boolean.Basic

/-!
# The cipher has programs of quasi-polynomial size

A circuit of depth `d` unfolds into a program of size `2 ^ O(d)` (Lemma 10.3(a)). This gives programs for the key
schedule and so for one round, and the sizes of the `O(log n)` rounds multiply.
-/

namespace CipherToDecoding
open Complexity Matrix Shared

/-- **Lemma 10.3(a).** Each output of a circuit of depth `d` has a program of size `2 ^ O(d)`. -/
theorem programSize_of_depth {I K : Type} [Finite I] {C : Circuit I K} {d : ℕ} (binary : C.Over .binary)
    (depth : C.DepthAtMost d) (k : K) :
    ProgramSize (fun v : I → F2 => if C.eval (fun i => decide (v i = 1)) k then (1 : F2) else 0) (128 ^ d) := by
  have wires := depth.induction (P := fun h w =>
    ProgramSize (fun v : I → F2 => if C.wire (fun i => decide (v i = 1)) w then (1 : F2) else 0) (128 ^ h))
  refine (wires (fun h i => ?_) (fun h b => ?_) (fun h j args => ?_) (C.out k)).congr fun v => by rw [C.eval_eq]
  · refine ((ProgramSize.bit (IsAffine.apply i)).mono (Nat.pow_pos (by omega))).congr fun v => ?_
    rcases F2.eq_zero_or_one (v i) with e | e <;> simp [Circuit.wire, e]
  · exact (ProgramSize.bit (.const (if b then 1 else 0))).mono (Nat.pow_pos (by omega))
  · have arity : Fintype.card (Fin (C.gate j).arity) ≤ 2 := (Fintype.card_fin _).trans_le (binary j)
    have pos : 0 < 128 ^ h := Nat.pow_pos (by omega)
    refine (((ProgramSize.table arity fun a => if (C.gate j).fn fun i => decide (a i = 1) then (1 : F2) else 0).comp
      (.pi arity args)).mono (by rw [pow_succ 128]; omega)).congr fun v => ?_
    have round (b : Bool) : decide ((if b then (1 : F2) else 0) = 1) = b := by cases b <;> rfl
    simp only [round, ← C.value_eq]
    rfl

/-- The size of a program for one round, with its key schedule. -/
def roundProgramSize (c n : ℕ) : ℕ :=
  1 + (n + 1) * (1 + 3 * (1 + (n + 1) * 11 + 128 ^ (c * Nat.log 2 n ^ 2)))

/-- The size of a program for the whole cipher. -/
def cipherProgramSize (c n : ℕ) : ℕ := (2 * roundProgramSize c n + 2) ^ (c * Nat.log 2 n + 2)

theorem quasiPoly_cipherProgramSize (c : ℕ) {n : ℕ → ℕ} (poly : PolyBounded n) :
    QuasiPolyBounded fun s => cipherProgramSize c (n s) := by
  have log := PolylogBounded.log poly.quasiPolyBounded 2
  have succ := poly.quasiPolyBounded.add (.const 1)
  have key := (QuasiPolyBounded.const 128).pow ((PolylogBounded.const c).mul (log.pow 2))
  have round : QuasiPolyBounded fun s => roundProgramSize c (n s) :=
    (QuasiPolyBounded.const 1).add (succ.mul ((QuasiPolyBounded.const 1).add ((QuasiPolyBounded.const 3).mul
      (((QuasiPolyBounded.const 1).add (succ.mul (.const 11))).add key))))
  exact (((QuasiPolyBounded.const 2).mul round).add (.const 2)).pow (((PolylogBounded.const c).mul log).add (.const 2))

section Parts
variable {X : Type} [Bits X] {n c : ℕ} [NeZero n]

private theorem programSize_chi_bit {u : X → Block n} (hu : IsAffine u) (a b d : ZMod n) :
    ProgramSize (fun x => u x a + (u x b + 1) * u x d) 10 :=
  have at_ (i) : IsAffine fun x => u x i := (IsAffine.apply i).comp hu
  (ProgramSize.bit (at_ a)).add ((ProgramSize.bit ((at_ b).add (.const 1))).mul (.bit (at_ d)))

private theorem programSize_shallow_bit {f : Block n → Block n} (shallow : Shallow c f) (i : ZMod n) :
    ProgramSize (f · i) (128 ^ (c * Nat.log 2 n ^ 2)) := by
  obtain ⟨C, binary, -, depth, eval⟩ := shallow
  have round (b : F2) : (if decide (b = 1) = true then 1 else 0) = b := by revert b; decide
  exact (programSize_of_depth binary depth i).congr fun x => by simp only [eval, round]

private theorem programSize_add_key {f key : X → Block n} {schedule : Block n → Block n} (shallow : Shallow c schedule)
    (affine : IsAffine key) (hf : ∀ i, ProgramSize (f · i) (1 + (n + 1) * 11)) :
    ProgramSize (fun x => f x + schedule (key x)) (roundProgramSize c n) :=
  .pi (ZMod.card n).le fun i => (hf i).add ((programSize_shallow_bit shallow i).comp_affine affine)

theorem Shallow.programSize {f : Block n → Block n} (h : Shallow c f) : ProgramSize f (cipherProgramSize c n) :=
  ((programSize_add_key (f := fun _ => 0) h .id fun _ => (ProgramSize.bit (.const 0)).mono (by omega)).mono
    (le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) (2 * roundProgramSize c n + 2)))).congr
    fun _ => (zero_add _).symm

end Parts

/-- A key, the entries of the matrices, and a plaintext. -/
abbrev Cipher.ProgramInput (E : Cipher) : Type :=
  Block E.n × (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × Block E.n

namespace Cipher.Bounded
variable {E : Cipher} {c : ℕ}

private theorem one_more_round {r k : ℕ} : (r + 1) * ((2 * r + 2) ^ k + 1) ≤ (2 * r + 2) ^ (k + 1) := by
  have := Nat.mul_le_mul_left (r + 1) (Nat.pow_pos (by omega) : 1 ≤ (2 * r + 2) ^ k)
  rw [pow_succ]
  linarith

private theorem programSize_rounds (h : E.Bounded c) {i : ℕ} (hi : i ≤ E.rounds) :
    ProgramSize (fun x : E.ProgramInput => E.stateOn x.1 x.2.1 x.2.2 i)
      ((2 * roundProgramSize c E.n + 2) ^ (i + 1)) := by
  induction i with
  | zero =>
    exact (programSize_add_key (h.roundKey 0).1 IsAffine.id.fst fun j =>
      (ProgramSize.bit ((IsAffine.apply j).comp IsAffine.id.snd.snd)).mono (by omega)).mono (by rw [pow_one]; omega)
  | succ i ih =>
    have round : ProgramSize (fun p : Block E.n × E.ProgramInput =>
        p.2.2.1 ⟨i, hi⟩ *ᵥ sboxes p.1 + E.roundKey (Fin.succ ⟨i, hi⟩) p.2.1) (roundProgramSize c E.n) :=
      programSize_add_key (h.roundKey _).1 IsAffine.id.snd.fst fun j => .sum (ZMod.card _).le fun l =>
        .mul (.bit (Cryptography.Noise.isProj_entry ((IsProj.apply _).comp IsProj.id.snd.snd.fst) j l).isAffine)
          (programSize_chi_bit IsAffine.id.fst _ _ _)
    exact ((round.subst (ih (by omega))).mono one_more_round).congr fun x => E.stateOn_succ _ _ _ ⟨i, hi⟩

/-- One program runs all the rounds, for all keys and matrices. -/
theorem programSize_stateOn (h : E.Bounded c) :
    ProgramSize (fun x : E.ProgramInput => E.stateOn x.1 x.2.1 x.2.2 E.rounds) (cipherProgramSize c E.n) :=
  (programSize_rounds h le_rfl).mono (Nat.pow_le_pow_right (by omega) (by have := h.rounds; omega))

/-- The same for the whole encryption. -/
theorem programSize_encryptOn (h : E.Bounded c) :
    ProgramSize (fun x : E.ProgramInput => E.encryptOn x.1 x.2.1 x.2.2) (cipherProgramSize c E.n) :=
  have last : ProgramSize (fun p : Block E.n × E.ProgramInput => chi p.1 + E.finalKey p.2.1) (roundProgramSize c E.n) :=
    programSize_add_key h.finalKey.1 IsAffine.id.snd.fst fun _ =>
      (programSize_chi_bit IsAffine.id.fst _ _ _).mono (by omega)
  (last.subst (programSize_rounds h le_rfl)).mono
    (one_more_round.trans (Nat.pow_le_pow_right (by omega) (by have := h.rounds; omega)))

end Cipher.Bounded

end CipherToDecoding
