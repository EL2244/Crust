import OwnKey.Background.Blocks
import OwnKey.Statements
import Shared.Probability.Part

/-! # The addition in the mixed cipher gives an AND gate

A wire that carries the bit b has a *mask* K and a *label* K ⊕ bk. The garbler knows the masks. The evaluator knows the
bits and the labels, but not the key (k, k').

The mixed cipher encrypts K ⊕ k to P(K) ⊞ k', so it converts labels into a form in which they add like integers. The sum
of two bits exceeds their XOR by twice their AND. So both parties add two converted wires, subtract the third, halve,
and convert back. The garbler's side of this is `andMask`, and the evaluator's side is `evaluateAnd`. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n T : ℕ}

/-! ## The carry -/

/-- When two bits are added, their AND is the carry (equation 4.1). -/
theorem carry_identity : ∀ b₁ b₂ : F2, b₁.val + b₂.val = (b₁ + b₂).val + 2 * (b₁ * b₂).val := by decide

theorem num_smul (b : F2) (x : Str n) : num (b • x) = b.val * num x := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [num, ZMod.val_one]

/-- The three inner columns of Figure 1. If the evaluator's blocks exceed the garbler's by b₁k', b₂k' and (b₁ ⊕ b₂)k',
then after combining and halving they exceed them by b₁b₂k', unless the sum overflows. -/
theorem halve_combination (b₁ b₂ : F2) {y₁ y₂ y₃ k' : Str n} (fits : num (y₁ ⊞ₙ y₂ ⊟ₙ y₃) + 2 * num k' < 2 ^ n) :
    halve ((y₁ ⊞ₙ b₁ • k') ⊞ₙ (y₂ ⊞ₙ b₂ • k') ⊟ₙ (y₃ ⊞ₙ (b₁ + b₂) • k')) =
      halve (y₁ ⊞ₙ y₂ ⊟ₙ y₃) ⊞ₙ (b₁ * b₂) • k' := by
  have combination : (y₁ ⊞ₙ b₁ • k') ⊞ₙ (y₂ ⊞ₙ b₂ • k') ⊟ₙ (y₃ ⊞ₙ (b₁ + b₂) • k') =
      bin n (num (y₁ ⊞ₙ y₂ ⊟ₙ y₃) + 2 * num ((b₁ * b₂) • k')) := by
    have carry := congrArg (fun a : ℕ => (a * num k' : ZMod (2 ^ n))) (carry_identity b₁ b₂)
    apply residue_injective
    rw [residue_bin, Nat.cast_add, ← residue]
    simp only [residue_addMod, residue_subMod]
    simp only [residue, num_smul]
    push_cast at carry ⊢
    linear_combination carry
  have small : num ((b₁ * b₂) • k') ≤ num k' := by
    rcases F2.eq_zero_or_one (b₁ * b₂) with h | h <;> simp [h, num]
  rw [combination]
  generalize y₁ ⊞ₙ y₂ ⊟ₙ y₃ = Y at fits ⊢
  rw [halve, halve, addMod, num_bin (by omega), num_bin (by omega), Nat.add_mul_div_left _ _ two_pos]

/-! ## The evaluator -/

/-- The conversion of a plaintext whose ciphertext is known: encrypt it if b = 1, and apply P if b = 0. -/
def convert (P : Str n → Str n) (b : F2) (pair : Str n × Str n) : Str n := if b = 1 then pair.2 else P pair.1

/-- In both cases, an XOR with bk becomes an addition of bk' (equation 9.2). -/
theorem convert_pair (P : Str n → Str n) (b : F2) (k k' x : Str n) :
    convert P b (x, mixedCipher P (k, k') x) = P (x + b • k) ⊞ₙ b • k' := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rw [addMod, num_smul]
    simp [convert]
  · simp [convert, mixedCipher]

/-- The evaluator has the labels L₁ and L₂ of the bits b₁ and b₂, and four known pairs. It chooses the public string so
as to shift its labels onto the first three plaintexts, and so that the fourth plaintext is the label of the output. -/
def evaluateAnd (P : Str n → Str n) (b₁ b₂ : F2) (L₁ L₂ : Str n) (pairs : Fin 4 → Str n × Str n) :
    (Fin 4 → Str n) × Str n :=
  let Y := convert P b₁ (pairs 0) ⊞ₙ convert P b₂ (pairs 1) ⊟ₙ convert P (b₁ + b₂) (pairs 2)
  (![(pairs 0).1 + L₁, (pairs 1).1 + L₂, (pairs 2).1 + (L₁ + L₂), convert P (b₁ * b₂) (pairs 3) ⊟ₙ halve Y],
    (pairs 3).1)

section Correctness
variable (P : Equiv.Perm (Str n)) (k k' K₁ K₂ : Str n) (b₁ b₂ : F2)

/-- The public string that the evaluator makes from the plaintexts x. -/
def publicString (x : Fin 4 → Str n) : Fin 4 → Str n :=
  (evaluateAnd P b₁ b₂ (K₁ + b₁ • k) (K₂ + b₂ • k) fun i => (x i, mixedCipher P (k, k') (x i))).1

/-- The block Y that the garbler halves. -/
def garblerSum (ρ : Fin 4 → Str n) : Str n := P (ρ 0 + K₁) ⊞ₙ P (ρ 1 + K₂) ⊟ₙ P (ρ 2 + (K₁ + K₂))

/-- The public string determines the plaintexts, so it is uniform. -/
theorem publicString_uniform : law (publicString P k k' K₁ K₂ b₁ b₂) = unif _ := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun x x' same => ?_)
  have first : x 0 = x' 0 := add_right_cancel (congrFun same 0)
  have second : x 1 = x' 1 := add_right_cancel (congrFun same 1)
  have third : x 2 = x' 2 := add_right_cancel (congrFun same 2)
  have fourth : x 3 = x' 3 := by
    have last : _ ⊟ₙ _ = _ ⊟ₙ _ := congrFun same 3
    simp only [first, second, third, convert_pair] at last
    exact (mixedCipher_bijective P (_, _)).1 ((addModEquiv _).symm.injective last)
  funext i
  fin_cases i <;> assumption

/-- Unless the evaluator's sum can overflow, the fourth plaintext is the right label. -/
theorem output_label {x ρ : Fin 4 → Str n} (made : ρ = publicString P k k' K₁ K₂ b₁ b₂ x)
    (fits : num (garblerSum P K₁ K₂ ρ) + 2 * num k' < 2 ^ n) : x 3 = andMask P K₁ K₂ ρ + (b₁ * b₂) • k := by
  -- The garbler applies P at the same three points as equation 9.2.
  have sum : garblerSum P K₁ K₂ ρ = P (x 0 + b₁ • k) ⊞ₙ P (x 1 + b₂ • k) ⊟ₙ P (x 2 + (b₁ + b₂) • k) := by
    have shift (x K d : Str n) : x + (K + d) + K = x + d := by rw [add_assoc, LinearBits.add_add_cancel_middle]
    rw [made]
    show P (x 0 + (K₁ + b₁ • k) + K₁) ⊞ₙ P (x 1 + (K₂ + b₂ • k) + K₂) ⊟ₙ
      P (x 2 + (K₁ + b₁ • k + (K₂ + b₂ • k)) + (K₁ + K₂)) = _
    rw [add_add_add_comm K₁, ← add_smul, shift, shift, shift]
  -- So the two halves differ by b₁b₂k', and this cancels the k' in the fourth ciphertext.
  have last : ρ 3 ⊞ₙ halve (garblerSum P K₁ K₂ ρ) = P (x 3 + (b₁ * b₂) • k) := by
    rw [sum] at fits ⊢
    rw [made]
    show _ ⊟ₙ _ ⊞ₙ _ = _
    simp only [convert_pair, halve_combination b₁ b₂ fits]
    exact residue_injective (by simp)
  rw [andMask, ← garblerSum, last, P.symm_apply_apply, LinearBits.add_add_cancel_right]

/-- The block Y is uniform, so adding c to it rarely overflows. -/
theorem overflow_is_rare (c : ℕ) : ((unif _).pr fun ρ => 2 ^ n ≤ num (garblerSum P K₁ K₂ ρ) + c) ≤ c / 2 ^ n := by
  refine (isPart_update (K := fun _ : Fin 4 => Str n) 0).pr_le fun ρ => ?_
  let Y := (Equiv.addRight K₁).trans <| P.trans <| (addModEquiv (P (ρ 1 + K₂))).trans
    (addModEquiv (P (ρ 2 + (K₁ + K₂)))).symm
  calc _ = (unif (Str n)).pr fun y => 2 ^ n ≤ num y + c := pr_unif_equiv Y fun y => 2 ^ n ≤ num y + c
    _ ≤ _ := pr_overflow_le c

/-- **Lemma 9.2.** The evaluator obtains a uniform public string and the label of b₁b₂, up to an error of 2k'/2^n. -/
theorem evaluateAnd_correct : Close (2 * num k' / 2 ^ n)
    ((examples 4 (mixedCipher P (k, k'))).map (evaluateAnd P b₁ b₂ (K₁ + b₁ • k) (K₂ + b₂ • k)))
    (law fun ρ => (ρ, andMask P K₁ K₂ ρ + (b₁ * b₂) • k)) := by
  have uniform := publicString_uniform P k k' K₁ K₂ b₁ b₂
  set ρ := publicString P k k' K₁ K₂ b₁ b₂
  rw [← law_comp uniform]
  refine (close_map_map (unif _) (fun x => (ρ x, x 3)) fun x => (ρ x, andMask P K₁ K₂ (ρ x) + (b₁ * b₂) • k)).mono ?_
  calc _ ≤ (unif _).pr fun x => 2 ^ n ≤ num (garblerSum P K₁ K₂ (ρ x)) + 2 * num k' :=
        Law.pr_mono _ fun x wrong => not_lt.1 fun fits =>
          wrong (congrArg _ (output_label P k k' K₁ K₂ b₁ b₂ rfl fits))
    _ = (unif _).pr fun ρ => 2 ^ n ≤ num (garblerSum P K₁ K₂ ρ) + 2 * num k' :=
        pr_unif_comp uniform fun ρ => 2 ^ n ≤ num (garblerSum P K₁ K₂ ρ) + 2 * num k'
    _ ≤ _ := by simpa using overflow_is_rare P K₁ K₂ (2 * num k')

end Correctness

/-! ## Sizes -/

/-- P and its inverse have size T, where T is at least n and at least 2. -/
structure HasSize (P : Equiv.Perm (Str n)) (T : ℕ) : Prop where
  two_le : 2 ≤ T
  length_le : n ≤ T
  forward : HasCirc P T
  backward : HasCirc P.symm T

theorem HasSize.mono {P : Equiv.Perm (Str n)} {T' : ℕ} (size : HasSize P T) (le : T ≤ T') : HasSize P T' :=
  ⟨size.two_le.trans le, size.length_le.trans le, size.forward.mono le, size.backward.mono le⟩

theorem hasCirc_andMask {P : Equiv.Perm (Str n)} (size : HasSize P T) :
    HasCirc (fun p : (Str n × Str n) × (Fin 4 → Str n) => andMask P p.1.1 p.1.2 p.2) (25 * T) := by
  have input := IsProj.id (α := (Str n × Str n) × (Fin 4 → Str n))
  have K₁ := input.fst.fst.wiring
  have K₂ := input.fst.snd.wiring
  have ρ (i : Fin 4) := ((IsProj.apply i).comp input.snd).wiring
  have Y := hasCirc_subMod (hasCirc_addMod (size.forward.comp ((ρ 0).add K₁)) (size.forward.comp ((ρ 1).add K₂)))
    (size.forward.comp ((ρ 2).add (K₁.add K₂)))
  have := size.length_le
  exact (size.backward.comp (hasCirc_addMod (ρ 3) (isProj_halve.comp_circ Y))).mono (by simp; omega)

theorem hasCirc_evaluateAnd {P : Str n → Str n} (large : max n 2 ≤ T) (size : HasCirc P T) :
    HasCirc (fun p : (F2 × F2) × (Str n × Str n) × (Fin 4 → Str n × Str n) =>
      evaluateAnd P p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) (160 * T) := by
  have input := IsProj.id (α := (F2 × F2) × (Str n × Str n) × (Fin 4 → Str n × Str n))
  have L₁ := input.snd.fst.fst.wiring
  have L₂ := input.snd.fst.snd.wiring
  have pair (i : Fin 4) := (IsProj.apply i).comp input.snd.snd
  have x (i : Fin 4) := (pair i).fst.wiring
  have y (i : Fin 4) (op : F2 → F2 → F2) :=
    (input.fst.fst.op op input.fst.snd).ite (pair i).snd.wiring (size.comp (x i))
  have Y := hasCirc_subMod (hasCirc_addMod (y 0 fun b₁ _ => b₁) (y 1 fun _ b₂ => b₂)) (y 2 (· + ·))
  refine ((HasCirc.pi_const (s := 40 * T) fun i => ?_).prodMk (x 3)).mono (by simp; omega)
  fin_cases i
  · exact ((x 0).add L₁).mono (by simp; omega)
  · exact ((x 1).add L₂).mono (by simp; omega)
  · exact ((x 2).add (L₁.add L₂)).mono (by simp; omega)
  · exact (hasCirc_subMod (y 3 (· * ·)) (isProj_halve.comp_circ Y)).mono (by simp; omega)

theorem carry_gives_and_gate : Statements.CarryGivesAndGate :=
  ⟨160, fun _ _ P large size => ⟨_, hasCirc_evaluateAnd large size, fun k k' K₁ K₂ b₁ b₂ =>
    (evaluateAnd_correct P k k' K₁ K₂ b₁ b₂).statDist_le⟩⟩

end OwnKey
