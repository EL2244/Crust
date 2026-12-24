import OwnKey.Definitions
import Shared.Complexity.Circuit.Numbers
import Shared.Cryptography.Indist
import Shared.Probability.Birthday

/-! # Blocks as integers

The operations ⊞ and ⊟ are those of the integers modulo 2^n, and they have circuits of linear size. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n : ℕ}

/-! ## Arithmetic -/

/-- A block as a residue modulo 2^n. -/
def residue (x : Str n) : ZMod (2 ^ n) := num x

theorem val_residue (x : Str n) : (residue x).val = num x := ZMod.val_natCast_of_lt (num_lt x)

theorem residue_injective : Function.Injective (residue (n := n)) := fun x y same =>
  num_injective (by rw [← val_residue, same, val_residue])

@[simp] theorem residue_bin (a : ℕ) : residue (bin n a) = a := by
  rw [residue, num_bin_eq_mod, ZMod.natCast_mod]

@[simp] theorem residue_addMod (x y : Str n) : residue (x ⊞ₙ y) = residue x + residue y := by
  rw [addMod, residue_bin, Nat.cast_add, residue, residue]

@[simp] theorem residue_subMod (x y : Str n) : residue (x ⊟ₙ y) = residue x - residue y := by
  rw [subMod, residue_bin, Nat.cast_add, Nat.cast_sub (num_lt y).le, ZMod.natCast_self, residue, residue]
  ring

theorem num_addMod (x y : Str n) : num (x ⊞ₙ y) = (num x + num y) % 2 ^ n := num_bin_eq_mod ..

theorem addMod_comm (x y : Str n) : x ⊞ₙ y = y ⊞ₙ x := by rw [addMod, addMod, Nat.add_comm]

theorem addMod_assoc (x y z : Str n) : x ⊞ₙ y ⊞ₙ z = x ⊞ₙ (y ⊞ₙ z) := residue_injective (by simp [add_assoc])

@[simp] theorem addMod_subMod_cancel (x y : Str n) : x ⊞ₙ y ⊟ₙ y = x := residue_injective (by simp)

@[simp] theorem addMod_subMod_cancel_left (x y : Str n) : x ⊞ₙ y ⊟ₙ x = y := residue_injective (by simp)

@[simp] theorem subMod_addMod_cancel (x y : Str n) : x ⊟ₙ y ⊞ₙ y = x := residue_injective (by simp)

/-- Adding a fixed block, as a permutation. -/
def addModEquiv (y : Str n) : Equiv.Perm (Str n) :=
  ⟨(· ⊞ₙ y), (· ⊟ₙ y), fun _ => addMod_subMod_cancel .., fun _ => subMod_addMod_cancel ..⟩

/-! ## Uniform blocks -/

theorem law_addMod (y : Str n) : (law fun x : Str n => x ⊞ₙ y) = unif _ := law_bijective (addModEquiv y).bijective

/-- A uniform block hits a given one with probability 2^-n. -/
theorem pr_block_eq (y : Str n) : (unif (Str n)).pr (· = y) = 1 / 2 ^ n := by simp [pr_unif_eq]

theorem pr_le_num_le (a : ℕ) : ((unif (Str n)).pr fun y => a ≤ num y) ≤ (2 ^ n - a : ℕ) / 2 ^ n := by
  have count := Finset.card_le_card_of_injOn (s := {y : Str n | a ≤ num y}) (t := Finset.Ico a (2 ^ n)) num
    (fun y large => by simpa [num_lt] using large) num_injective.injOn
  rw [Nat.card_Ico] at count
  rw [pr_unif, show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp]
  gcongr

/-- Adding c to a uniform block overflows with probability at most c/2^n. -/
theorem pr_overflow_le (c : ℕ) : ((unif (Str n)).pr fun y => 2 ^ n ≤ num y + c) ≤ c / 2 ^ n :=
  calc _ = (unif (Str n)).pr fun y => 2 ^ n - c ≤ num y := Law.pr_congr _ fun y => by omega
    _ ≤ (2 ^ n - (2 ^ n - c) : ℕ) / 2 ^ n := pr_le_num_le _
    _ ≤ _ := by gcongr; omega

/-- At least a fraction θ of all blocks are at most θ 2^n. -/
theorem le_pr_small {θ : ℝ} (le_one : θ ≤ 1) : θ ≤ (unif (Str n)).pr fun y => num y / 2 ^ n ≤ θ := by
  rcases le_total θ 0 with nonpos | nonneg
  · exact nonpos.trans (Law.pr_nonneg ..)
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  have large : ((unif (Str n)).pr fun y => ¬num y / 2 ^ n ≤ θ) ≤ 1 - θ :=
    calc _ = (unif (Str n)).pr fun y => ⌊θ * 2 ^ n⌋₊ + 1 ≤ num y :=
          Law.pr_congr _ fun y => by rw [not_le, lt_div_iff₀ pos, Nat.add_one_le_iff, Nat.floor_lt (by positivity)]
      _ ≤ (2 ^ n - (⌊θ * 2 ^ n⌋₊ + 1) : ℕ) / 2 ^ n := pr_le_num_le _
      _ ≤ 1 - θ := by
        rcases le_total (2 ^ n) (⌊θ * 2 ^ n⌋₊ + 1) with h | h
        · simpa [Nat.sub_eq_zero_of_le h] using le_one
        · rw [div_le_iff₀ pos, Nat.cast_sub h]
          push_cast
          linarith [Nat.lt_floor_add_one (θ * 2 ^ n)]
  rw [Law.pr_not] at large
  linarith

/-- The values of a uniform permutation at q distinct blocks are within q²/2^n of uniform. -/
theorem close_permutation_values {ι : Type} [Fintype ι] {x : ι → Str n} (distinct : Function.Injective x) {q : ℕ}
    (few : Fintype.card ι ≤ q) : Close (q ^ 2 / 2 ^ n) (law fun (π : Equiv.Perm (Str n)) i => π (x i)) (unif _) := by
  refine (close_perm_comp distinct).mono ?_
  rw [show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp]
  gcongr
  exact_mod_cast (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left few 2)

/-! ## Single bits -/

theorem binDigit_num (x : Str n) (j : ℕ) : binDigit (num x) j = if h : j < n then x ⟨j, h⟩ else 0 := by
  split_ifs with h
  · exact congrFun (bin_num x) ⟨j, h⟩
  · rw [binDigit, Nat.testBit_lt_two_pow ((num_lt x).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]
    rfl

/-- No carry enters the least significant bit. -/
theorem addMod_low (pos : 0 < n) (x y : Str n) : (x ⊞ₙ y) ⟨0, pos⟩ = x ⟨0, pos⟩ + y ⟨0, pos⟩ := by
  have parity (a b : ℕ) : binDigit (a + b) 0 = binDigit a 0 + binDigit b 0 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [binDigit, Nat.add_mod, ha, hb, CharTwo.add_self_eq_zero]
  exact (parity ..).trans (by simp [binDigit_num, pos])

/-- Flipping all the bits of x gives -x - 1. -/
theorem residue_complement (x : Str n) : residue (x + 1) = -residue x - 1 := by
  have total : num (x + 1) + num x + 1 = 2 ^ n := by
    have digit : ∀ b : F2, (b + 1).val + b.val = 1 := by decide
    simpa [num, ← Finset.sum_add_distrib, ← add_mul, digit, Finset.sum_range] using geom_sum_mul_add (1 : ℕ) n
  have zero := congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) total
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add, Nat.cast_one] at zero
  rw [residue, residue]
  linear_combination zero

/-! ## Circuits -/

variable {α : Type} [Bits α] {f g : α → Str n} {s t T : ℕ}

/-- Copying bits and constants takes no gates. -/
theorem _root_.Complexity.IsProj.wiring {β : Type} [Bits β] {f : α → β} (h : IsProj f) : HasCirc f 0 := h.hasCirc

theorem hasCirc_addMod (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun a => f a ⊞ₙ g a) (s + t + 5 * n) :=
  HasCirc.comp₂ (φ := addMod)
    (IsProj.comp_circ (g := fun (y : Str (n + 1)) (j : Fin n) => y j.castSucc) (by fun_prop) (hasCirc_num_add n)) hf hg

theorem hasCirc_subMod (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun a => f a ⊟ₙ g a) (s + t + 7 * n) := by
  have ones : HasCirc (fun _ : α => (1 : Str n)) 0 := (IsProj.const _).hasCirc
  refine (((hasCirc_addMod (hf.add ones) hg).add ones).congr fun a => residue_injective ?_).mono (by simp; omega)
  simp only [residue_complement, residue_addMod, residue_subMod]
  ring

@[fun_prop] theorem isProj_halve : IsProj (halve (n := n)) := by
  have shift : halve (n := n) = fun x j => if h : j.val + 1 < n then x ⟨j + 1, h⟩ else 0 := by
    funext x j
    rw [← binDigit_num, halve, bin, binDigit, binDigit, Nat.testBit_add_one]
  rw [shift]
  refine .pi fun j => ?_
  split_ifs <;> fun_prop

/-! ## The mixed cipher -/

theorem mixedCipher_bijective (P : Equiv.Perm (Str n)) (key : Str n × Str n) : Function.Bijective (mixedCipher P key) :=
  ((Equiv.addRight key.1).trans (P.trans (addModEquiv key.2))).bijective

/-- The related key (k ⊕ d, k' ⊞ d'). -/
def shiftKey (d : Str n × Str n) : Equiv.Perm (Str n × Str n) := (Equiv.addRight d.1).prodCongr (addModEquiv d.2)

theorem shiftKey_comm (d key : Str n × Str n) : shiftKey d key = shiftKey key d :=
  Prod.ext (add_comm ..) (addMod_comm ..)

/-- Whoever can encrypt under a key can encrypt under every related key. -/
theorem mixedCipher_shiftKey (P : Str n → Str n) (d key : Str n × Str n) (x : Str n) :
    mixedCipher P (shiftKey d key) x = mixedCipher P key (x + d.1) ⊞ₙ d.2 := by
  show P (x + (key.1 + d.1)) ⊞ₙ (key.2 ⊞ₙ d.2) = P (x + d.1 + key.1) ⊞ₙ key.2 ⊞ₙ d.2
  rw [addMod_assoc, add_right_comm, add_assoc]

theorem hasCirc_mixedCipher {P : Str n → Str n} (hP : HasCirc P T) :
    HasCirc (fun p : (Str n × Str n) × Str n => mixedCipher P p.1 p.2) (T + 6 * n) := by
  have input := IsProj.id (α := (Str n × Str n) × Str n)
  exact (hasCirc_addMod (hP.comp (input.snd.wiring.add input.fst.fst.wiring))
    input.fst.snd.wiring).mono (by simp; omega)

end OwnKey
