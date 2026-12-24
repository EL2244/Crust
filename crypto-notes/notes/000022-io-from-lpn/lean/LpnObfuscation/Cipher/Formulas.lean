import LpnObfuscation.General.Demands
import Shared.Complexity.Circuit.Majority

/-! # Shallow formulas for sums and majorities -/

noncomputable section
namespace LpnObfuscation.HasFormula
open Complexity Finset

variable {X Y ι : Type} [Bits X] [Bits Y] {s d ρ : ℕ}

theorem congr {f g : X → F2} (h : HasFormula f s d) (e : ∀ x, g x = f x) : HasFormula g s d := funext e ▸ h

theorem of_proj {f : X → F2} (h : IsProj f) : HasFormula f 1 0 := .input (h ())

theorem const (c : F2) : HasFormula (fun _ : X => c) 1 d := (of_proj (.const c)).mono le_rfl d.zero_le

theorem sum (T : Finset ι) {f : ι → X → F2} (h : ∀ i ∈ T, HasFormula (f i) s d) :
    HasFormula (fun x => ∑ i ∈ T, f i x) (#T * s + 1) d := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const 0
  | insert a T ha ih =>
    simp only [sum_insert ha, card_insert_of_notMem ha]
    exact ((h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono (le_of_eq (by ring)) le_rfl

/-- Substituting a formula of size `t` without products for each input bit. -/
theorem comp {g : Y → F2} (hg : HasFormula g s d) {f : X → Y} {t : ℕ} (ht : 0 < t)
    (hf : ∀ j, HasFormula (fun x => bit j (f x)) t 0) : HasFormula (fun x => g (f x)) (s * t) d := by
  induction hg with
  | input h =>
    rw [one_mul]
    rcases h with ⟨j, rfl⟩ | ⟨c, rfl⟩
    exacts [hf j, (const c).mono ht le_rfl]
  | add _ _ a b => exact (a.add b).mono (add_mul ..).ge le_rfl
  | mul _ _ a b => exact (a.mul b).mono (add_mul ..).ge le_rfl
  | mono _ hs hd a => exact a.mono (Nat.mul_le_mul_right _ hs) hd

/-- A function of one bit needs no product. -/
theorem unary {f : X → F2} (h : HasFormula f s d) (φ : F2 → F2) : HasFormula (fun x => φ (f x)) (1 + s) d := by
  rcases F2.eq_zero_or_one (φ 0 + φ 1) with e | e
  · exact ((const (φ 0)).mono (by omega) le_rfl).congr fun x => by rw [F2.apply_eq φ, e, zero_mul, add_zero]
  · exact ((const (φ 0)).add h).congr fun x => by rw [F2.apply_eq φ, e, one_mul]

/-- Any function of the number of ones among `2 ^ ρ` bits has multiplicative depth `ρ`: sum over the possible numbers
of ones in the first half. -/
theorem count {f : ι → X → F2} (h : ∀ i, HasFormula (f i) s d) (hs : 0 < s) (T : Finset ι) (hT : #T ≤ 2 ^ ρ)
    (φ : ℕ → F2) : HasFormula (fun x => φ (∑ i ∈ T, (f i x).val)) (2 ^ (ρ + 2) ^ 2 * s) (d + ρ) := by
  classical
  induction ρ generalizing T φ with
  | zero =>
    have size : 1 + s ≤ 2 ^ (0 + 2) ^ 2 * s := by norm_num; omega
    obtain hT | hT : #T = 0 ∨ #T = 1 := by omega
    · obtain rfl := card_eq_zero.1 hT
      exact (const (φ 0)).mono (by omega) le_rfl
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hT
      simpa only [sum_singleton] using ((h i).unary fun b => φ b.val).mono size (add_zero d).ge
  | succ ρ ih =>
    obtain ⟨A, sub, hA⟩ := exists_subset_card_eq (min_le_left #T (2 ^ ρ))
    have hB : #(T \ A) ≤ 2 ^ ρ := by rw [card_sdiff_of_subset sub]; omega
    have cases := sum (range (2 ^ ρ + 1)) fun k _ =>
      (ih A (by omega) fun a => if a = k then 1 else 0).mul (ih (T \ A) hB fun b => φ (k + b))
    refine (cases.mono ?_ le_rfl).congr fun x => ?_
    · have pos : 0 < 2 ^ (ρ + 2) ^ 2 * s := by positivity
      have one : 1 ≤ 2 ^ ρ := Nat.two_pow_pos ρ
      rw [card_range, show 2 ^ (ρ + 1 + 2) ^ 2 * s = 32 * 2 ^ ρ * (2 ^ ρ * (2 ^ (ρ + 2) ^ 2 * s)) by ring]
      generalize 2 ^ (ρ + 2) ^ 2 * s = S at pos
      have := Nat.mul_le_mul_right S one
      exact le_trans (by linarith) (Nat.mul_le_mul_right _ (show 32 ≤ 32 * 2 ^ ρ by omega))
    · have few : ∑ i ∈ A, (f i x).val ≤ #A := by
        simpa using sum_le_sum (s := A) fun i _ => Nat.le_of_lt_succ (ZMod.val_lt (f i x))
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
      rw [ite_eq_left (by omega), add_comm, sum_sdiff sub]

/-- The majority of at most `2 ^ ρ` bits adds `ρ` to the multiplicative depth. -/
theorem majority [Fintype ι] {f : ι → X → F2} (h : ∀ i, HasFormula (f i) s d) (hι : Fintype.card ι ≤ 2 ^ ρ)
    (hs : 0 < s := by positivity) :
    HasFormula (fun x => Complexity.majority (f · x)) (2 ^ (ρ + 2) ^ 2 * s) (d + ρ) :=
  (count h hs univ hι fun k => if Fintype.card ι < 2 * k then 1 else 0).congr fun x => by
    have val : ∀ b : F2, b.val = if b = 1 then 1 else 0 := by decide
    simp only [Complexity.majority, card_filter, ← val]

end LpnObfuscation.HasFormula
