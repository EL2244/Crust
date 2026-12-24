import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor
import Foundations.Circuit.Select
import Foundations.Prob.Characters

/-! # Circuits of size 2^O(τ)

The reduction may loop over any 2^τ values, and may compute any function of τ bits from its table. It also looks up
bits of keys, takes majorities and selects from lists. Each of these operations adds a constant to the exponent. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

variable {α β γ ι : Type} [Bits α] [Bits β] [Bits γ] [Fintype ι] {τ a b : ℕ}

/-- f has a circuit of size 2^(c τ). Very small τ are disregarded. -/
def Small (τ c : ℕ) (f : α → β) : Prop := 16 ≤ 2 ^ τ → HasCirc f ((2 ^ τ) ^ c)

/-- The majority of some bits. -/
def most (x : ι → F2) : F2 := if ∑ i, sign (x i) < 0 then 1 else 0

theorem most_eq {x : ι → F2} {c : F2} (h : 0 < sign c * ∑ i, sign (x i)) : most x = c := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · rw [F2.sign_zero] at h
    exact ite_eq_right (not_lt.2 (by linarith))
  · rw [F2.sign_one] at h
    exact ite_eq_left (by linarith)

theorem pow_add_pow_le {Z : ℕ} (h : 16 ≤ Z) : Z ^ a + Z ^ b ≤ Z ^ (max a b + 1) := by
  have := Nat.pow_le_pow_right (show 0 < Z by omega) (le_max_left a b)
  have := Nat.pow_le_pow_right (show 0 < Z by omega) (le_max_right a b)
  have := Nat.mul_le_mul_left (Z ^ max a b) h
  rw [pow_succ]
  omega

namespace Small

theorem mono {f : α → β} (h : Small τ a f) (le : a ≤ b) : Small τ b f := fun big =>
  (h big).mono (Nat.pow_le_pow_right (Nat.two_pow_pos τ) le)

theorem proj {f : α → β} (h : IsProj f) : Small τ 0 f := fun _ => h.hasCirc

theorem comp {g : β → γ} {f : α → β} (hg : Small τ a g) (hf : Small τ b f) : Small τ (max a b + 1) fun x => g (f x) :=
  fun big => ((hg big).comp (hf big)).mono (pow_add_pow_le big)

theorem pair {f : α → β} {g : α → γ} (hf : Small τ a f) (hg : Small τ b g) : Small τ (max a b + 1) fun x => (f x, g x) :=
  fun big => ((hf big).prodMk (hg big)).mono (pow_add_pow_le big)

theorem pi {f : α → ι → β} (few : Fintype.card ι ≤ 2 ^ τ) (h : ∀ i, Small τ a fun x => f x i) : Small τ (a + 1) f := fun big =>
  (HasCirc.pi_const (δ := fun _ => β) fun i => h i big).mono (by rw [pow_succ']; exact Nat.mul_le_mul_right _ few)

/-- Any function of τ bits. -/
theorem table [Faithful β] [Fintype β] {f : α → β} (h : Small τ a f) (g : β → γ) (short : len β ≤ τ) (short' : len γ ≤ τ) :
    Small τ (max 3 a + 1) fun x => g (f x) := by
  refine comp (a := 3) (fun big => (HasCirc.table g).mono ?_) h
  have := τ.lt_two_pow_self
  have := Nat.mul_le_mul_left (2 ^ τ) big
  exact (Nat.mul_le_mul (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos short))
    (show _ ≤ 2 ^ τ * 2 ^ τ by omega)).trans_eq (by ring)

/-- Reading a key at a position. -/
theorem lookup {v : ℕ} {x : α → V v → F2} {j : α → V v} (short : v ≤ τ) (hx : IsProj x) (hj : IsProj j) :
    Small τ 3 fun w => x w (j w) := fun big => by
  refine (HasCirc.lookup (s := 0) (t := 0) hx.hasCirc hj.hasCirc).mono ?_
  have := τ.lt_two_pow_self
  have := Nat.mul_le_mul_left (2 ^ τ) big
  have card : Fintype.card (V v) ≤ 2 ^ τ := by simpa using Nat.pow_le_pow_right two_pos short
  rw [Nat.zero_add]
  exact (Nat.mul_le_mul card (show _ ≤ 2 ^ τ * 2 ^ τ by simp only [len_fun, len_F2, Fintype.card_fin]; omega)).trans_eq (by ring)

theorem most {f : α → ι → F2} (few : Fintype.card ι ≤ 2 ^ τ) (h : ∀ i, Small τ a fun x => f x i) :
    Small τ (max 3 (a + 1) + 1) fun x => Recovery.most (f x) := by
  refine comp (a := 3) (g := Recovery.most) (fun big => ?_) (pi few h)
  have count (x : ι → F2) : ∑ i, sign (x i) = Fintype.card ι - 2 * (#{i | x i = 1} : ℝ) := by
    have (c : F2) : sign c = 1 - 2 * if c = 1 then 1 else 0 := by unfold sign; split_ifs <;> norm_num
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
  refine ((Prediction.symm (s := 0) (b := fun i (x : ι → F2) => x i) (fun i => IsProj.hasCirc (by fun_prop))
    (fun n => if (Fintype.card ι : ℝ) - 2 * n < 0 then 1 else 0) _ fun _ => rfl).mono ?_).congr fun x => by
      simp only [Recovery.most, count]
  have a := Nat.mul_le_mul few (show 0 + 3 * (Fintype.card ι + 1) + 2 ≤ 2 ^ τ * 4 by omega)
  have b := Nat.mul_le_mul_left (2 ^ τ * 2 ^ τ) big
  have c := Nat.mul_pos (Nat.two_pow_pos τ) (Nat.two_pow_pos τ)
  rw [← mul_assoc] at a
  rw [pow_succ, sq]
  omega

theorem all {f : α → ι → F2} (few : Fintype.card ι ≤ 2 ^ τ) (h : ∀ i, Small τ a fun x => f x i) :
    Small τ (max 1 (a + 1) + 1) fun x => if ∀ i, f x i = 1 then (1 : F2) else 0 := by
  refine comp (a := 1) (g := fun x : ι → F2 => if ∀ i, x i = 1 then (1 : F2) else 0) (fun _ => ?_) (pi few h)
  exact ((HasCirc.prod (s := 0) univ (f := fun i (x : ι → F2) => x i) fun i _ => IsProj.hasCirc (by fun_prop)).mono
    (by simpa using few)).congr fun x => F2.prod_eq_ite _ _ (by simp)

end Small

/-- Selecting a marked entry of a list. -/
theorem exists_selector (ι β : Type) [Fintype ι] [Bits β] [Zero β] (few : Fintype.card ι ≤ 2 ^ τ) (short : len β ≤ 2 ^ τ) :
    ∃ select : (ι → F2) × (ι → β) → β, Small τ 3 select ∧ ∀ w i, w.1 i = 1 → ∃ j, w.1 j = 1 ∧ select w = w.2 j := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨select, circuit, first⟩ := exists_hasCirc_first (s := 0) (t := 0) (p := fun j (w : (ι → F2) × (ι → β)) => w.1 (e j))
    (φ := fun j w => w.2 (e j)) (fun j => IsProj.hasCirc (by fun_prop)) fun j => IsProj.hasCirc (by fun_prop)
  refine ⟨select, fun big => circuit.mono ?_, fun w i hi => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ τ) big
    exact (Nat.mul_le_mul few (show _ ≤ 2 ^ τ * 2 ^ τ by omega)).trans_eq (by ring)
  · obtain ⟨j, marked, least⟩ := wellFounded_lt.has_min {j | w.1 (e j) = 1} ⟨e.symm i, by simpa using hi⟩
    exact ⟨e j, marked, first w j marked fun l lt hl => least l hl lt⟩

end NearLinearGoldreich.Recovery
