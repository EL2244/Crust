import ShannonKEM.Background.UniformVectors
import ShannonKEM.Background.CloseRates
import ShannonKEM.Background.KeepTactic
/-! The noise bits are the inner products of a vector of the sender with the vectors of the key. Their
distribution is studied by building the sender's vector from zero (`start`), with one uniform further
error at a time (`step`). -/
noncomputable section
namespace ShannonKEM.Basic
open Classical Counting
variable {κ ι : Type} [Fintype κ] {j t : ℕ}
/-- A sum over the vectors of weight `t`, as a sum over all vectors. -/
theorem sum_word [DecidableEq κ] (G : (κ → Bit) → ℚ) : (∑ f : OfWeight κ t, G f.1) = ∑ f : κ → Bit, ind ((cn fun x => f x = 1) = t) * G f :=
  Fintype.sum_of_injective (fun e : OfWeight κ t => e.1) Subtype.val_injective _ _
    (fun e q => by rw [ind_neg (p := cn _ = t) fun z => q ⟨⟨e, z⟩, rfl⟩, zero_mul])
    fun e => by rw [ind_pos (p := cn _ = t) e.2, one_mul]
/-- Changing one entry of `f` changes one term of the sum. -/
theorem sum_set [DecidableEq κ] {R : Type} [CommRing R] {Z : Type} (G : κ → Z → R) (f : κ → Z) (x z) : (∑ y, G y (Function.update f x z y)) + G x (f x) = (∑ y, G y (f y)) + G x z := by
  have rest : ∑ y ∈ {x}ᶜ, G y (Function.update f x z y) = ∑ y ∈ {x}ᶜ, G y (f y) :=
    Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (by simpa using hy)]
  simp only [Fintype.sum_eq_add_sum_compl x, Function.update_self, rest]
  ring
theorem ch_pos (n : ℕ) : ∀ j, j ≤ n → (0 : ℚ) < Nat.choose n j := fun _ h => Nat.cast_pos.2 (Nat.choose_pos h)
/-- A uniform vector of weight `j + 1` is one of weight `j` with a uniform further one. So a bound
`Ψ` on the mean of `Φ` after one more one carries over to the means over all vectors. -/
theorem step [DecidableEq κ] {Φ Ψ : (κ → Bit) → ℚ} (hj : j < Nat.card κ) (h : ∀ f : OfWeight κ j, (∑ x, ind (f.1 x = 0) * Φ (Function.update f.1 x 1)) ≤ (Nat.card κ - j) * Ψ f.1) :
    (avg fun f : OfWeight κ (j + 1) => Φ f.1) ≤ avg fun f : OfWeight κ j => Ψ f.1 := by
  have e : (j + 1) * (∑ f : OfWeight κ (j + 1), Φ f.1) = ∑ f : OfWeight κ j, ∑ x, ind (f.1 x = 0) * Φ (Function.update f.1 x 1) := by
    have ones (f : OfWeight κ (j + 1)) : (j + 1) * Φ f.1 = ∑ x, ind (f.1 x = 1) * Φ f.1 := by
      rw [← Finset.sum_mul, (wt_iff f.1).1 f.2, Nat.cast_succ]
    rw [Finset.mul_sum, Fintype.sum_congr _ _ ones, Finset.sum_comm]
    refine Eq.trans (Fintype.sum_congr _ _ fun x => ?_) Finset.sum_comm
    have flip : Function.Involutive fun f : κ → Bit => Function.update f x (f x + 1) := fun f => by
      simp [add_assoc, CharTwo.add_self_eq_zero]
    rw [sum_word fun f => ind (f x = 1) * Φ f, sum_word fun f => ind (f x = 0) * Φ (Function.update f x 1),
      ← flip.bijective.sum_comp]
    refine Fintype.sum_congr _ _ fun f => ?_
    rw [Function.update_self]
    rcases F01 (f x) with q | q
    · have := sum_set (fun _ z => ind (z = (1 : Bit))) f x 1
      rw [q, ind_neg (by decide), ind_pos rfl, ← cn_eq, ← cn_eq, Rat.add_zero, ← Nat.cast_add_one, Rat.natCast_inj] at this
      rw [q, show (0 : Bit) + 1 = 1 from rfl, this, ind_congr Nat.add_right_cancel_iff, ind_pos rfl, ind_pos rfl]
    · rw [q, ind_neg (p := (1 : Bit) + 1 = 1) (by decide), ind_neg (p := (1 : Bit) = 0) (by decide)]; simp only [Rat.zero_mul, Rat.mul_zero]
  have s := Finset.sum_le_sum (s := .univ) fun i _ => h i
  rw [← e, ← Finset.mul_sum] at s
  have p := ch_pos (Nat.card κ) j (by omega)
  have p' := ch_pos (Nat.card κ) (j + 1) hj
  have r := cast_choose_succ (Nat.card κ) j
  rw [avg_def, avg_def, card_ch, card_ch, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ p' p]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_add_one_pos j)
  linear_combination mul_le_mul_of_nonneg_left s p.le - (∑ f : OfWeight κ j, Ψ f.1) * r
/-- There is a vector of every weight up to the length. -/
theorem word_ne (h : t ≤ Nat.card κ) : Nonempty (OfWeight κ t) :=
  (Nat.card_pos_iff.1 (by rw [card_ofWeight]; exact Nat.choose_pos h)).1
/-- The only vector of weight 0 is zero. -/
theorem start (Φ : (κ → Bit) → ℚ) : (avg fun f : OfWeight κ 0 => Φ f.1) ≤ Φ fun _ => 0 := by
  have := word_ne (κ := κ) (Nat.zero_le _)
  refine avg_le_const fun f => le_of_eq (congrArg Φ (funext fun x => ne1 fun q => ?_))
  have := Finset.single_le_sum (fun y _ => ind_nonneg (f.1 y = 1)) (Finset.mem_univ x)
  rw [(wt_iff f.1).1 f.2, ind_pos q] at this
  exact absurd this (by norm_num)
/-- For `0 ≤ d ≤ 1`, the terms of `(1 + d) ^ m` beyond the linear one add up to at most
`d² (2 ^ m - 1 - m)`. -/
theorem two_le {d : ℚ} (h : 0 ≤ d) (h' : d ≤ 1) : ∀ m : ℕ, (0 : ℚ) ≤ 2 ^ m - 1 - m ∧ (1 + d) ^ m ≤ 1 + m * d + d * d * (2 ^ m - 1 - m)
  | 0 => by simp
  | m + 1 => by
    obtain ⟨a, b⟩ := two_le h h' m
    have m0 := Rat.natCast_nonneg (a := m)
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 + d by keep h; lin)
    have e := mul_le_mul_of_nonneg_left h' (Rat.mul_nonneg (mul_self_nonneg d) a)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    generalize (2 : ℚ) ^ m = Y at *; generalize (1 + d) ^ m = Z at *
    keep a m0 c e; constructor <;> lin

variable (a : ι → κ → Bit)
/-- The multiplicity of the position `x`: the number of the vectors `a i` that have a one there. -/
def mu (x : κ) : ℕ := cn fun i => a i x = 1
/-- The weight of the noise for the vector `f`: the number of the vectors `a i` whose inner product
with `f` is 1. -/
def noiseWeight (f : κ → Bit) : ℕ := cn fun i => a i ⬝ᵥ f = 1
end ShannonKEM.Basic
