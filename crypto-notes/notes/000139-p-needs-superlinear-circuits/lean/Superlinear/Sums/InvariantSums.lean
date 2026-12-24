import Superlinear.Sums.ArraySums
import Superlinear.Sums.ModOne

/-! # Invariant sums, and what it would mean to halve them (Section 8.1)

An invariant sum is an array count that reads an input and a *scale* `τ`, added over all scales with the weights
`2 ^ (-τ)`. The scale allows one sum to contain terms with different powers of 1/2.

The definition is a little simpler than the paper's. We keep track only of the total size, that is, the size of the
circuit times the number of sites. The paper also counts the input bits that a site reads, whereas here a site may read
them all and (Halving) asks that the whole input be short. And we allow the scale 0, which only adds an integer. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G K X X' γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits X] [Bits X']

/-- **Definition 8.1.** `F` is the value of an invariant sum with scales of `w` bits, `2 ^ k` sites and a total size of
at most `S`. The paper calls `count` its partition function. The map `β` embeds the sites in the translations of the
input, so that sums with different numbers of sites can read the same input. -/
def IsInvariantSum (A : Translations G X) (w k S : ℕ) (F : X → ℝ) : Prop :=
  ∃ (β : Word k →+ G) (count : X × Word w → ℝ) (s : ℕ), Function.Injective β ∧ s * 2 ^ k ≤ S ∧
    IsArrayCount ((A.restrict β).prod (common _ _)) count s ∧ ∀ x, F x = ∑ τ, count (x, τ) / 2 ^ num τ

/-- **(Halving)**, with the constants `a` and `c` (the paper's `A`). An invariant sum with `2 ^ (k + a)` sites and the
total size `2 ^ (σ + 1)` splits into at most `c` sums, each with `2 ^ k` sites and the total size `2 ^ σ`, modulo 1 and
up to `2 ^ (-k)`.

The input is an array of `2 ^ K` words of `d` bits, and a scale has `w` bits. Halving is asked for only under two
conditions: the input, and `w` bits for each pair of sites, are small beside the total size, and the scales go well
beyond it. -/
def Halving (a c : ℕ) : Prop :=
  ∀ (K d w k σ : ℕ) (F : (Word K → Word d) → ℝ), c * (2 ^ K * d + w * 4 ^ k) ≤ 2 ^ σ → σ + c ≤ w →
    IsInvariantSum (arrays _ _) w (k + a) (2 ^ (σ + 1)) F →
    Splits (IsInvariantSum (arrays _ _) w k (2 ^ σ)) c (1 / 2 ^ k) (fun _ => True) F

theorem two_pow_le_card [Fintype G] {k : ℕ} {β : Word k →+ G} (h : Function.Injective β) :
    2 ^ k ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective β h

/-! ## Operations on an invariant sum

The rules for array counts apply at each scale. The cost is at most what the operation takes at one site, times the
number of all translations `G`. -/

namespace IsInvariantSum
variable {A : Translations G X} {w k S S' s t : ℕ} {F : X → ℝ}

theorem mono (h : IsInvariantSum A w k S F) (le : S ≤ S') : IsInvariantSum A w k S' F :=
  let ⟨β, count, s, injective, size, rest⟩ := h
  ⟨β, count, s, injective, size.trans le, rest⟩

/-- A subgroup of a subgroup is a subgroup. -/
theorem of_restrict {α : K →+ G} (injective : Function.Injective α) (h : IsInvariantSum (A.restrict α) w k S F) :
    IsInvariantSum A w k S F :=
  let ⟨β, count, s, injective', rest⟩ := h
  ⟨α.comp β, count, s, injective.comp injective', rest⟩

variable [Fintype G] [DecidableEq G]

/-- Changing the input in a way that commutes with translations. -/
theorem comp {B : Translations G X'} {g : X' → X} (h : IsInvariantSum A w k S F) (hg : HasCirc g t)
    (commutes : ∀ a x, g (B.act a x) = A.act a (g x)) :
    IsInvariantSum B w k (S + t * Fintype.card G) fun x => F (g x) := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := h
  have changed : IsArrayCount ((B.restrict β).prod (common _ (Word w))) (fun p => count (g p.1, p.2)) (s + t) :=
    isCount.comp (g := fun p : X' × Word w => (g p.1, p.2)) (by gates) fun a p => by simp [commutes]
  refine ⟨β, _, _, injective, ?_, changed, fun x => value _⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add size (Nat.mul_le_mul_left _ (two_pow_le_card injective))

/-- Multiplying by an array count that has a site for every translation. -/
theorem mul {C : X → ℝ} (h : IsInvariantSum A w k S F) (hC : IsArrayCount A C t) :
    IsInvariantSum A w k (S + (t + 4) * Fintype.card G) fun x => C x * F x := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := h
  obtain ⟨I, _, _, site, -⟩ := exists_cosets injective
  have sites : Fintype.card G = Fintype.card I * Fintype.card (Word k) := by
    rw [← Fintype.card_congr site, Fintype.card_prod]
  have factor : IsArrayCount ((A.restrict β).prod (common _ (Word w))) (fun p => C p.1) _ :=
    (hC.restrict injective sites).comp (Circ.fst Circ.id) fun _ _ => rfl
  refine ⟨β, _, _, injective, ?_, factor.mul isCount, fun x => by simp only [value, mul_sum, mul_div_assoc]⟩
  have fewer := two_pow_le_card injective
  rw [sites, card_word] at fewer ⊢
  linarith

/-- Summing over an array. -/
theorem sum [Strings γ] [Fintype γ] {F : X × (G → γ) → ℝ} (h : IsInvariantSum (A.withArray γ) w k S F) :
    IsInvariantSum A w k (S + len γ * Fintype.card G) fun x => ∑ Y, F (x, Y) := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := h
  obtain ⟨I, _, _, site, cosets⟩ := exists_cosets injective
  have grouped : IsArrayCount (((A.restrict β).prod (common _ (Word w))).withArray (I → γ))
      (fun p => count ((p.1.1, byCosets site γ p.2), p.1.2)) (s + 0) :=
    isCount.comp (by gates [byCosets_wiring (γ := γ) site]) fun a p => by simp [byCosets_shift cosets]
  refine ⟨β, _, _, injective, ?_, grouped.sum, fun x => ?_⟩
  · rw [← Fintype.card_congr site]
    lengths
    linarith
  · simp only [value, Finset.sum_div]
    rw [← (byCosets site γ).sum_comp, sum_comm]

/-- Summing over a string that all sites have in common. -/
theorem sum_common [Strings γ] [Fintype γ] {F : X × γ → ℝ} (h : IsInvariantSum (A.prod (common G γ)) w k S F) :
    IsInvariantSum A w k (S + (Fintype.card G * (2 * len γ + 1) + len γ + 2) * Fintype.card G)
      fun x => ∑ y, F (x, y) := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := h
  have reordered : IsArrayCount (((A.restrict β).prod (common _ (Word w))).prod (common _ γ))
      (fun p => count ((p.1.1, p.2), p.1.2)) (s + 0) := isCount.comp (by gates) fun _ _ => rfl
  refine ⟨β, _, _, injective, ?_, reordered.sum_common, fun x => ?_⟩
  · have fewer := two_pow_le_card injective
    calc _ = s * 2 ^ k + (2 ^ k * (2 * len γ + 1) + len γ + 2) * 2 ^ k := by rw [card_word]; ring
      _ ≤ _ := by gcongr
  · simp only [value, Finset.sum_div]
    rw [sum_comm]

/-- The scale can be shortened from `w'` bits to `w` bits. Each scale that is dropped has a count of at most `2 ^ S` and
a weight of at most `2 ^ (-2 ^ w)`. -/
theorem truncate {w' : ℕ} (h : IsInvariantSum A w' k S F) (le : w ≤ w') :
    ∃ F', IsInvariantSum A w k S F' ∧ ∀ x, |F x - F' x| ≤ 2 ^ w' * (2 ^ S / 2 ^ 2 ^ w) := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := h
  have padded : IsArrayCount ((A.restrict β).prod (common _ (Word w))) (fun p => count (p.1, bin w' (num p.2))) s :=
    isCount.comp (g := fun p : X × Word w => (p.1, bin w' (num p.2))) (t := 0) (by gates) fun _ _ => rfl
  refine ⟨_, ⟨β, _, s, injective, size, padded, fun _ => rfl⟩, fun x => ?_⟩
  let term (τ : ℕ) := count (x, bin w' τ) / 2 ^ τ
  have all : F x = ∑ τ ∈ range (2 ^ w'), term τ :=
    (value x).trans ((sum_congr rfl fun τ _ => by simp only [term, Complexity.bin_num]).trans (sum_num term))
  have small (τ : ℕ) (large : 2 ^ w ≤ τ) : |term τ| ≤ 2 ^ S / 2 ^ 2 ^ w := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ τ)]
    exact div_le_div₀ (by positivity) ((isCount.height _).mono (by simpa using size)).2 (by positivity)
      (pow_le_pow_right₀ (by norm_num) large)
  show |F x - ∑ τ : Word w, term (num τ)| ≤ _
  rw [all, sum_num term, ← sum_range_add_sum_Ico term (two_pow_le le), add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun τ hτ => small τ (mem_Ico.1 hτ).1).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  gcongr
  exact_mod_cast Nat.sub_le _ _

end IsInvariantSum
end Superlinear
