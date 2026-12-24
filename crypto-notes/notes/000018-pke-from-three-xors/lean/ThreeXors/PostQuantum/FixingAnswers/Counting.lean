import Shared.Complexity.Circuit.Gates
import Shared.Probability.Basic

/-! # Counting circuits

The union bounds of this folder run over circuits, programs and names of gates. We count each of these by the number of
bits that it takes to write one down. Any polynomial bound would do, so the estimates are crude. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity

/-- The type α has at most 2^b elements. -/
structure Few (α : Type) (b : ℕ) : Prop where
  finite : Finite α
  card_le : Nat.card α ≤ 2 ^ b

namespace Few
variable {α β : Type} {a b : ℕ}

theorem mono (h : Few α a) (le : a ≤ b) : Few α b := ⟨h.finite, h.card_le.trans (Nat.pow_le_pow_right two_pos le)⟩

/-- An element can be written down as its image under an injection. -/
theorem of_injective (h : Few β b) (f : α → β) (hf : Function.Injective f) : Few α b :=
  have := h.finite
  ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans h.card_le⟩

/-- Elements can be written in unary. -/
theorem of_card_le [Finite α] (h : Nat.card α ≤ b + 1) : Few α b := ⟨inferInstance, h.trans Nat.lt_two_pow_self⟩

/-- A pair is written as its two components. -/
theorem prod (h : Few α a) (h' : Few β b) : Few (α × β) (a + b) := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_prod, pow_add]
  exact Nat.mul_le_mul h.card_le h'.card_le

/-- So is a dependent pair. -/
theorem sigma {γ : α → Type} (h : Few α a) (h' : ∀ x, Few (γ x) b) : Few (Σ x, γ x) (a + b) := by
  have := h.finite
  have := Fintype.ofFinite α
  have := fun x => (h' x).finite
  refine ⟨inferInstance, ?_⟩
  calc Nat.card (Σ x, γ x) = ∑ x, Nat.card (γ x) := Nat.card_sigma
    _ ≤ ∑ _x : α, 2 ^ b := Finset.sum_le_sum fun x _ => (h' x).card_le
    _ = Nat.card α * 2 ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h.card_le
    _ = 2 ^ (a + b) := (pow_add ..).symm

/-- A function is written as the list of its values. -/
theorem pi (h : Few α a) (ι : Type) [Finite ι] : Few (ι → α) (Nat.card ι * a) := by
  have := h.finite
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_fun, pow_mul']
  exact Nat.pow_le_pow_left h.card_le _

/-- One more bit says whether there is an element at all. -/
theorem option (h : Few α a) : Few (Option α) (a + 1) := by
  have := h.finite
  refine ⟨inferInstance, ?_⟩
  have := h.card_le
  have := Nat.two_pow_pos a
  rw [Finite.card_option, pow_succ]
  omega

/-- A list of at most n elements is written as n optional elements. -/
theorem lists (h : Few α a) (n : ℕ) : Few {l : List α // l.length ≤ n} (n * (a + 1)) := by
  have tuples : Few (Fin n → Option α) (n * (a + 1)) := (h.option.pi (Fin n)).mono (by rw [Nat.card_fin])
  refine tuples.of_injective (fun l i => l.1[i.1]?) fun l l' same => Subtype.ext (List.ext_getElem? fun i => ?_)
  by_cases hi : i < n
  · exact congrFun same ⟨i, hi⟩
  · rw [List.getElem?_eq_none (l.2.trans (not_lt.1 hi)), List.getElem?_eq_none (l'.2.trans (not_lt.1 hi))]

end Few

/-- The maps that have an ordinary circuit of size s. -/
abbrev SmallMap (X Y : Type) [Bits X] [Bits Y] (s : ℕ) : Type := {f : X → Y // HasCirc f s}

/-- A circuit is given by an operation and two wires for each gate, and a wire for each output. -/
theorem few_circuits (X Y : Type) [Bits X] [Bits Y] (s : ℕ) :
    Few (Gates (Idx X) (Idx Y) s) (4 * s + (2 * s + len Y) * (len X + s + 1)) := by
  have wires : Few (Idx X ⊕ F2 ⊕ Fin s) (len X + s + 1) := .of_card_le <| by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_fin, len]
    omega
  have bits : Few F2 1 := .of_card_le (Nat.card_zmod 2).le
  have parts :=
    (((bits.pi F2).pi F2).pi (Fin s)).prod ((wires.pi (Fin s)).prod ((wires.pi (Fin s)).prod (wires.pi (Idx Y))))
  rw [Nat.card_zmod, Nat.card_fin, show Nat.card (Idx Y) = len Y from rfl] at parts
  refine (parts.of_injective (fun C : Gates (Idx X) (Idx Y) s => (C.op, C.left, C.right, C.out)) ?_).mono
    (le_of_eq (by ring))
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ same
  cases same
  rfl

/-- A map with a circuit of size s, and with O(s) inputs and outputs, is written in O(s²) bits. -/
theorem few_smallMaps {X Y : Type} [Bits X] [Bits Y] [Faithful Y] {s : ℕ} (hX : len X ≤ 3 * s) (hY : len Y ≤ s) :
    Few (SmallMap X Y s) (22 * s ^ 2) := by
  choose C computes using fun f : SmallMap X Y s => hasCirc_iff_gates.1 f.2
  refine ((few_circuits X Y s).of_injective C fun f g same => ?_).mono ?_
  · exact Subtype.ext (funext fun x => Faithful.inj (by rw [← computes f, ← computes g, same]))
  · have product : (2 * s + len Y) * (len X + s + 1) ≤ 3 * s * (4 * s + 1) := Nat.mul_le_mul (by omega) (by omega)
    have square : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
    nlinarith

/-- A gap by a factor 1 + 1/n grows to a factor 2^m in the power n m. -/
theorem pow_mul_two_pow_le {x y : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 ≤ x) (gap : x * (1 + 1 / n) ≤ y) (m : ℕ) :
    x ^ (n * m) * 2 ^ m ≤ y ^ (n * m) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have doubles : (2 : ℝ) ≤ (1 + 1 / n) ^ n := by
    have bernoulli := one_add_mul_le_pow (a := (1 / n : ℝ)) (by linarith [one_div_pos.2 pos]) n
    rw [mul_one_div, div_self pos.ne'] at bernoulli
    linarith
  calc x ^ (n * m) * 2 ^ m ≤ x ^ (n * m) * ((1 + 1 / n) ^ n) ^ m := by gcongr
    _ = (x * (1 + 1 / n)) ^ (n * m) := by rw [mul_pow, ← pow_mul]
    _ ≤ y ^ (n * m) := by gcongr

end ThreeXors.PostQuantum.FixingAnswers
