import CliqueToHypergraph.Circuits.Random

/-!
# Polynomial size, automatically

Claims of polynomial size have the form: there is a `K` such that, whenever `Z ≥ 2` bounds the sizes of the ingredients,
the result has size `Z ^ K`. To prove one, write `apply Exists.intro`, which leaves `K` to be found, introduce the rest,
and call `easy [rules for the subroutines]`. It is `easy_rules`, which follows the shape of the formula and adds up its
size, and then `poly_size`, which bounds that size by a power of `Z`.
-/

namespace CliqueToHypergraph

open Complexity Finset

/-- The bound `n ≤ Z ^ k` for a base `Z ≥ 2`. -/
structure AtMostPow (Z k n : ℕ) : Prop where
  le : 2 ≤ Z → n ≤ Z ^ k

namespace AtMostPow

variable {Z j k m n : ℕ}

theorem of_le (h : n ≤ Z) : AtMostPow Z 1 n := ⟨fun _ => by rwa [pow_one]⟩
theorem of_le_pow (h : n ≤ Z ^ k) : AtMostPow Z k n := ⟨fun _ => h⟩
theorem of_le_le (h : n ≤ m) (h' : m ≤ Z) : AtMostPow Z 1 n := of_le (h.trans h')
theorem const (c : ℕ) : AtMostPow Z c c := ⟨fun hZ => (Nat.lt_pow_self hZ).le⟩

theorem mul (hm : AtMostPow Z j m) (hn : AtMostPow Z k n) : AtMostPow Z (j + k) (m * n) :=
  ⟨fun hZ => pow_add Z j k ▸ Nat.mul_le_mul (hm.le hZ) (hn.le hZ)⟩

theorem pow (c : ℕ) (h : AtMostPow Z k n) : AtMostPow Z (k * c) (n ^ c) :=
  ⟨fun hZ => pow_mul Z k c ▸ Nat.pow_le_pow_left (h.le hZ) c⟩

theorem add (hm : AtMostPow Z j m) (hn : AtMostPow Z k n) : AtMostPow Z (1 + (j + k)) (m + n) := by
  refine ⟨fun hZ => ?_⟩
  have h₁ := (hm.le hZ).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right j k))
  have h₂ := (hn.le hZ).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left k j))
  have h₃ := Nat.mul_le_mul_right (Z ^ (j + k)) hZ
  rw [pow_add Z 1, pow_one]
  omega

end AtMostPow

section

variable {X ι : Type} [Bits X] {s t : ℕ}

theorem Easy.mem_filter {V : X → Finset ι} {p : X → ι → Prop} [∀ x, DecidablePred (p x)] {i : ι}
    (hV : Easy s fun x => i ∈ V x) (hp : Easy t fun x => p x i) : Easy (s + t + 1) fun x => i ∈ (V x).filter (p x) :=
  (hV.and hp).congr fun _ => Finset.mem_filter

theorem localCirc_wires {Y : Type} [Bits Y] {f : X → Y} (h : IsProj f) : LocalCirc f 0 := h.localCirc

end

/-- Proves `size ≤ Z ^ ?K` from `2 ≤ Z` and from hypotheses `n ≤ Z` or `n ≤ Z ^ k` about the unknowns of `size`. -/
macro "poly_size" : tactic => `(tactic| (
  apply AtMostPow.le
  rotate_left
  first | assumption | omega
  rotate_right
  repeat' (fail_if_success show ℕ) <;> with_reducible first
    | (apply AtMostPow.of_le; first | exact le_rfl | assumption)
    | (apply AtMostPow.of_le_pow; assumption)
    | apply AtMostPow.add | apply AtMostPow.mul | apply AtMostPow.pow
    | (apply AtMostPow.of_le_le; assumption; assumption)
    | simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_option,
        Fintype.card_bool, Fintype.card_finset, len_fun, len_prod, len_bool]
    | apply AtMostPow.const))

/-- One rule of the circuit calculus. -/
macro "easy_step" : tactic => `(tactic| first
  | (with_reducible show Easy _ _); with_reducible first
    | apply Easy.const | apply Easy.bit | apply Easy.not | apply Easy.and | apply Easy.or | apply Easy.iff
    | apply Easy.imp | apply Easy.all | apply Easy.any | apply EasyReal.le | apply EasyReal.lt | apply Easy.mem_filter
  | (with_reducible show EasyReal _ _); with_reducible first
    | apply EasyReal.const | apply EasyReal.add | apply EasyReal.sub | apply EasyReal.neg | apply EasyReal.const_mul
    | apply EasyReal.mul | apply EasyReal.div_const | apply EasyReal.sq | apply EasyReal.sgn | apply EasyReal.clip
    | apply EasyReal.sum | apply EasyReal.sum_mem | apply EasyReal.card | apply EasyReal.prod_sgn | apply EasyReal.prod
    | apply EasyReal.ite | apply EasyReal.abs | apply EasyReal.max | apply EasyReal.min
  | (with_reducible show LocalCirc _ _); first
    | (apply localCirc_wires; fun_prop)
    | with_reducible first
      | apply Easy.localCirc | apply localCirc_op BEq.beq | apply localCirc_op and | apply localCirc_op or
      | apply localCirc_not | apply localCirc_ite | apply localCirc_pair | apply LocalCirc.pi
  | (with_reducible show RandomCirc _ _); with_reducible first
    | apply RandomCirc.const | apply RandomCirc.pure | apply RandomCirc.mix | apply RandomCirc.coins
    | apply RandomCirc.bind | apply RandomCirc.map | apply RandomCirc.signs | apply RandomCirc.pi
    | apply RandomCirc.randomSign | apply RandomCirc.coin
  | (with_reducible show Tossable _ _); with_reducible first
    | apply Tossable.sgn | apply Tossable.mul | apply Tossable.mix | apply Tossable.ex
  | (with_reducible show ∀ _, _); intro _)

/-- Follows the shape of the goal, whose size must be left open. The given rules are tried first. -/
syntax "easy_rules" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| easy_rules) => `(tactic| easy_rules [])
  | `(tactic| easy_rules [$[$rules],*]) => `(tactic|
    repeat' (fail_if_success show ℕ) <;> first
      | with_reducible assumption
      $[| with_reducible apply $rules]*
      | easy_step)

/-- Proves that the goal holds with a size `Z ^ ?K`. -/
syntax "easy" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| easy) => `(tactic| easy [])
  | `(tactic| easy [$rules,*]) => `(tactic| focus (
    with_reducible first
      | apply Easy.mono | apply EasyReal.mono | apply LocalCirc.mono | apply RandomCirc.mono | apply Tossable.mono
    · easy_rules [$rules,*]
    · poly_size))

example (t : ℕ) : ∃ K, ∀ Z n : ℕ, 2 ≤ Z → n ≤ Z → ∀ r : (Fin n → Bool) → ℝ, EasyReal Z r →
    RandomCirc (Z ^ K) fun G : Fin n → Fin n → Bool =>
      (signs fun u : Fin t × Fin n => clip (∑ v, sgn (G u.2 v) / √n)).bind fun y =>
        randomSign (∏ i, r fun v => y (i, v) == G v v) := by
  apply Exists.intro
  intro Z n hZ hn r hr
  easy [hr.call]

end CliqueToHypergraph
