import LpnToLwe.Matching.Graphs
import Shared.LinearAlgebra.GrowthTactic

/-!
# From dimension O(d) to any power of d

Lemma 16.5, with all sizes powers of two. The field `L` has degree `d = 2 ^ s` and `q` elements. A space of dimension
`O(d)` has only `q ^ O(1)` vectors. Each round of Lemma 16.4 about triples the exponent, so we can afford a constant
number of rounds. Eight rounds with unit vectors as the points gain a factor `s⁸` in the dimension. That leaves room for
a larger modulus, and each round with a grid of points then gains a factor `d ^ (1/5)`.
-/

noncomputable section
namespace LpnToLwe.Matching
open Finset Module Filter

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]

/-- `L` has degree `d = 2 ^ s` over a field with at least `2 d` elements. -/
structure Tower (s : ℕ) : Prop where
  degree : finrank K L = 2 ^ s
  points : 2 ^ (s + 1) ≤ Fintype.card K

/-- `ν(2 ^ k) ≤ q ^ E`. -/
def Reaches (k E : ℕ) : Prop := Derivable K L (Fin (2 ^ k) → K) (Fintype.card L ^ E)

/-- The exponent after `n` rounds. -/
def exponent : ℕ → ℕ
  | 0 => 64
  | n + 1 => 3 * exponent n + 6

/-- The squared distance between short non-negative vectors is below the modulus. -/
theorem eq_of_short {t p : ℕ} {x x' : Fin t → ℕ} (short : 2 * ∑ a, x a ^ 2 < p) (short' : 2 * ∑ a, x' a ^ 2 < p)
    (zero : ∑ a, (x a - x' a : ZMod p) * (x a - x' a) = 0) : x = x' := by
  have below : ∑ a, ((x a : ℤ) - x' a) ^ 2 < p :=
    calc _ ≤ ∑ a, ((x a : ℤ) ^ 2 + x' a ^ 2) :=
          sum_le_sum fun a _ => by nlinarith only [mul_nonneg (x a).cast_nonneg (x' a).cast_nonneg (α := ℤ)]
      _ = (∑ a, x a ^ 2 + ∑ a, x' a ^ 2 : ℕ) := by push_cast; exact sum_add_distrib
      _ < _ := Nat.cast_lt.2 (by omega)
  have equal := Int.eq_zero_of_dvd_of_nonneg_of_lt (sum_nonneg fun _ _ => sq_nonneg _) below
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [sq] using zero))
  exact funext fun a => by
    simpa [sub_eq_zero] using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 equal a (mem_univ a)

namespace Reaches
variable {K L} {s k k' E g : ℕ} (tower : Tower K L s)
include tower

theorem start : Reaches K L (s + 6) 64 :=
  Derivable.of_card.le (by rw [card_eq_pow_finrank (K := K) (V := L), tower.degree]; simp [pow_add, pow_mul])

/-- A round with points in `t` dimensions whose squared distances are below the modulus `2 ^ u`. It multiplies the
dimension by a quarter of the number of points. -/
theorem round (reached : Reaches K L k E) {I : Type} [Fintype I] {u t : ℕ} (x : I → Fin t → ℕ)
    (distinct : Function.Injective x) (short : ∀ i, 2 * ∑ a, x i a ^ 2 < 2 ^ u) (long : s + 2 ≤ u * t)
    (vertices : u * t + u ≤ k) (edges : 2 ^ (k' + 2) ≤ Fintype.card I * 2 ^ (u * t + u)) (low : s ≤ k')
    (high : k' + 2 ≤ 2 ^ s) : Reaches K L k' (3 * E + 6) := by
  classical
  let Z := ZMod (2 ^ u)
  have G := paraboloid (fun i a => (x i a : Z)) fun i i' zero => distinct (eq_of_short (short i) (short i') zero)
  -- Divide each matching into parts of `4 d` edges, and keep `2 ^ k' / d` of the parts.
  obtain ⟨parts, hparts⟩ := Nat.exists_eq_add_of_le long
  obtain ⟨gain, rfl⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨keep⟩ : Nonempty (Fin (2 ^ gain) ↪ (I × Z) × Fin (2 ^ parts)) := by
    refine Function.Embedding.nonempty_of_card_le (Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (s + 2)))
    simp only [Fintype.card_prod, Fintype.card_fin, Z, ZMod.card]
    exact (le_of_eq (by ring)).trans (edges.trans_eq (by rw [hparts]; ring))
  obtain ⟨divide⟩ : Nonempty (Fin (2 ^ parts) × (Fin (2 ^ (s + 1)) ⊕ Fin (2 ^ (s + 1))) ↪ Fin t → Z) := by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Z, ZMod.card, ← pow_mul, hparts]
    ring
  have few : 3 * 2 ^ gain ≤ Fintype.card L :=
    calc 3 * 2 ^ gain ≤ 2 ^ (gain + 2) := by rw [pow_add]; omega
      _ ≤ 2 ^ 2 ^ s := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := by
        rw [card_eq_pow_finrank (K := K) (V := L), tower.degree]
        exact Nat.pow_le_pow_left Fintype.one_lt_card _
  refine (((G.split keep divide).derivable (Nat.two_pow_pos _) (by rw [tower.degree, pow_succ']) tower.points
    (Derivable.of_finrank_le reached ?_)).of_finrank_le ?_).le ?_
  · simpa [Z, pow_add, pow_mul] using Nat.pow_le_pow_right two_pos vertices
  · simp [finrank_pi_fintype, tower.degree, pow_add, mul_comm]
  · calc _ ≤ Fintype.card L * Fintype.card L ^ 5 * (Fintype.card L ^ E) ^ 3 := by gcongr
      _ = _ := by ring

/-- The unit vectors modulo 4 gain a factor of about `s / 16`. -/
theorem unit_round (reached : Reaches K L k E) (hg : 2 ^ (g + 4) ≤ s) (low : s + 6 ≤ k) (high : k + g + 2 ≤ 2 ^ s) :
    Reaches K L (k + g) (3 * E + 6) := by
  refine reached.round tower (u := 2) (fun i a : Fin (k / 2 - 1) => if a = i then 1 else 0)
    (fun i i' h => by simpa using (congrFun h i).symm) (fun i => by simp) (by omega) (by omega) ?_ (by omega) high
  calc 2 ^ (k + g + 2) ≤ 2 ^ (g + 3 + (2 * (k / 2 - 1) + 2)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by rw [pow_add, Fintype.card_fin]; exact Nat.mul_le_mul_right _ (by rw [pow_succ] at hg; omega)

/-- The grid of side `2 ^ g` modulo `2 ^ (4 g)` gains a factor `d ^ (1/5)`. -/
theorem grid_round (reached : Reaches K L k E) (hg : 120 * g + 60 ≤ s) (hk : 2 * k < (2 ^ g) ^ 2)
    (low : s + 6 + 8 * g ≤ k) (high : k + (s / 5 + 1) + 2 ≤ 2 ^ s) : Reaches K L (k + (s / 5 + 1)) (3 * E + 6) := by
  have pos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨t, le, lt⟩ : ∃ t, 4 * g * t + 4 * g ≤ k ∧ k < 4 * g * t + 8 * g :=
    ⟨(k - 4 * g) / (4 * g), by
      have := Nat.div_add_mod (k - 4 * g) (4 * g)
      have := Nat.mod_lt (k - 4 * g) (show 0 < 4 * g by omega)
      omega⟩
  refine reached.round tower (u := 4 * g) (fun (i : Fin t → Fin (2 ^ g)) a => i a)
    (fun _ _ h => funext fun a => Fin.ext (congrFun h a)) (fun i => ?_) (by omega) le ?_ (by omega) high
  · have : t ≤ k := (Nat.le_mul_of_pos_left t (show 0 < 4 * g by omega)).trans (by omega)
    calc 2 * ∑ a, (i a).val ^ 2 ≤ 2 * ∑ _a : Fin t, (2 ^ g) ^ 2 :=
          Nat.mul_le_mul_left 2 (sum_le_sum fun a _ => Nat.pow_le_pow_left (i a).2.le 2)
      _ = 2 * t * (2 ^ g) ^ 2 := by simp [mul_assoc]
      _ < (2 ^ g) ^ 2 * (2 ^ g) ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := mul_assoc 4 g t; omega)

/-- Eight rounds of the first kind and `5 B` of the second reach the dimension `d ^ B`. -/
theorem rounds {B : ℕ} (hg : 2 ^ (g + 4) ≤ s) (hs : 120 * g + 60 ≤ s) (grid : 2 * ((5 * B + 2) * s) < (2 ^ g) ^ 2)
    (high : (5 * B + 2) * s + 2 ≤ 2 ^ s) : Reaches K L (B * s) (exponent (8 + 5 * B)) := by
  have two : 2 * s ≤ (5 * B + 2) * s := Nat.mul_le_mul_right _ (by omega)
  have first (n) (hn : n ≤ 8) : Reaches K L (s + 6 + n * g) (exponent n) := by
    induction n with
    | zero => rw [zero_mul]; exact start tower
    | succ n ih =>
      have := Nat.mul_le_mul_right g (show n ≤ 8 by omega)
      rw [Nat.succ_mul, ← add_assoc]
      exact (ih (by omega)).unit_round tower hg (by omega) (by omega)
  have second (n) (hn : n ≤ 5 * B) : Reaches K L (s + 6 + 8 * g + n * (s / 5 + 1)) (exponent (8 + n)) := by
    induction n with
    | zero => rw [zero_mul]; exact first 8 le_rfl
    | succ n ih =>
      have bound := Nat.mul_le_mul hn (show s / 5 + 1 ≤ s by omega)
      rw [Nat.succ_mul n] at bound ⊢
      rw [add_mul (5 * B)] at grid high
      rw [← add_assoc _ (n * _)]
      exact (ih (by omega)).grid_round tower hs (by omega) (by omega) (by omega)
  refine Derivable.of_finrank_le (second _ le_rfl) ?_
  rw [finrank_fin_fun, finrank_fin_fun]
  exact Nat.pow_le_pow_right two_pos (le_add_left
    ((Nat.mul_le_mul_left B (show s ≤ 5 * (s / 5 + 1) by omega)).trans_eq (by ring)))

end Reaches

/-- **Lemma 16.5.** For every `B` there is a constant `E` with `ν(d ^ B) ≤ q ^ E` for all large `d = 2 ^ s`. -/
theorem eventually_reaches (B : ℕ) : ∃ E, ∀ᶠ s in atTop, ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Fintype K]
    [Fintype L], Tower K L s → Reaches K L (B * s) E := by
  refine ⟨exponent (8 + 5 * B), ?_⟩
  filter_upwards [show ∀ᶠ s : ℕ in atTop, 120 * Nat.log 2 s + 60 ≤ s by growth,
    show ∀ᶠ s : ℕ in atTop, (5 * B + 2) * s + 2 ≤ 2 ^ s by growth, eventually_ge_atTop (2048 * (5 * B + 2))]
    with s log high large K L _ _ _ _ _ tower
  obtain ⟨g, hg⟩ : ∃ g, Nat.log 2 s = g + 4 := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le one_lt_two (by omega))
  have lower : 2 ^ (g + 4) ≤ s := hg ▸ Nat.pow_log_le_self 2 (by omega)
  have upper : s < 32 * 2 ^ g :=
    (Nat.lt_pow_succ_log_self one_lt_two s).trans_eq (by rw [hg, Nat.succ_eq_add_one]; ring)
  exact Reaches.rounds tower lower (by omega)
    (by linarith [Nat.mul_lt_mul'' upper upper, Nat.mul_le_mul_right s large]) high

end LpnToLwe.Matching
