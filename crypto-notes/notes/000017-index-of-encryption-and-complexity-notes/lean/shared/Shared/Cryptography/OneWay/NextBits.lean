import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.OneWay.ManyBits

/-!
# More unpredictable bits than coins

This is the first half of the construction of a generator from a one-way function `f`, following Haitner, Reingold and
Vadhan, and Mazor and Pass. We list `n` random inner products with `f x` and then `2 n + 1` with `x`. Suppose that `f x` has
about `2 ^ r` preimages. Then `f x` cannot be guessed from its first `n - r - k` inner products, and `x` cannot be found
from `f x` and its own first `r + k`. By Goldreich–Levin, `n + 1` positions of the list look fresh given the earlier ones,
although `x` has only `n` bits. Which positions these are depends on `x`.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

section Preimages
variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- The number of preimages of `f x`. -/
def preimages (f : X → Y) (x : X) : ℕ := #{x' | f x' = f x}

theorem preimages_pos (f : X → Y) (x : X) : 0 < preimages f x := card_pos.2 ⟨x, by simp⟩

/-- Where `f x` has `d` preimages, finding `x` itself is `d` times less likely than finding some preimage. -/
theorem pr_finds_input_mul_le [Nonempty X] (f : X → Y) (A : Y → X) (d : ℝ) :
    ((unif X).pr fun x => d ≤ preimages f x ∧ A (f x) = x) * d ≤ (unif X).pr fun x => f (A (f x)) = f x := by
  classical
  rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ex_unif, ex_unif]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc _ ≤ ∑ x, ∑ x', if A (f x) = x ∧ f x' = f x then (1 : ℝ) else 0 := sum_le_sum fun x _ => by
        split_ifs with h
        · simpa [h.2, preimages] using h.1
        · rw [zero_mul]
          exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ x', ∑ x, if A (f x') = x then (if f (A (f x')) = f x' then (1 : ℝ) else 0) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun x' _ => sum_congr rfl fun x _ => by grind
    _ = _ := by simp only [sum_ite_eq, mem_univ, ite_true]

end Preimages

namespace Hill
variable {n m : ℕ} (f : Str n → Str m)

/-- The string whose inner product stands at position `i`: first `f x`, and later `x`. -/
def hashed (i : Fin (3 * n + 1)) (x : Str n) : Fin m ⊕ Fin n → F2 :=
  if i.val < n then Sum.elim (f x) fun _ => 0 else Sum.elim (fun _ => 0) x

/-- The public vectors, one for each position. -/
abbrev Rows (n m : ℕ) : Type := Fin (3 * n + 1) → Fin m ⊕ Fin n → F2

/-- The list of inner products. -/
def stream (w : Rows n m × Str n) : Str (3 * n + 1) := fun i => w.1 i ⬝ᵥ hashed f i w.2

/-- Position `i` looks fresh, with `k` bits to spare. -/
abbrev Fresh (k i : ℕ) (x : Str n) : Prop :=
  i + Nat.log 2 (preimages f x) + k < n ∨ n ≤ i ∧ i ≤ n + Nat.log 2 (preimages f x) + k

theorem lt_card_fresh {k : ℕ} (hk : k ≤ n) (x : Str n) : n + 1 ≤ #{i : Fin (3 * n + 1) | Fresh f k i x} := by
  have le : Nat.log 2 (preimages f x) ≤ n :=
    (Nat.log_mono_right ((card_le_univ _).trans_eq (by simp))).trans (Nat.log_pow one_lt_two n).le
  unfold Fresh
  generalize Nat.log 2 (preimages f x) = r at le
  have := card_le_card_of_injOn (s := (univ : Finset (Fin (n + 1))))
    (t := {i : Fin (3 * n + 1) | i.val + r + k < n ∨ n ≤ i.val ∧ i.val ≤ n + r + k})
    (fun j => ⟨if j.val + r + k < n then j.val else j.val + r + k, by split_ifs <;> omega⟩)
    (fun j _ => by simp only [mem_coe, mem_filter, mem_univ, true_and]; split_ifs <;> omega)
    (fun j _ j' _ h => by simp only [Fin.mk.injEq] at h; split_ifs at h <;> omega)
  simpa using this

/-- A value of `f` with few preimages is unlikely. -/
theorem pr_value_le (j : ℕ) (v : Str m) :
    ((unif (Str n)).pr fun x => j + Nat.log 2 (preimages f x) < n ∧ f x = v) ≤ 1 / 2 ^ j := by
  by_cases h : ∃ x, j + Nat.log 2 (preimages f x) < n ∧ f x = v
  · obtain ⟨x, few, rfl⟩ := h
    have count : preimages f x * 2 ^ j ≤ 2 ^ n :=
      calc _ ≤ 2 ^ (Nat.log 2 (preimages f x) + 1) * 2 ^ j :=
            Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self one_lt_two _).le
        _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
    refine (Law.pr_mono _ (E' := fun x' => f x' = f x) fun _ h => h.2).trans ?_
    rw [pr_unif, show Fintype.card (Str n) = 2 ^ n by simp, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast count
  · rw [Law.pr_eq_zero _ (not_exists.1 h)]
    positivity

variable {f} {k S : ℕ}

/-- At a fresh position, the earlier inner products do not reveal the string. -/
theorem pr_finds_hashed_le (hf : OneWay f (S + (3 * n + 1) * (m + n)) (1 / (2 ^ k) ^ 2)) (i : Fin (3 * n + 1))
    (R : Rows n m) {A : Str (3 * n + 1) → Fin m ⊕ Fin n → F2} (hA : HasCirc A S) :
    ((unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (stream f (R, x))) = hashed f i x) ≤ 1 / 2 ^ k := by
  by_cases early : i.val < n
  · refine (pr_entriesBefore_le _ i (fun x t => Fresh f k i x ∧ A t = hashed f i x) (ε := 1 / 2 ^ (i.val + k))
      fun t => ?_).trans_eq (by rw [pow_add]; field_simp)
    refine (Law.pr_mono _ fun x h => ?_).trans (pr_value_le f _ fun j => A t (.inl j))
    exact ⟨by have := h.1; omega, by simp [h.2, hashed, early]⟩
  · -- The inverter computes the inner products with its input, and guesses those with the preimage.
    let invert (t : Str (3 * n + 1)) (v : Str m) : Str n := fun j =>
      A (fun p => if p.val < n then R p ⬝ᵥ Sum.elim v fun _ => 0 else t p) (.inr j)
    have small (t : Str (3 * n + 1)) : HasCirc (invert t) (S + (3 * n + 1) * (m + n)) := by
      have entry (p : Fin (3 * n + 1)) :
          HasCirc (fun v : Str m => if p.val < n then R p ⬝ᵥ Sum.elim v fun _ => 0 else t p) (m + n) := by
        split_ifs
        · exact (hasCirc_const_dotProduct _ (by fun_prop)).mono (by simp)
        · exact (IsProj.const _).hasCirc
      exact (IsProj.comp_circ (g := fun (z : Fin m ⊕ Fin n → F2) j => z (.inr j)) (by fun_prop)
        (hA.comp (HasCirc.pi_const entry))).mono (by simp)
    have each (t : Str (3 * n + 1)) :
        ((unif (Str n)).pr fun x => (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f x ∧ invert t (f x) = x) ≤
          1 / (2 ^ k) ^ 2 / (2 ^ (i.val - n) / 2 ^ k) :=
      (le_div_iff₀ (by positivity)).2 ((pr_finds_input_mul_le f _ _).trans (hf _ (small t)))
    refine (Law.pr_mono _ fun x h => ⟨?_, ?_⟩).trans ((pr_revealed_le (fun x => stream f (R, x)) n i
      (fun x t => (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f x ∧ invert t (f x) = x) each).trans_eq (by field_simp))
    · have many : 2 ^ (i.val - n) ≤ preimages f x * 2 ^ k :=
        calc _ ≤ 2 ^ (Nat.log 2 (preimages f x) + k) := Nat.pow_le_pow_right two_pos (by have := h.1; omega)
          _ ≤ _ := (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (preimages_pos f x).ne'))
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast many
    · have same : (fun p : Fin (3 * n + 1) => if p.val < n then R p ⬝ᵥ Sum.elim (f x) fun _ => 0
          else if n ≤ p.val ∧ p.val < i then stream f (R, x) p else 0) = entriesBefore i (stream f (R, x)) := by
        funext p
        simp only [entriesBefore, stream, hashed]
        split_ifs <;> first | rfl | omega
      simp only [invert, same, h.2, hashed, ite_eq_right early, Sum.elim_inr]

/-- Where a position is fresh, its bit may be replaced by a uniform one, given the public vectors and the earlier bits. -/
theorem indist_stream {s M : ℕ} (hM : 0 < M)
    (hf : OneWay f (glSize (m + n) s M + (3 * n + 1) * (m + n)) (1 / (2 ^ k) ^ 2)) (i : Fin (3 * n + 1)) :
    (law fun w : Rows n m × Str n => ((w.1, entriesBefore i (stream f w)), stream f w i))
      ≈[s, glError (m + n) M (1 / 2 ^ k)] (unif (Rows n m × Str n)).bind fun w => law fun u : F2 =>
        ((w.1, entriesBefore i (stream f w)), if Fresh f k i w.2 then u else stream f w i) := by
  have size : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  have next := indist_next_dotProduct (μ := unif (Str n)) (y := fun _ => ()) (x := hashed f) (good := Fresh f k i)
    (s := s) i hM fun R A hA => pr_finds_hashed_le hf i R (A := fun t => A ((), t)) (size ▸ hA.comp_proj (by fun_prop))
  rw [size] at next
  rw [law_prod, unif_prod]
  exact next.map_proj (f := fun p => ((p.1.1.2, p.1.2), p.2)) (by fun_prop)

end Hill
end Cryptography
