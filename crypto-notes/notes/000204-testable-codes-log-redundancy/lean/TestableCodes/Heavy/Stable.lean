import TestableCodes.Heavy.Blocks

/-!
# Lemma 5.1, Case 2: a few errors explain the checks of low degree

Suppose that no short hash has more than `D` odd buckets. Then at some hash the number stops growing, whichever `h`
forms are appended. From there on, each odd bucket behaves like a single error, and each even bucket like none.
-/

namespace TestableCodes
open Finset Function

variable {n m h D : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {R : Submodule F₂ (Fin n → F₂)} {w : Word n}

/-- A hash can be padded to any greater length. -/
theorem exists_longer_hash (ψ : ι → R) (short : Fintype.card ι ≤ m) : ∃ ψ' : Fin m → R, numOdd ψ w ≤ numOdd ψ' w := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := ι) (β := Fin m) (by simpa using short)
  exact ⟨extend e ψ 0, by simpa only [extend_comp e.injective] using numOdd_comp_le (w := w) (extend e ψ 0) e⟩

/-- The number of odd buckets cannot grow `D + 1` times. -/
theorem exists_stable_hash (few : ∀ ψ : Fin ((D + 1) * h) → R, numOdd ψ w ≤ D) :
    ∃ (m : ℕ) (ψ : Fin m → R), numOdd ψ w ≤ D ∧ ∀ χ : Fin h → R, numOdd (Sum.elim ψ χ) w ≤ numOdd ψ w := by
  by_contra! grows
  have many : ∀ j ≤ D + 1, ∃ ψ : Fin (j * h) → R, j ≤ numOdd ψ w := fun j hj => by
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨ψ, many⟩ := ih (by omega)
      obtain ⟨ψ', padded⟩ := exists_longer_hash (w := w) (m := (D + 1) * h) ψ
        (by simpa using Nat.mul_le_mul_right h (by omega))
      obtain ⟨χ, more⟩ := grows _ ψ (padded.trans (few ψ'))
      obtain ⟨ψ'', longer⟩ := exists_longer_hash (w := w) (m := (j + 1) * h) (Sum.elim ψ χ) (by simp [add_mul])
      exact ⟨ψ'', by omega⟩
  obtain ⟨ψ, many⟩ := many _ le_rfl
  exact absurd (few ψ) (by omega)

/-- A word with at most one odd bucket looks like no error, or like one error at the sum of its positions. -/
theorem push_hash_of_subsingleton {χ : ι → R} (one : (support (push (hash χ) w)).Subsingleton) (y : ι → F₂) :
    push (hash χ) w y = if hash χ (∑ z, w z • z) = y then ∑ z, w z else 0 := by
  have parity : ∑ z, w z = (fun _ => 1) ⬝ᵥ push (hash χ) w := by rw [dotProduct_push]; simp [dotProduct]
  have center : hash χ (∑ z, w z • z) = fun i => (fun y => y i) ⬝ᵥ push (hash χ) w := funext fun i => by
    rw [dotProduct_push, hash, dotProduct_sum]
    exact sum_congr rfl fun z _ => (dotProduct_smul ..).trans (mul_comm ..)
  rw [parity, center]
  generalize push (hash χ) w = v at one
  obtain rfl | ⟨y₀, odd⟩ := (eq_or_ne v 0).imp_right ne_iff.1
  · simp
  obtain rfl : v = Pi.single y₀ 1 := funext fun y => by
    obtain rfl | ne := eq_or_ne y y₀
    · simpa using F₂.ne_zero_iff.1 odd
    · simpa [ne] using mt (one (x := y) · odd) ne
  simp [Pi.single_apply, eq_comm]

/-- At a hash where the number has stopped growing, one error for each odd bucket explains the checks of degree `h`. -/
theorem weight_le_of_stable {ψ : ι → R} (stable : ∀ χ : Fin h → R, numOdd (Sum.elim ψ χ) w ≤ numOdd ψ w) :
    weight (reedMuller R h) w ≤ numOdd ψ w := by
  -- Let `part b` be the errors in the bucket `b`. If their number is odd, replace them by one error at their sum.
  let part (b : ι → F₂) : Word n := fun z => if hash ψ z = b then w z else 0
  refine weight_le_iff.2 ⟨push (fun b => ∑ z, part b z • z) (push (hash ψ) w), hammingNorm_push_le _ _,
    explains_of_push_hash_eq fun χ => funext fun y => ?_⟩
  -- No bucket of `ψ` contains two odd buckets of the longer hash.
  have apart : Set.InjOn (· ∘ Sum.inl) (support (push (hash (Sum.elim ψ χ)) w)) :=
    le_hammingNorm_push_iff.1 (by rw [push_push]; exact stable χ)
  have refined (b y) : push (hash (Sum.elim ψ χ)) w (Sum.elim b y) = push (hash χ) (part b) y := by
    have both (z) : hash (Sum.elim ψ χ) z = Sum.elim b y ↔ hash χ z = y ∧ hash ψ z = b := by
      simp [funext_iff, hash, and_comm]
    simp only [push_eq_sum, sum_filter, part, both, ite_and]
  have one (b) : (support (push (hash χ) (part b))).Subsingleton := fun y odd y' odd' =>
    congrArg (· ∘ Sum.inr) (apart ((refined b y).trans_ne odd) ((refined b y').trans_ne odd') rfl)
  -- So no hash `χ` notices the replacement.
  calc _ = ∑ b, push (hash χ) (part b) y := by
        rw [push_push, push_apply]
        refine sum_congr rfl fun b _ => ?_
        rw [push_hash_of_subsingleton (one b), push_apply]
        simp only [dotProduct, ite_mul, one_mul, zero_mul, part]
    _ = push (hash χ) w y := by
        simp only [push_apply, ← dotProduct_sum]
        exact congrArg _ (funext fun z => by simp [part])

end TestableCodes
