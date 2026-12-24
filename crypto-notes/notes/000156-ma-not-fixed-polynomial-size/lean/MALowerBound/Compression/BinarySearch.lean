import Shared.Complexity.Boolean.Compose

/-!
# Binary search in a circuit

If a circuit compares a number of `ν` bits with any given number, then `ν` copies of it compute the bits of that number,
from the most significant one down. This is used in Step 4 of the proof of Proposition 9.3.
-/

namespace MALowerBound

open Complexity Function

variable {B : GateSet} {ι J : Type} {ν t : ℕ}

theorem ofBits_eq_sum (z : Fin ν → Bool) : Nat.ofBits z = ∑ i, if z i then 2 ^ i.val else 0 := by
  induction ν with
  | zero => rfl
  | succ ν ih => simp [Nat.ofBits_succ, ih, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Bool.toNat, add_comm]

theorem ofBits_update {z : Fin ν → Bool} {i : Fin ν} (h : z i = false) (b : Bool) :
    Nat.ofBits (update z i b) = Nat.ofBits z + if b then 2 ^ i.val else 0 := by
  have (j : Fin ν) : (if update z i b j then 2 ^ j.val else 0) =
      (if z j then 2 ^ j.val else 0) + if j = i then if b then 2 ^ i.val else 0 else 0 := by
    by_cases eq : j = i <;> simp [eq, h]
  simp [ofBits_eq_sum, this, Finset.sum_add_distrib]

/-- A circuit can pass its input on beside its output. -/
theorem keep_input {F : (ι → Bool) → J → Bool} (h : MapInSize B F t) : MapInSize B (fun x => Sum.elim x (F x)) t :=
  ((MapInSize.wiring (s := 0) .inl).sumElim h).mono (by omega)

/-- One copy of the circuit tries the digit 1 in the place `i`, and writes its verdict there. -/
theorem try_digit {test : (ι → Bool) → (Fin ν → Bool) → Bool}
    (h : InSize B (fun v => test (v ∘ .inl) (v ∘ Sum.inr)) t) (i : Fin ν) :
    MapInSize B (fun v => update (v ∘ Sum.inr) i (test (v ∘ .inl) (update (v ∘ .inr) i true))) t := by
  have verdict : InSize B (fun v => test (v ∘ .inl) (update (v ∘ Sum.inr) i true)) t :=
    (h.subst (Sum.elim (fun j => .inl (.inl j)) fun j => if j = i then .inr true else .inl (Sum.inr j))).congr
      fun v => congrArg _ (funext fun j => by by_cases eq : j = i <;> simp [eq])
  exact ((keep_input verdict).reindex fun j => if j = i then .inr () else .inl (.inr j)).congr fun v j => by
    by_cases eq : j = i <;> simp [eq]

/-- **Binary search.** With `ν` copies of a circuit that compares `N x` with a given number, we get its digits. -/
theorem binary_search {N : (ι → Bool) → ℕ} (lt : ∀ x, N x < 2 ^ ν)
    (h : InSize B (fun v : ι ⊕ Fin ν → Bool => decide (Nat.ofBits (v ∘ .inr) ≤ N (v ∘ .inl))) t) :
    ∃ z : (ι → Bool) → Fin ν → Bool, MapInSize B z (ν * t) ∧ ∀ x, Nat.ofBits (z x) = N x := by
  -- After `j` steps only the lowest `i` digits are missing.
  have search (j i : ℕ) (sum : i + j = ν) : ∃ z : (ι → Bool) → Fin ν → Bool, MapInSize B z (j * t) ∧
      ∀ x, (∀ l : Fin ν, l < i → z x l = false) ∧ Nat.ofBits (z x) ≤ N x ∧ N x < Nat.ofBits (z x) + 2 ^ i := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i = ν := sum
      exact ⟨fun _ _ => false, .wiring fun _ => .inr false, by simpa [ofBits_eq_sum] using lt⟩
    | succ j ih =>
      obtain ⟨z, size, close⟩ := ih (i + 1) (by omega)
      have next := try_digit (test := fun x z => decide (Nat.ofBits z ≤ N x)) h ⟨i, by omega⟩
      refine ⟨_, (next.comp (keep_input size)).mono (Nat.succ_mul j t).ge, fun x => ?_⟩
      obtain ⟨zeros, below, above⟩ := close x
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, ofBits_update (zeros ⟨i, by omega⟩ i.lt_succ_self)]
      refine ⟨fun l hl => ?_, by grind⟩
      rw [update_of_ne (Fin.ne_of_val_ne hl.ne), zeros l (by omega)]
  obtain ⟨z, size, close⟩ := search ν 0 (zero_add ν)
  exact ⟨z, size, fun x => by have := close x; omega⟩

end MALowerBound
