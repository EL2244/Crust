import RigidMatrices.Decomposition.Sparse

/-!
# Not every matrix can be compressed

A decomposition is shorter than a matrix of zeros and ones, so some such matrix has none.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {F : Type} {n r s : ℕ}

/-- A matrix of bits, read as a matrix of zeros and ones. -/
def zeroOne (R : Type) [Zero R] [One R] (M : Square n Bool) : Square n R := M.map fun b => if b then 1 else 0

@[simp] theorem zeroOne_apply {R : Type} [Zero R] [One R] (M : Square n Bool) (u v : Fin n) :
    zeroOne R M u v = if M u v then 1 else 0 := rfl

/-- A vector with `s` nonzero entries is a list of `s` positions and values. -/
theorem exists_list_of_support [AddCommMonoid F] [NeZero n] (x : Fin n → F) (support : Finset (Fin n))
    (few : #support ≤ s) (zero : ∀ v ∉ support, x v = 0) :
    ∃ list : Fin s → Fin n × F, ∀ v, x v = ∑ i, if (list i).1 = v then (list i).2 else 0 := by
  induction s generalizing x support with
  | zero =>
    obtain rfl : support = ∅ := card_eq_zero.1 (by omega)
    exact ⟨Fin.elim0, by simpa using zero⟩
  | succ s ih =>
    rcases support.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨fun _ => (0, 0), by simpa using zero⟩
    obtain ⟨list, rest⟩ := ih (fun v => if w = v then 0 else x v) (support.erase w)
      (by rw [card_erase_of_mem hw]; omega) (by grind)
    refine ⟨Fin.cons (w, x w) list, fun v => ?_⟩
    rw [Fin.sum_univ_succ]
    show x v = (if w = v then x w else 0) + ∑ i, if (list i).1 = v then (list i).2 else 0
    rw [← rest]
    split_ifs with h <;> simp [h]

/-- If an element of the field has `f` bits, then a decomposition has `s (ν + f) + 2 r f` bits for each row. Where that
is less than the length of a row, some matrix of zeros and ones has no decomposition. -/
theorem exists_not_decomposable [Field F] [Fintype F] {ν f : ℕ} (small : Fintype.card F ≤ 2 ^ f)
    (short : s * (ν + f) + 2 * r * f < 2 ^ ν) : ∃ M : Square (2 ^ ν) Bool, ¬Decomposable r s (zeroOne F M) := by
  by_contra! all
  have compress (M : Fin (2 ^ ν) → Fin (2 ^ ν) → Bool) :
      ∃ c : Fin (2 ^ ν) → (Fin s → Fin (2 ^ ν) × F) × (Fin r → F) × (Fin r → F), ∀ u v,
        (if M u v then 1 else 0) =
          (∑ i, if ((c u).1 i).1 = v then ((c u).1 i).2 else 0) + ∑ j, (c u).2.1 j * (c v).2.2 j := by
    obtain ⟨S, A, B, sparse, e⟩ := Decomposable.iff_factors.1 (all (.of M))
    choose support few zero using sparse.rows
    choose list entries using fun u => exists_list_of_support (S u) (support u) (few u) (zero u)
    exact ⟨fun u => (list u, A u, fun j => B j u), fun u v =>
      (congrFun (congrFun e u) v).trans (congrArg (· + (A * B) u v) (entries u v))⟩
  choose c recover using compress
  have injective : Function.Injective c := fun M M' e => by
    ext u v
    have : (if M u v then (1 : F) else 0) = if M' u v then 1 else 0 := by rw [recover, recover, e]
    revert this
    cases M u v <;> cases M' u v <;> simp
  have count := Fintype.card_le_of_injective c injective
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at count
  refine absurd count (not_le.2 (Nat.pow_lt_pow_left ?_ (by positivity)))
  calc (2 ^ ν * Fintype.card F) ^ s * (Fintype.card F ^ r * Fintype.card F ^ r)
      ≤ (2 ^ ν * 2 ^ f) ^ s * ((2 ^ f) ^ r * (2 ^ f) ^ r) := by gcongr
    _ = 2 ^ (s * (ν + f) + 2 * r * f) := by ring
    _ < 2 ^ 2 ^ ν := Nat.pow_lt_pow_right (by omega) short

end RigidMatrices
