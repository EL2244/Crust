import Shared.Cryptography.Approximate.Permutations

/-! # Packing the classes into bins

The circuit is built before the classes are known. So it sorts the points by color, and tries every way of cutting the
sorted row into `t` intervals, called bins. One of these ways cuts no class. This takes the place of the shapes of
Lemma 12.7. -/

noncomputable section
namespace SymmetricActions.Quantum
open Equiv Finset Function Complexity Cryptography

variable {n m t : ℕ}

theorem strictMono_enc : StrictMono (enc : ℕ → Tree) := strictMono_nat_of_lt_succ fun k => by
  induction k with
  | zero => exact List.Lex.rel (show false < true by decide)
  | succ k ih => exact List.Lex.cons (List.Lex.cons ih)

/-- Sorting by distinct numbers sends each point to the number of smaller keys. -/
theorem permOfKeys_val {key : Fin n → ℕ} (inj : Injective key) (p : Fin n) :
    (permOfKeys key p).val = #{q | key q < key p} := by
  rw [permOfKeys_apply, ite_eq_left fun _ _ e => placeOfKey_injective inj e]
  simp only [placeOfKey, not_le, strictMono_enc.lt_iff_lt]

/-- The permutation that sorts the points by color. -/
def sorter (color : Fin n → Fin n) : Perm (Fin n) := permOfKeys fun p => (color p).val * n + p.val

theorem monotone_sorted (color : Fin n → Fin n) : Monotone fun j => color ((sorter color)⁻¹ j) := by
  have key {p q : Fin n} (h : color p < color q) : (color p).val * n + p < (color q).val * n + q := by
    nlinarith [Nat.mul_le_mul_right n (Nat.succ_le_of_lt h), p.2]
  have inj : Injective fun p => (color p).val * n + p.val := fun p q e => by
    have same : color p = color q := le_antisymm (not_lt.1 fun h => (key h).ne' e) (not_lt.1 fun h => (key h).ne e)
    exact Fin.ext (by simpa [same] using e)
  refine (sorter color).surjective.forall₂.2 fun p q le => not_lt.1 fun lt => absurd le (not_le.2 ?_)
  rw [sorter, permOfKeys_apply, permOfKeys_apply, ite_eq_left fun _ _ e => placeOfKey_injective inj e,
    ite_eq_left fun _ _ e => placeOfKey_injective inj e]
  exact placeOfKey_lt (strictMono_enc (key (by simpa using lt)))

open Classical in
/-- The ways to cut a row of `n` points into `t` bins of at most `m` points. -/
def binnings (n t m : ℕ) : Finset (Fin n → Fin t) := {bin | Monotone bin ∧ ∀ i, #{j | bin j = i} ≤ m}

theorem mem_binnings {bin : Fin n → Fin t} :
    bin ∈ binnings n t m ↔ Monotone bin ∧ ∀ i, #{j | bin j = i} ≤ m := by simp [binnings]

/-- They are few, because each is determined by the places where its bins end. -/
theorem card_binnings : (binnings n t m).card ≤ (n + 1) ^ t := by
  let ends (bin : Fin n → Fin t) (i : Fin t) : Fin (n + 1) :=
    ⟨#{j | bin j ≤ i}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by simp))⟩
  refine (card_le_card_of_injOn (t := univ) ends (fun _ _ => by simp) fun bin h bin' h' e =>
    funext fun j => eq_of_forall_ge_iff fun i => ?_).trans_eq (by simp)
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (mem_binnings.1 h).1,
    ← Tuple.lt_card_le_iff_apply_le_of_monotone (mem_binnings.1 h').1]
  exact (congrArg (j.val < ·.val) (congrFun e i)).to_iff

/-- Put a class into bin `i` if it starts at one of the places `i t, …, i t + t - 1`. -/
theorem exists_binning {color : Fin n → Fin n} (sorted : Monotone color)
    (small : ∀ i, #{j | color j = i} ≤ m) (ht : n < t * t) :
    ∃ bin ∈ binnings n t (t + m), ∀ j k, color j = color k → bin j = bin k := by
  let first (j : Fin n) : ℕ := #{k | color k < color j}
  have after (j : Fin n) : first j ≤ j := not_lt.1 (mt (Tuple.lt_card_lt_iff_apply_lt_of_monotone sorted).1 (lt_irrefl _))
  have near (j : Fin n) : j.val < first j + m := by
    have := (Tuple.lt_card_le_iff_apply_le_of_monotone sorted).2 (le_refl (color j))
    simp only [le_iff_lt_or_eq, filter_or] at this
    exact this.trans_le ((card_union_le ..).trans (Nat.add_le_add_left (small _) _))
  let bin (j : Fin n) : Fin t := ⟨first j / t, Nat.div_lt_of_lt_mul ((after j).trans_lt (j.2.trans ht))⟩
  have mono {j k} (h : color j ≤ color k) : bin j ≤ bin k :=
    Nat.div_le_div_right (card_le_card (monotone_filter_right _ fun _ _ lt => lt.trans_le h))
  refine ⟨bin, mem_binnings.2 ⟨fun _ _ h => mono (sorted h), fun i => ?_⟩, fun j k e => le_antisymm (mono e.le) (mono e.ge)⟩
  refine (card_le_card_of_injOn (t := Ico (t * i) (t * i + (t + m))) Fin.val (fun j hj => ?_)
    Fin.val_injective.injOn).trans_eq (by simp)
  obtain rfl : bin j = i := by simpa using hj
  have := near j
  have := after j
  have : t * bin j + first j % t = first j := Nat.div_add_mod ..
  have := Nat.mod_lt (first j) (bin j).pos
  simp only [coe_Ico, Set.mem_Ico]
  omega

end SymmetricActions.Quantum
