import LossyFunctions.Sorting.Numbering

/-!
# The sorted order of a regular table

The rank of an entry in the sorted order may be very hard to compute. A small circuit can still compare it with any one
threshold. If every value occurs `d` times, then the sorted table consists of blocks of length `d`.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {X Y Z : Type} {a c d v : ℕ}

theorem Regular.congr {f : X → Y} {g : X → Z} (hf : Regular d f) (h : ∀ x x', f x = f x' ↔ g x = g x') : Regular d g :=
  fun x => (Nat.card_congr (.subtypeEquivRight fun x' => h x' x)).symm.trans (hf x)

theorem Regular.le {f : Str v → Y} (hf : Regular d f) : d ≤ 2 ^ v :=
  (hf 0).ge.trans ((Finite.card_subtype_le _).trans (by simp))

/-- New input bits that are copied to the output keep a table `d`-to-one, and each one that is ignored doubles `d`. -/
theorem Regular.extend {f : Str a → Y} (hf : Regular d f) (ac : a ≤ c) (cv : c ≤ v) {g : Str v → Z}
    (h : ∀ w w', g w = g w' ↔ f (fit a w) = f (fit a w') ∧ ∀ j : Fin v, a ≤ j.val → j.val < c → w j = w' j) :
    Regular (d * 2 ^ (v - c)) g := by
  intro w
  let join (x : Str a) (r : Str (v - c)) : Str v := fun j =>
    if h : j.val < a then x ⟨j, h⟩ else if h : j.val < c then w j else r ⟨j - c, by have := j.2; omega⟩
  have front (x r) : fit a (join x r) = x := funext fun j => by
    have : j.val < v := by have := j.2; omega
    simp [fit, join, this]
  let e : {w' // g w' = g w} ≃ {x // f x = f (fit a w)} × Str (v - c) :=
    { toFun := fun w' => (⟨fit a w'.1, ((h _ _).1 w'.2).1⟩, fun j => w'.1 ⟨c + j, by have := j.2; omega⟩)
      invFun := fun p => ⟨join p.1.1 p.2,
        (h _ _).2 ⟨by rw [front]; exact p.1.2, fun j low high => by simp [join, high, low.not_gt]⟩⟩
      left_inv := fun w' => Subtype.ext (funext fun j => by
        simp only [join]
        split_ifs with low high
        · simp [fit]
        · exact (((h _ _).1 w'.2).2 j (by omega) high).symm
        · exact congrArg w'.1 (Fin.ext (by simp only; omega)))
      right_inv := fun p => Prod.ext (Subtype.ext (front _ _)) (funext fun j => by
        have : ¬ c + j.val < a := by omega
        simp [join, this]) }
  rw [Nat.card_congr e, Nat.card_prod, hf]
  simp

theorem regular_fit (cv : c ≤ v) : Regular (2 ^ (v - c)) (fit c : Str v → Str c) := by
  have : Regular 1 fun x : Str c => x := fun x => by simp
  simpa using this.extend le_rfl cv (g := fit c) fun w w' => ⟨fun h => ⟨h, fun j _ _ => by omega⟩, And.left⟩

/-- Pairs are compared by their first components first. -/
theorem mul_add_num_lt (h : a < c) (w w' : Str v) : a * 2 ^ v + num w < c * 2 ^ v + num w' := by
  have := Nat.mul_le_mul_right (2 ^ v) (Nat.succ_le_of_lt h)
  have := num_lt w
  rw [Nat.succ_mul] at *
  omega

theorem eq_of_mul_add_num_eq {w w' : Str v} (h : a * 2 ^ v + num w = c * 2 ^ v + num w') : w = w' := by
  obtain rfl : a = c := le_antisymm (not_lt.1 fun lt => (mul_add_num_lt lt _ _).ne h.symm)
    (not_lt.1 fun lt => (mul_add_num_lt lt _ _).ne h)
  exact num_injective (Nat.add_left_cancel h)

/-- In the sorted order, the entries with a given value form one of the consecutive blocks of length `d`. -/
theorem Regular.blocks {f : Str v → ℕ} (hf : Regular d f) {rank : Equiv.Perm (Str v)}
    (sorted : ∀ w w', f w < f w' → num (rank w) < num (rank w')) (w w' : Str v) :
    f w = f w' ↔ num (rank w) / d = num (rank w') / d := by
  -- The block of `w` begins at the number of entries with a smaller value.
  have start (w) : 0 < d ∧ num (rank w) / d * d = {x | f x < f w}.ncard := by
    have smaller : Regular d fun x : {x // f x < f w} => f x := fun x =>
      (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype (q := (f · = f x)) fun e => e.trans_lt x.2)).trans (hf x)
    obtain ⟨q, hq⟩ : d ∣ {x | f x < f w}.ncard :=
      Dvd.intro_left _ (smaller.card_range_mul.trans Fintype.card_eq_nat_card)
    let earlier : Set (Str v) := {x | num (rank x) < num (rank w)}
    have count : earlier.ncard = num (rank w) :=
      (Set.ncard_preimage_of_injective_subset_range (s := {q | num q < num (rank w)}) rank.injective (by simp)).trans
        (ncard_num_lt (num_lt _).le)
    have lower : {x | f x < f w}.ncard ≤ earlier.ncard := Set.ncard_le_ncard fun x => sorted x w
    have within : earlier ⊂ {x | f x < f w} ∪ {x | f x = f w} :=
      ⟨fun x h => (not_lt.1 fun lt => lt_asymm (sorted w x lt) h).lt_or_eq,
        fun le => lt_irrefl (num (rank w)) (le (.inr rfl))⟩
    have upper := (Set.ncard_lt_ncard within).trans_le (Set.ncard_union_le _ _)
    rw [show {x | f x = f w}.ncard = d from hf w] at upper
    rw [count, hq] at lower upper
    rw [Nat.div_eq_of_lt_le (k := q) (by rwa [mul_comm]) (by rwa [add_mul, one_mul, mul_comm]), hq, mul_comm]
    exact ⟨by omega, rfl⟩
  have apart (w w') (h : f w < f w') : num (rank w) / d ≠ num (rank w') / d := fun e =>
    have fewer : {x | f x < f w} ⊂ {x | f x < f w'} := ⟨fun _ h' => lt_trans h' h, fun le => lt_irrefl (f w) (le h)⟩
    (Set.ncard_lt_ncard fewer).ne (by rw [← (start w).2, ← (start w').2, e])
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_right (start w).1 (by rw [(start w).2, (start w').2, e]),
    fun e => le_antisymm (not_lt.1 fun h => apart _ _ h e.symm) (not_lt.1 fun h => apart _ _ h e)⟩

theorem Regular.blocks_of_strings {m : ℕ} {f : Str v → Str m} (hf : Regular d f) {rank : Equiv.Perm (Str v)}
    (sorted : ∀ w w', num (f w) < num (f w') → num (rank w) < num (rank w')) (w w' : Str v) :
    f w = f w' ↔ num (rank w) / d = num (rank w') / d :=
  num_injective.eq_iff.symm.trans ((hf.congr fun _ _ => num_injective.eq_iff.symm).blocks sorted w w')

/-- The strings can be sorted by any key, and their positions in the sorted list are themselves strings. -/
theorem exists_sorting (key : Str v → ℕ) :
    ∃ rank : Equiv.Perm (Str v), ∀ w w', key w < key w' → num (rank w) < num (rank w') := by
  refine ⟨(binEquiv v).permCongr (Tuple.sort (key ∘ binEquiv v)).symm, fun w w' lt => ?_⟩
  have value (j) : num (binEquiv v j) = j := num_bin j.2
  simp only [Equiv.permCongr_apply, value]
  exact (Tuple.monotone_sort (key ∘ binEquiv v)).reflect_lt (by simpa using lt)

end

variable [Regime] {s : Scale} {v : Index → ℕ}

/-- A small circuit can test whether the rank of an entry, or the number of its block, is below a given threshold. -/
def HasThresholds (s : Scale) (rank : ∀ i, Equiv.Perm (Str (v i))) : Prop :=
  ∀ d θ : Index → ℕ, Small s fun i w => num (rank i w) / d i < θ i

/-- The entries can be sorted by any small key, with ties broken by position. -/
theorem exists_rank {key : ∀ i, Str (v i) → ℕ} (hkey : SmallNat s key) : ∃ rank : ∀ i, Equiv.Perm (Str (v i)),
    HasThresholds s rank ∧ ∀ i w w', key i w < key i w' → num (rank i w) < num (rank i w') := by
  choose rank sorted using fun i => exists_sorting fun w => key i w * 2 ^ v i + num w
  have full : SmallNat s fun i w => key i w * 2 ^ v i + num w := by small
  refine ⟨rank, fun d θ => full.initialSegment fun i w w' le => ?_,
    fun i w w' lt => sorted i w w' (mul_add_num_lt lt w w')⟩
  rcases le.eq_or_lt with same | lt
  · rw [eq_of_mul_add_num_eq same]
    exact id
  · exact (Nat.div_le_div_right (sorted i w w' lt).le).trans_lt

end LossyFunctions
