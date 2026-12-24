import SatTimeSpace.FullExponent.Joining
/-!
# Concatenations of 2^u strings of 2^x bits
-/
namespace SatTimeSpace.Joining

/-! ## Positions -/

theorem position_div_mod {x i : ℕ} (j : ℕ) (hi : i < 2 ^ x) :
    (j * 2 ^ x + i) / 2 ^ x = j ∧ (j * 2 ^ x + i) % 2 ^ x = i :=
  (Nat.div_mod_unique (Nat.two_pow_pos x)).2 ⟨by ring, hi⟩

theorem position_lt {x u i j : ℕ} (hj : j < 2 ^ u) (hi : i < 2 ^ x) :
    j * 2 ^ x + i < 2 ^ (x + u) := by
  rw [pow_add]; nlinarith

theorem string_lt {x u t : ℕ} (h : t < 2 ^ (x + u)) : t / 2 ^ x < 2 ^ u :=
  Nat.div_lt_of_lt_mul (Nat.pow_add .. ▸ h)

theorem subarray_bit {x j i : ℕ} (Z : BitArray) (hi : i < 2 ^ x) :
    (subarray x j Z).bit i = Z.bit (j * 2 ^ x + i) := by
  simp [subarray, hi]

/-- Strings that exist one by one can be concatenated. -/
theorem exists_concatenation (x u : ℕ) (P : ℕ → BitArray → Prop)
    (each : ∀ j < 2 ^ u, ∃ A : BitArray, A.logLength = x ∧ P j A) :
    ∃ Z : BitArray, Z.logLength = x + u ∧ ∀ j < 2 ^ u, P j (subarray x j Z) := by
  have : Nonempty BitArray := ⟨0, fun _ => false, fun _ _ => rfl⟩
  choose! A length holds using each
  let Z : BitArray := ⟨x + u, fun t => decide (t < 2 ^ (x + u)) && (A (t / 2 ^ x)).bit (t % 2 ^ x),
    fun t beyond => by simp [beyond.not_gt]⟩
  refine ⟨Z, rfl, fun j hj => ?_⟩
  rw [BitArray.ext (A := subarray x j Z) (length j hj).symm fun i (hi : i < 2 ^ x) => by
    simp only [subarray_bit _ hi, Z, position_lt hj hi, position_div_mod j hi, decide_true,
      Bool.true_and]]
  exact holds j hj

/-! ## Machines on a concatenation -/

variable {α : Type} [Enc α] {ok : α → ℕ → Prop} {x u S j : α → ℕ} {Z : α → BitArray} {n : α → ℚ}

@[pt] theorem subarray_row_pt {σ : Type} [Enc σ] [Data σ] {i : α → ℕ} (hx : Small x)
    (hj : PolyTime j) (hZ : PolyTime Z) (hS : Small S) (hi : PolyTime i) :
    PolyTime fun w => ((subarray (x w) (j w) (Z w)).row (S w) (i w) : σ) := by
  dsimp only [BitArray.row, subarray]; pt

/-- To run a machine on one of the strings, guess a copy of it and compare. -/
theorem on_subarray {Q : α → BitArray → Prop} (hx : Small x) (hj : PolyTime j) (hZ : PolyTime Z)
    (time : (fun w => (x w : ℚ)) ≼ n)
    (accepted : NTime (fun w : α × BitArray => ok w.1) (fun w => Q w.1 w.2) (fun w => n w.1)) :
    NTime ok (fun w => Q w (subarray (x w) (j w) (Z w))) n := by
  have compared : NTime (fun w : α × BitArray => ok w.1)
      (fun w => ∀ i < 2 ^ x w.1, w.2.bit i = (Z w.1).bit (j w.1 * 2 ^ x w.1 + i))
      (fun w => n w.1) :=
    NTime.test_all (j := fun w => x w.1) (by pt) (by pt) (fun _ => le_rfl)
      (time.comp (φ := fun w : α × BitArray => w.1) (by pt))
  refine (NTime.guess_array (d := x)
    (R := fun w A => Q w A ∧ ∀ i < 2 ^ x w, A.bit i = (Z w).bit (j w * 2 ^ x w + i))
    (accepted.and compared) hx time).iff fun w => ⟨?_, ?_⟩
  · exact fun holds => ⟨_, rfl, holds, fun i hi => subarray_bit _ hi⟩
  · intro ⟨A, length, holds, copy⟩
    rwa [BitArray.ext (A := subarray (x w) (j w) (Z w)) length.symm
      fun i hi => (subarray_bit _ hi).trans (copy i hi).symm]

/-- A quick test is made at every position of every string. -/
theorem all_pairs {R : α → ℕ → ℕ → Prop} (hx : Small x) (hu : Small u)
    (quick : PolyPred fun w : (α × ℕ) × ℕ => R w.1.1 w.1.2 w.2)
    (time : (fun w => ((x w + u w : ℕ) : ℚ)) ≼ n) :
    NTime ok (fun w => ∀ j < 2 ^ u w, ∀ i < 2 ^ x w, R w j i) n := by
  have oneString : NTime (fun w : α × ℕ => ok w.1) (fun w => ∀ i < 2 ^ x w.1, R w.1 w.2 i)
      (fun w => (x w.1 : ℚ)) :=
    NTime.test_all (R := fun (w : α × ℕ) i => R w.1 w.2 i) (j := fun w => x w.1) quick (by pt)
      (fun _ => le_rfl) (LogLe.refl _)
  exact (NTime.all (n := fun w => (x w : ℚ)) (R := fun w j => ∀ i < 2 ^ x w, R w j i)
    (I := fun w => 2 ^ u w) (j := u) oneString (by pt) (fun _ => le_rfl)
    fun _ => Nat.cast_nonneg _).mono ((LogLe.of_le fun w => by push_cast; linarith).trans time)

/-! ## Arrays of 2^x short rows in place of strings of 2^x bits -/

/-- Their concatenation is hardly longer. -/
theorem joined_rows_short (rows : Poly S) :
    (fun p => ((rowDepth (x p) (S p) + u p : ℕ) : ℚ)) ≼ fun p => ((x p + u p : ℕ) : ℚ) := by
  simpa only [Nat.cast_add] using (LogLe.rowDepth (j := x) rows).add (LogLe.refl fun p => (u p : ℚ))

/-- And it is still at least the κ-th power of the length of one array. -/
theorem joined_rows_long {κ : ℚ} (hκ : 0 ≤ κ) (rows : Poly S)
    (long : (fun p => κ * (x p : ℚ)) ≼ fun p => ((x p + u p : ℕ) : ℚ)) :
    (fun p => κ * (rowDepth (x p) (S p) : ℚ)) ≼
      fun p => ((rowDepth (x p) (S p) + u p : ℕ) : ℚ) :=
  ((LogLe.smul hκ (LogLe.rowDepth rows)).trans long).trans <| LogLe.of_le fun _ =>
    Nat.cast_le.2 (Nat.add_le_add_right (le_rowDepth _ _) _)

end SatTimeSpace.Joining
