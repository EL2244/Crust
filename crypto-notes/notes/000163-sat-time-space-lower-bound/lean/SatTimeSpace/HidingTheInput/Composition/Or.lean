import SatTimeSpace.HidingTheInput.Constructions
/-!
# Composition with OR

Every hiding of X has the ORs X, and computing the ORs is free for a nondeterministic machine whose
time is at least the length of Z.
-/
namespace SatTimeSpace.Hiding

theorem orBlocks_bit {x u i : ℕ} {Z : BitArray} (hi : i < 2 ^ x) :
    (orBlocks x u Z).bit i = true ↔ ∃ k < 2 ^ u, Z.bit (i * 2 ^ u + k) = true := by
  simp only [orBlocks, decide_eq_true_eq, hi, true_and]

theorem hiddenPosition_lt (h : List ℕ) (B u i : ℕ) : hiddenPosition h B u i < 2 ^ u := by
  rw [hiddenPosition, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add]
  cases h with
  | nil => exact Nat.two_pow_pos _
  | cons a l => exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- OR(Z_h(X)) = X for all h and X. -/
theorem orBlocks_hide (h : List ℕ) (B u : ℕ) {x : ℕ} {X : BitArray} (hX : X.logLength = x) :
    orBlocks x u (hide h B u x X.bit) = X := by
  refine BitArray.ext hX.symm fun i (hi : i < 2 ^ x) => ?_
  have block : ∀ k < 2 ^ u, ((hide h B u x X.bit).bit (i * 2 ^ u + k) = true ↔
      k = hiddenPosition h B u i ∧ X.bit i = true) := fun k hk => by
    have : (i * 2 ^ u + k) / 2 ^ u = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.add_zero]
    simp [hide, isHidden, this, hi, Nat.mod_eq_of_lt hk]
  have inside := hiddenPosition_lt h B u i
  rw [Bool.eq_iff_iff, orBlocks_bit hi]
  exact ⟨fun ⟨k, hk, one⟩ => ((block k hk).1 one).2,
    fun one => ⟨_, inside, (block _ inside).2 ⟨rfl, one⟩⟩⟩

/-- Bit `i` of `X` is the OR of block `i` of `Z`, in a form that a machine can check. -/
def IsOr (u : ℕ) (Z X : BitArray) (i : ℕ) : Prop :=
  (∃ k < 2 ^ u, X.bit i = true ∧ Z.bit (i * 2 ^ u + k) = true) ∨
    ∀ k < 2 ^ u, X.bit i = false ∧ Z.bit (i * 2 ^ u + k) = false

theorem isOr_iff {x u i : ℕ} {Z X : BitArray} (hi : i < 2 ^ x) :
    IsOr u Z X i ↔ (orBlocks x u Z).bit i = X.bit i := by
  have nonempty : ¬ ∀ k, 2 ^ u ≤ k := fun all => (Nat.two_pow_pos u).not_ge (all 0)
  rw [IsOr, Bool.eq_iff_iff (b := X.bit i), orBlocks_bit hi]
  cases X.bit i <;> simp [nonempty]

variable {α : Type} [Enc α]

/-- A nondeterministic machine guesses the ORs, checks them once, and goes on as before. -/
theorem compose_with_or {ok : α → ℕ → Prop} {Q : α → BitArray → ℕ → Prop} {x u : α → ℕ}
    (hx : Small x) (hu : Small u)
    (accepted : NTime (fun z : α × BitArray × ℕ => ok z.1) (fun z => Q z.1 z.2.1 z.2.2)
      (fun z => ((x z.1 + u z.1 : ℕ) : ℚ))) :
    NTime (fun z : α × BitArray × ℕ => ok z.1)
      (fun z => Q z.1 (orBlocks (x z.1) (u z.1) z.2.1) z.2.2)
      (fun z => ((x z.1 + u z.1 : ℕ) : ℚ)) := by
  have onGuess :=
    accepted.comp (φ := fun w : (α × BitArray × ℕ) × BitArray => (w.1.1, w.2, w.1.2.2)) (by pt)
  have oneBlock : NTime (fun w : ((α × BitArray × ℕ) × BitArray) × ℕ => ok w.1.1.1)
      (fun w => IsOr (u w.1.1.1) w.1.1.2.1 w.1.2 w.2) (fun w => (u w.1.1.1 : ℚ)) := by
    unfold IsOr
    exact NTime.or (NTime.guess_index (NTime.test (by pt)) (by pt))
      (NTime.test_all (by pt) (by pt) (fun _ => le_rfl) (LogLe.refl _))
  have allBlocks := NTime.all (ok := fun w : (α × BitArray × ℕ) × BitArray => ok w.1.1)
    (n := fun w => (u w.1.1 : ℚ)) (j := fun w => x w.1.1) (I := fun w => 2 ^ x w.1.1)
    (R := fun w => IsOr (u w.1.1) w.1.2.1 w.2)
    oneBlock (by pt) (fun _ => le_rfl) fun _ => Nat.cast_nonneg _
  refine (NTime.guess_array (ok := fun z : α × BitArray × ℕ => ok z.1) (d := fun z => x z.1)
    (R := fun z X => Q z.1 X z.2.2 ∧ ∀ i < 2 ^ x z.1, IsOr (u z.1) z.2.1 X i)
    (onGuess.and (allBlocks.mono (LogLe.of_le fun w => by simp))) (by pt)
    (LogLe.of_le fun z => by exact_mod_cast Nat.le_add_right _ _)).iff fun z => ⟨?_, ?_⟩
  · exact fun holds => ⟨_, rfl, holds, fun i hi => (isOr_iff hi).2 rfl⟩
  · intro ⟨X, length, holds, ors⟩
    rwa [BitArray.ext (A := orBlocks (x z.1) (u z.1) z.2.1) length.symm
      fun i hi => (isOr_iff hi).1 (ors i hi)]

end SatTimeSpace.Hiding
