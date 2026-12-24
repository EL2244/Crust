import MALowerBound.Background.Fields

/-!
# The parameters of the learner (Definition 8.3)

The paper allows every admissible field, and later takes the least one. We take the least one at once, so that the four
numbers `M`, `D`, `S` and `J` are arbitrary and everything else is polynomial in them. We write `D + 1` and `J + 1`
where the paper has `D` and `J`, which it assumes to be positive.
-/

noncomputable section

namespace MALowerBound

open Complexity

/-- What the learner is told in advance. -/
structure Parameters where
  /-- The number of variables. -/
  M : ℕ
  /-- A bound on the degree. -/
  D : ℕ
  /-- The length of a description. -/
  S : ℕ
  /-- The number of polynomials that are learned with the same coins. -/
  J : ℕ

instance : Coded Parameters :=
  .comap (fun π => (π.M, π.D, π.S, π.J)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

namespace Parameters

variable (π : Parameters)

/-- The number of points in a batch. -/
def T : ℕ := 2 * π.S + 1

/-- The number of seeds that are tried. -/
def R : ℕ := 8 * π.T * (π.J + 1)

/-- The square root of the size of the field has to be at least this. -/
def admissible : ℕ := 6400 * (π.D + 1) * π.T ^ 4 * π.R

/-- The square root of the size of the field is `2 ^ (h + 1)`. -/
@[irreducible] def h : ℕ := π.admissible.log2

/-- The learner works over the field `𝔽 κ`, which has `2 ^ (κ + 1)` elements. -/
@[irreducible] def κ : ℕ := 2 * π.h + 1

/-- The number of curves that vote. -/
def N : ℕ := 8 * ((π.M + 1) * (π.κ + 1))

/-- The number of coins, which make up two seeds and `N` curves. -/
def r : ℕ := (2 * 2 ^ ((π.M * (π.κ + 1)).log2 + 1) * π.M + π.N * (2 * π.M + 1)) * (π.κ + 1)

/-! ## The field is large enough -/

theorem T_pos : 0 < π.T := Nat.succ_pos _

theorem card_eq_sq : 2 ^ (π.κ + 1) = 2 ^ (π.h + 1) * 2 ^ (π.h + 1) := by
  rw [← pow_add, κ]
  congr 1
  omega

theorem admissible_le_root : π.admissible ≤ 2 ^ (π.h + 1) := by
  rw [h]
  exact Nat.lt_log2_self.le

/-- The lower bounds on the size of the field that follow are all cases of this one. -/
theorem le_card {c d t r : ℕ} (hc : c ≤ 6400) (hd : d ≤ π.D + 1) (ht : t ≤ π.T) (hr : r ≤ π.R) :
    c * d * t * r ≤ 2 ^ (π.κ + 1) :=
  calc c * d * t * r ≤ π.admissible :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hd) (ht.trans (Nat.le_self_pow (by decide) _))) hr
    _ ≤ 2 ^ (π.h + 1) := π.admissible_le_root
    _ ≤ 2 ^ (π.κ + 1) := π.card_eq_sq ▸ Nat.le_mul_self _

theorem J_lt_R : π.J < π.R := Nat.le_mul_of_pos_left (π.J + 1) (Nat.mul_pos (by decide) π.T_pos)

theorem R_le_card : π.R ≤ 2 ^ (π.κ + 1) := by
  simpa using π.le_card (c := 1) (d := 1) (by decide) (by omega) π.T_pos le_rfl

theorem T_le_card : 82 * π.T ≤ 2 ^ (π.κ + 1) := by
  simpa using π.le_card (c := 82) (d := 1) (r := 1) (by decide) (by omega) le_rfl (Nat.zero_lt_of_lt π.J_lt_R)

theorem J_le_card : 4 * (π.J + 1) ≤ 2 ^ (π.κ + 1) := by
  simpa using π.le_card (c := 4) (d := 1) (by decide) (by omega) π.T_pos π.J_lt_R

/-- The field is also large enough for Arthur's tests. -/
theorem large : 3 * π.J * π.D ≤ 2 ^ (π.κ + 1) := by
  rw [Nat.mul_right_comm]
  simpa using π.le_card (c := 3) (d := π.D) (by decide) (by omega) π.T_pos π.J_lt_R.le

/-- The number of coins is quadratic in the number of bits of a point. -/
theorem r_le : π.r ≤ 20 * ((π.M + 1) * (π.κ + 1)) ^ 2 := by
  have seed : 2 ^ (π.M * (π.κ + 1)).log2 ≤ (π.M + 1) * (π.κ + 1) := by
    rw [Nat.succ_mul]
    rcases eq_or_ne (π.M * (π.κ + 1)) 0 with zero | pos
    · simp [zero]
    · exact (Nat.log2_self_le pos).trans (Nat.le_add_right ..)
  calc π.r ≤ (2 * ((π.M + 1) * (π.κ + 1) * 2) * (π.M + 1) + π.N * (2 * (π.M + 1))) * (π.κ + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul (by rw [pow_succ]; omega) (by omega))
          (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by rw [N]; ring

/-! ## Everything is polynomial, and easy to compute -/

variable {α : Type} {e : α → Tree} {π : α → Parameters}

@[ptime] theorem ptime_mk {M D S J : α → ℕ} (hM : PTime e M) (hD : PTime e D) (hS : PTime e S) (hJ : PTime e J) :
    PTime e fun a => Parameters.mk (M a) (D a) (S a) (J a) := hM.pair (hD.pair (hS.pair hJ))

theorem ptime_fields (hπ : PTime e π) : PTime e fun a => ((π a).M, (π a).D, (π a).S, (π a).J) := hπ

@[ptime] theorem ptime_M (hπ : PTime e π) : PTime e fun a => (π a).M := (ptime_fields hπ).fst
@[ptime] theorem ptime_D (hπ : PTime e π) : PTime e fun a => (π a).D := (ptime_fields hπ).snd.fst
@[ptime] theorem ptime_S (hπ : PTime e π) : PTime e fun a => (π a).S := (ptime_fields hπ).snd.snd.fst
@[ptime] theorem ptime_J (hπ : PTime e π) : PTime e fun a => (π a).J := (ptime_fields hπ).snd.snd.snd
@[ptime] theorem ptime_T (hπ : PTime e π) : PTime e fun a => (π a).T := by unfold T; ptime
@[ptime] theorem ptime_R (hπ : PTime e π) : PTime e fun a => (π a).R := by unfold R; ptime
@[ptime] theorem ptime_admissible (hπ : PTime e π) : PTime e fun a => (π a).admissible := by unfold admissible; ptime
@[ptime] theorem ptime_h (hπ : PTime e π) : PTime e fun a => (π a).h := by unfold h; ptime
@[ptime] theorem ptime_κ (hπ : PTime e π) : PTime e fun a => (π a).κ := by unfold κ; ptime
@[ptime] theorem ptime_N (hπ : PTime e π) : PTime e fun a => (π a).N := by unfold N; ptime

@[ptime] theorem small_root (hπ : PTime e π) : PBound e fun a => 2 ^ (π a).h :=
  (ptime_admissible hπ).pbound.two_pow_of_le_log 1 fun _ => by rw [h, one_mul]

/-- The field has polynomial size. -/
@[ptime] theorem small_field (hπ : PTime e π) : PBound e fun a => 2 ^ (π a).κ :=
  (((small_root hπ).mul (small_root hπ)).mul (.const 2)).of_le fun _ => by rw [κ, pow_succ, two_mul, pow_add]

end Parameters

end MALowerBound
