import SecretSBoxes.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# Reductions between assumptions

Both parts of an encryption theorem survive a reduction that multiplies the size by a power of `N`. So each step of a proof
is stated once, and serves for polynomial and for subexponential hardness alike.
-/

namespace SecretSBoxes
open Filter

variable {hard hard' : (w M Z : ℕ) → Prop} {ρ ρ' : ℝ}

/-- What holds for all large numbers holds for `N` at all large word lengths. -/
theorem for_large_N {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ w in atTop, P (N w) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h

theorem floor_N_rpow_natCast (w k : ℕ) : ⌊(N w : ℝ) ^ (k : ℝ)⌋₊ = N w ^ k := by
  rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]

theorem floor_N_rpow_mono (w : ℕ) (h : ρ' ≤ ρ) : ⌊(N w : ℝ) ^ ρ'⌋₊ ≤ ⌊(N w : ℝ) ^ ρ⌋₊ :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (one_le_N w) h)

/-- A stronger assumption gives public keys too. -/
theorem GivesPublicKeys.of_imp (h : GivesPublicKeys hard' ρ')
    (imp : ∀ᶠ w in atTop, ∀ Z, hard w ⌊(N w : ℝ) ^ ρ⌋₊ Z → hard' w ⌊(N w : ℝ) ^ ρ'⌋₊ Z) : GivesPublicKeys hard ρ where
  polynomial isHard := h.polynomial fun c => by
    filter_upwards [imp, isHard c] with w imp isHard using imp _ isHard
  subexponential := fun ⟨δ, pos, isHard⟩ => h.subexponential ⟨δ, pos, by
    filter_upwards [imp, isHard] with w imp isHard using imp _ isHard⟩

/-- A reduction may lose a factor `N ^ c` in the size. -/
theorem GivesPublicKeys.of_reduction (h : GivesPublicKeys hard' ρ') (c : ℕ) (smaller : ∀ w M, Antitone (hard w M))
    (reduce : ∀ᶠ w in atTop, ∀ Z ≥ 1, hard w ⌊(N w : ℝ) ^ ρ⌋₊ (Z * N w ^ c) → hard' w ⌊(N w : ℝ) ^ ρ'⌋₊ Z) :
    GivesPublicKeys hard ρ where
  polynomial isHard := h.polynomial fun q => by
    filter_upwards [reduce, isHard (q + c)] with w reduce isHard
    exact reduce _ (Nat.one_le_pow _ _ (N_pos w)) (by rwa [← pow_add])
  subexponential := fun ⟨δ, pos, isHard⟩ => h.subexponential ⟨δ / 2, half_pos pos, by
    have room : ∀ᶠ n : ℕ in atTop, 2 ^ ⌊(n : ℝ) ^ (δ / 2)⌋₊ * n ^ c ≤ 2 ^ ⌊(n : ℝ) ^ δ⌋₊ := by growth
    filter_upwards [reduce, isHard, for_large_N room] with w reduce isHard room
    exact reduce _ Nat.one_le_two_pow (smaller _ _ room isHard)⟩

/-- With `N ^ ρ` samples, `hard` implies `hard'`, at the cost of a fixed power of `N` in the size. -/
def Implies (ρ : ℝ) (hard hard' : (w M Z : ℕ) → Prop) : Prop :=
  ∃ c : ℕ, ∀ᶠ w in atTop, ∀ Z ≥ 1, ∀ Z' ≥ Z * N w ^ c, hard w ⌊(N w : ℝ) ^ ρ⌋₊ Z' → hard' w ⌊(N w : ℝ) ^ ρ⌋₊ Z

theorem Implies.and {hard'' : (w M Z : ℕ) → Prop} : Implies ρ hard hard' → Implies ρ hard hard'' →
    Implies ρ hard fun w M Z => hard' w M Z ∧ hard'' w M Z
  | ⟨a, first⟩, ⟨b, second⟩ => ⟨a + b, by
    filter_upwards [first, second] with w first second Z pos Z' room isHard
    have room {c : ℕ} (le : c ≤ a + b) := (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right (N_pos w) le)).trans room
    exact ⟨first Z pos Z' (room (by omega)) isHard, second Z pos Z' (room (by omega)) isHard⟩⟩

theorem Implies.givesPublicKeys : Implies ρ hard hard' → GivesPublicKeys hard' ρ → GivesPublicKeys hard ρ
  | ⟨c, reduce⟩, h =>
    have larger : GivesPublicKeys (fun w M Z => ∃ Z' ≥ Z, hard w M Z') ρ :=
      h.of_reduction c (fun _ _ _ _ le ⟨Z', ge, isHard⟩ => ⟨Z', le.trans ge, isHard⟩) <|
        reduce.mono fun _ reduce Z pos ⟨Z', room, isHard⟩ => reduce Z pos Z' room isHard
    larger.of_imp (.of_forall fun _ Z isHard => ⟨Z, le_rfl, isHard⟩)

end SecretSBoxes
