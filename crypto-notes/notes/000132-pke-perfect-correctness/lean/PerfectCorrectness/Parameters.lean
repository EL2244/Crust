import PerfectCorrectness.Definitions
import Shared.Cryptography.Basic

/-!
# What the constructions need

The constructions of Section 8 take a hard function `h` on `ℓ` bits and a key length `λ`, both chosen in terms of the
security parameter `n` of the new scheme. Section 9 supplies them. This file is where the two meet.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

/-- A hard function and a key length, for primitives that are secure at the level `L`. The exponent `b` says how hard: `h`
needs more than `λ ^ b` gates. Each construction works once `b` is large enough. -/
structure Parameters (L : Level) (b : ℕ) where
  /-- The paper's `λ`: the length of the keys, and the security parameter at which the old scheme runs. -/
  keyLength : ℕ → ℕ
  /-- The paper's `ℓ`. -/
  inputLength : ℕ → ℕ
  /-- The hard function. -/
  h : ∀ n, Str (inputLength n) → F2
  /-- No circuit that is built from a few keys is large enough to compute `h`. -/
  hard : ∀ n, ¬HasCirc (h n) (keyLength n ^ b)
  /-- Keys of `λ` bits withstand every polynomial in `n`. -/
  secure : ∀ {P}, L P → Monotonic P → Polynomially fun n => P (keyLength n)
  /-- The honest parties compute `λ`, `ℓ` and `h` in time `poly(n)`. -/
  ptime_keyLength : PTime enc keyLength
  ptime_inputLength : PTime enc inputLength
  efficient : Efficient h
  /-- They also have time for `2 ^ (ℓ² / log λ)` copies of a scheme. -/
  affordable : PolyBounded fun n => 2 ^ (inputLength n ^ 2 / Nat.log 2 (keyLength n))
  /-- A large `b` also makes the keys long, so the old scheme is never run at a small security parameter. -/
  le_keyLength : ∀ n, b ≤ keyLength n
  /-- The index of a copy fits into an input of the pseudorandom function. -/
  inputLength_le : ∀ n, inputLength n ^ 2 ≤ keyLength n
  /-- The old scheme is scaled down and not up, so it sends no more messages than it did. -/
  keyLength_le : ∀ᶠ n in atTop, keyLength n ≤ n

namespace Parameters
variable {L : Level} {b : ℕ}

/-- The conditions need only be checked for large `n`, since `n` can be replaced by `max n n₀`. -/
theorem of_eventually {κ ℓ : ℕ → ℕ} (h : ∀ n, Str (ℓ n) → F2) (hard : ∀ᶠ n in atTop, ¬HasCirc (h n) (κ n ^ b))
    (secure : ∀ {P}, L P → Monotonic P → Polynomially fun n => P (κ n))
    (ptime_keyLength : PTime enc κ) (ptime_inputLength : PTime enc ℓ) (efficient : Efficient h)
    (affordable : PolyBounded fun n => 2 ^ (ℓ n ^ 2 / Nat.log 2 (κ n)))
    (lengths : ∀ᶠ n in atTop, b ≤ κ n ∧ ℓ n ^ 2 ≤ κ n ∧ κ n ≤ n) :
    ∃ (p : Parameters L b) (n₀ : ℕ), ∀ n, p.keyLength n = κ (max n n₀) := by
  obtain ⟨n₀, large⟩ := eventually_atTop.1 (hard.and lengths)
  replace large (n : ℕ) := large (max n n₀) (le_max_right ..)
  have same : ∀ᶠ n in atTop, max n n₀ = n := (eventually_ge_atTop n₀).mono fun _ => max_eq_left
  have shift : PTime enc fun n => max n n₀ := by ptime
  exact ⟨{
    keyLength n := κ (max n n₀)
    inputLength n := ℓ (max n n₀)
    h n := h (max n n₀)
    hard n := (large n).1
    secure given hP := (secure given hP).imp (same.mono fun n eq S ε => by rw [eq]; exact id)
    ptime_keyLength := ptime_keyLength.pull _ shift
    ptime_inputLength := ptime_inputLength.pull _ shift
    efficient := by efficient [efficient.call]
    affordable := affordable.comp (PolyBounded.id.max (.const n₀))
    le_keyLength n := (large n).2.1
    inputLength_le n := (large n).2.2.1
    keyLength_le := same.mono fun n eq => (large n).2.2.2.trans eq.le }, n₀, fun _ => rfl⟩

/-- What holds at all large key lengths holds at those of the parameters, once `b` is large. -/
theorem eventually_keyLength {Q : ℕ → Prop} (h : ∀ᶠ l in atTop, Q l) :
    ∀ᶠ b in atTop, ∀ (p : Parameters L b) n, Q (p.keyLength n) :=
  let ⟨l₀, large⟩ := eventually_atTop.1 h
  (eventually_ge_atTop l₀).mono fun _ le p n => large _ (le.trans (p.le_keyLength n))

theorem polyBounded_keyLength (p : Parameters L b) : PolyBounded p.keyLength :=
  polyBounded_of_pbound p.ptime_keyLength.pbound

/-- The truth table of `h` has polynomial length. -/
theorem polyBounded_table (p : Parameters L b) : PolyBounded fun n => 2 ^ p.inputLength n := by
  refine (p.affordable.add (p.polyBounded_keyLength.add (.const 2))).mono fun n => ?_
  have short := p.inputLength_le n
  generalize p.inputLength n = ℓ, p.keyLength n = κ at *
  obtain tiny | large := lt_or_ge κ 2
  · have : ℓ ≤ 1 := by have := Nat.le_self_pow two_ne_zero ℓ; omega
    exact le_add_left (le_add_left (Nat.pow_le_pow_right two_pos this))
  obtain le | le := le_total ℓ (Nat.log 2 κ)
  · exact le_add_left (le_add_right (Nat.pow_le_of_le_log (by omega) le))
  · refine le_add_right (Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le (Nat.log_pos one_lt_two large)).2 ?_))
    exact (sq ℓ).ge.trans' (Nat.mul_le_mul_left ℓ le)

end Parameters
end PerfectCorrectness
