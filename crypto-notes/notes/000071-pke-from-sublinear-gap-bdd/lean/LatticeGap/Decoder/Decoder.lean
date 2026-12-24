import LatticeGap.Decoder.Frequencies
import LatticeGap.Decoder.Normalize
import LatticeGap.Decoder.Parities
import LatticeGap.Decoder.Rounds
import LatticeGap.Simulation.Hybrids
import LatticeGap.Simulation.Simulators
/-!
# The decoder (Proposition 9.4)

In each round the decoder learns the next binary digit of every coordinate of the closest point. It knows neither which
step of the hybrid argument the distinguisher notices, nor how much noise the offset contributes. So it tries every
step, with every amount of added noise on a fine grid.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Matrix

/-! ## The algorithm -/

/-- The simulator for one step, in one exchange. -/
def stepSimulator {n : ℕ} (q : Modulus n) (s : Step n) (Q : Query n) : Law (Exchange n q.val) :=
  s.elim (cipherSimulator q Q) fun (μ, h) => withMessage (keySimulator q Q h) μ

/-- The simulator for the step `s` in the exchange `j` of a whole view. -/
def simulator (P : PrimeChoice) {n : ℕ} (ℓ j : ℕ) (s : Step n) (Q : Query n) : Law (View n ℓ) :=
  (P.law n).bind fun q => (stepSimulator q s Q).bind (embed ℓ j)

namespace Input
variable (P : PrimeChoice) (x : Input)

/-- Probabilities are measured in multiples of `1 / accuracy`. -/
def accuracy : ℕ := 41 * (x.n + 1) ^ 2 * (x.inverseAdvantage + 1)

/-- The amounts of added noise are `1 / grid` apart. -/
def grid : ℕ := (2 * side x.n + 1) * x.accuracy

/-- An exchange, a step, and an amount of noise. -/
abbrev Setting := Fin (x.ℓ + 1) × Step x.n × Fin (x.grid + 1)

/-- How often each question is repeated. -/
def repetitions : ℕ := x.accuracy ^ 2 * (Fintype.card (Option (Fin x.n) × x.Setting) + 1 +
  (digitsNeeded (normalGram x.n x.target x.radius.val) + (x.n + 1)))

/-- The questions of one round: a coordinate (or `none`, for the zero query), a setting, and the number of the
repetition. -/
abbrev Question := (Option (Fin x.n) × x.Setting) × Fin (x.repetitions + 1)

/-- The parity query for the next digit of a coordinate. -/
def query (digits : List (Fin x.n → F2)) (coordinate : Option (Fin x.n)) (noise : ℕ) : Query x.n where
  gram := normalGram x.n x.target x.radius.val
  target := remaining (normalTarget x.n x.target x.radius.val) digits
  mask a := if coordinate = some a then 1 else 0
  τ := ⟨1 / 2 + noise / x.grid⟩

/-- The view that is shown to the distinguisher. -/
def ask (digits : List (Fin x.n → F2)) (i : Option (Fin x.n) × x.Setting) : Law (View x.n x.ℓ) :=
  simulator P x.ℓ i.2.1 i.2.2.1 (x.query digits i.1 i.2.2.2)

/-- The law of the next digits, given the earlier ones. -/
def round (D : View x.n x.ℓ → Law F2) (digits : List (Fin x.n → F2)) : Law (Fin x.n → F2) :=
  (Law.pi fun i : x.Question => (x.ask P digits i.1).bind D).map (readParities x.accuracy)

/-- The lattice point that has the given lowest digits, and whose higher digits are found by rounding. -/
def answer (digits : List (Fin x.n → F2)) : Fin x.target.basis.dim → Binary ℤ :=
  x.target.basis.point (resize x.target.basis.rank (complete (normalTarget x.n x.target x.radius.val) digits))

/-- The decoder, with ideal Gaussians. -/
def decode (D : View x.n x.ℓ → Law F2) : Law (Fin x.target.basis.dim → Binary ℤ) :=
  (inRounds (x.round P D) (digitsNeeded (normalGram x.n x.target x.radius.val))).map x.answer

/-! ## Why it works -/

variable {P x} {D : View x.n x.ℓ → Law F2}

theorem accuracy_pos : 0 < x.accuracy := by unfold accuracy; positivity

/-- Whatever the length of the offset, some setting makes the noise nearly right, and is noticed. -/
theorem exists_setting
    (notices : ∃ j < x.ℓ, ∃ s, 10 * (1 / x.accuracy) < advantage D (hybrid P x.ℓ j s 0 1) (hybrid P x.ℓ j s 1 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃ c : x.Setting, 8 * (1 / x.accuracy) ≤
      advantage D (hybrid P x.ℓ c.1 c.2.1 0 (1 / 2 + c.2.2 / x.grid + r / 2))
        (hybrid P x.ℓ c.1 c.2.1 1 (1 / 2 + c.2.2 / x.grid + r / 2)) := by
  obtain ⟨j, hj, s, far⟩ := notices
  have accuracy : (0 : ℝ) < x.accuracy := mod_cast x.accuracy_pos
  have grid : (0 : ℝ) < x.grid := by rw [Input.grid]; push_cast; positivity
  have lower := (le_div_iff₀ grid).2 (Nat.le_ceil ((1 - r) / 2 * x.grid))
  have upper := div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ (1 - r) / 2) grid.le)).le grid.le
  have le : ⌈(1 - r) / 2 * x.grid⌉₊ ≤ x.grid := Nat.ceil_le.2 (mul_le_of_le_one_left grid.le (by linarith))
  generalize ⌈(1 - r) / 2 * x.grid⌉₊ = i at lower upper le
  rw [add_div, mul_div_cancel_right₀ _ grid.ne'] at upper
  have small : (2 * side x.n + 1) * (1 / 2 + i / x.grid + r / 2 - 1) ≤ 1 / x.accuracy :=
    (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (1 / x.grid : ℝ)) (by positivity)).trans_eq
      (by rw [Input.grid]; push_cast; field_simp)
  have := advantage_le_of_replace D (H := (hybrid P x.ℓ j s · 1))
    (H' := (hybrid P x.ℓ j s · (1 / 2 + i / x.grid + r / 2)))
    fun σ => advantage_le_of_close D ((close_hybrid P x.ℓ j s σ (by linarith)).symm.mono small)
  exact ⟨(⟨j, by omega⟩, s, ⟨i, by omega⟩), by linarith⟩

/-- Each round is likely to find the next digits. -/
theorem pr_round_ne_le {y : Fin x.n → ℤ}
    (normal : IsNormalized (normalGram x.n x.target x.radius.val) (normalTarget x.n x.target x.radius.val) y)
    (simulates : ∀ j (s : Step x.n), Simulates (1 / x.accuracy) (simulator P x.ℓ j s) (hybrid P x.ℓ j s))
    (notices : ∃ j < x.ℓ, ∃ s, 10 * (1 / x.accuracy) < advantage D (hybrid P x.ℓ j s 0 1) (hybrid P x.ℓ j s 1 1))
    (r : ℕ) : (x.round P D ((List.range r).map (digit y))).pr (· ≠ digit y r) ≤
      1 / 2 ^ (digitsNeeded (normalGram x.n x.target x.radius.val) + (x.n + 1)) := by
  have normal := normal.remaining r
  have setting := exists_setting notices (quad_nonneg (Gram.posDef _) _) normal.near
  generalize hlength : quad _ (offset _ _) = length at setting
  refine pr_readParities_ne_le (test := fun i => (x.ask P _ i).bind D)
    (accepts := fun (c : x.Setting) σ => acceptance D (hybrid P x.ℓ c.1 c.2.1 σ (1 / 2 + c.2.2 / x.grid + length / 2)))
    x.accuracy_pos (Nat.le_succ _) (fun o c => ?_) setting
  have close := simulates c.1 c.2.1 (x.query ((List.range r).map (digit y)) o c.2.2) _ normal
    (le_add_of_nonneg_right (by positivity))
  have parity : (fun a => if o = some a then 1 else 0) ⬝ᵥ digit y r = o.elim 0 (digit y r) := by
    cases o <;> simp [dotProduct]
  simp only [query, hlength] at close
  push_cast at close
  exact parity ▸ advantage_le_of_close D close

/-- **Proposition 9.4.** If every step has a simulator and the distinguisher notices one step, the decoder succeeds. -/
theorem le_pr_decode (hn : 1 ≤ x.n) (bdd : x.target.IsBDD x.radius.val x.n (gap x.n))
    (simulates : ∀ j (s : Step x.n), Simulates (1 / x.accuracy) (simulator P x.ℓ j s) (hybrid P x.ℓ j s))
    (notices : ∃ j < x.ℓ, ∃ s, 10 * (1 / x.accuracy) < advantage D (hybrid P x.ℓ j s 0 1) (hybrid P x.ℓ j s 1 1)) :
    1 - 1 / 2 ^ (x.n + 1) ≤ (x.decode P D).pr x.target.IsClosest := by
  obtain ⟨y, normal, closest⟩ := bdd.normalize hn
  have wrong := (pr_inRounds_ne_le (digit y) (pr_round_ne_le normal simulates notices) _).trans
    (mul_inv_two_pow_add_le _ _)
  rw [Law.pr_not] at wrong
  rw [decode, Law.pr_map]
  refine (sub_le_comm.1 wrong).trans (Law.pr_mono _ ?_)
  rintro _ rfl
  rwa [answer, normal.complete_eq]

end Input
end LatticeGap
