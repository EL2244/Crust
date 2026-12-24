import WorstCaseLpn.RandomMatrices
import Shared.Complexity.Math.Sizes

/-! # Many secrets take the place of the noise

One copy of the generator evaluates every row of a hard matrix under `h` secrets, and rounds the `h` values to one bit. With
logarithmically many secrets, these bits look uniform up to a constant advantage. The sum of independent copies leaves only an
exponentially small one. -/

noncomputable section
namespace WorstCaseLpn.Generator
open Complexity Cryptography Finset

variable {k n m h l τ ν E S M : ℕ} {β ε : ℝ}

/-- The seed of one copy: a mask of `h` bits, and `h` secrets. -/
abbrev Seed (h n : ℕ) : Type := Str h × (Fin h → Str n)

/-- The output of one copy. The paper calls the rounding `Dec`. -/
def output (round : Str h → F2) (A : Fin m → Fin k → Fin n) (seed : Seed h n) : Str m :=
  fun i => round fun t => seed.1 t + parities A (seed.2 t) i

/-- One number `M` bounds the dimensions of the matrix, the number of possible rows, and the size of a table for the rounding. -/
structure Fits (k n m h M : ℕ) : Prop where
  two : 2 ≤ M
  terms : k ≤ M
  unknowns : n ≤ M
  rows : m ≤ M
  possibleRows : n ^ k ≤ M
  table : 2 ^ h ≤ M

theorem Fits.position (fits : Fits k n m h M) : len (Fin n) ≤ M :=
  len_fin.trans_le ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans fits.unknowns)

/-- What the XOR lemma and the rounding cost together. -/
theorem Fits.size_le (fits : Fits k n m h M) (secrets : 8 * (τ + 4) ≤ h) (copies : ν = E + τ + 3) :
    2 ^ (E + 20 * (ν + 1)) + M ^ 7 ≤ 2 ^ (42 * E) + M ^ 8 := by
  have := fits.table
  have rest : (2 ^ h) ^ 5 + M ^ 7 ≤ M ^ 8 := by monomial_bound fits.two
  rw [← pow_mul] at rest
  obtain le | le : E + 20 * (ν + 1) ≤ 42 * E ∨ E + 20 * (ν + 1) ≤ h * 5 := by omega
  all_goals linarith [Nat.pow_le_pow_right two_pos le, (42 * E).two_pow_pos, (h * 5).two_pow_pos]

theorem hasCirc_output (fits : Fits k n m h M) (round : Str h → F2) :
    HasCirc (fun p : (Fin m → Fin k → Fin n) × Seed h n => output round p.1 p.2) (M ^ 8) := by
  have mask (t : Fin h) : HasCirc (fun p : (Fin m → Fin k → Fin n) × Seed h n => p.2.1 t) 0 := IsProj.hasCirc (by fun_prop)
  have term (i : Fin m) (t : Fin h) (j : Fin k) := HasCirc.lookup (T := fun p : (Fin m → Fin k → Fin n) × Seed h n => p.2.2 t)
    (a := fun p => p.1 i j) (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have row (i : Fin m) := (HasCirc.table round).comp (f := fun p t => _) <|
    .pi_const fun t => (mask t).add (.sum univ fun j _ => term i t j)
  refine (HasCirc.pi_const row).mono ?_
  have := fits.position
  have := Nat.lt_two_pow_self.le.trans fits.table
  have ⟨two, _, _, _, _, _⟩ := fits
  simp only [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_fun, len_F2]
  monomial_bound two

/-- **One copy** looks uniform up to the advantage 1/4. -/
theorem one_copy (hard : HardMatrix k n (Fin m) β (S + M ^ 7) ε) (β0 : 0 ≤ β) (β1 : β ≤ 1) (fits : Fits k n m h M)
    (few : m ≤ 2 ^ τ) (secrets : 8 * (τ + 4) ≤ β ^ 2 * h) (advantage : h * ε ≤ 1 / 8) :
    ∃ (𝒜 : Law (Fin m → Fin k → Fin n)) (round : Str h → F2), Secure 𝒜 (output round) S (1 / 4) := by
  obtain ⟨𝒜, hard⟩ := hard
  have cost : m * (n ^ k * 2 * (k * len (Fin n) + 3)) ≤ M ^ 7 := by
    have := fits.position
    have ⟨two, _, _, _, _, _⟩ := fits
    monomial_bound two
  have errors : (m / 2 ^ (τ + 3) : ℝ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by rw [pow_add]; omega : m * 8 ≤ 1 * 2 ^ (τ + 3))
  obtain ⟨round, secure⟩ := rounding_replaces_noise (h := h) (τ + 3) β0 β1 (by push_cast; linarith)
    (Indist.mono hard (Nat.add_le_add_left cost S) le_rfl)
  exact ⟨𝒜, round, Indist.mono secure le_rfl (by linarith)⟩

/-- **The sum of `ν` copies,** each with its own matrix, is a generator. -/
theorem sum_of_copies (hard : HardMatrix k n (Fin (2 * l)) β (2 ^ (42 * E) + M ^ 8) ε) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (fits : Fits k n (2 * l) h M) (few : 2 * l ≤ 2 ^ τ) (secrets : 8 * (τ + 4) ≤ β ^ 2 * h) (advantage : h * ε ≤ 1 / 8)
    (copies : ν = E + τ + 3) (hν : ν ≤ M) (length : l = ν * (h * (n + 1))) : HasGenerator l (M ^ 10) (2 ^ E) (1 / 2 ^ E) := by
  have many : 8 * (τ + 4) ≤ h := by exact_mod_cast secrets.trans (mul_le_of_le_one_left h.cast_nonneg (pow_le_one₀ β0 β1))
  obtain ⟨𝒜, round, weak⟩ := one_copy (hard.mono (fits.size_le many copies) le_rfl) β0 β1 fits few secrets advantage
  have := fits.position
  have ⟨two, _, _, _, _, _⟩ := fits
  refine .of_seed (weak.sum few (by omega)) ?seed ?index ?circuit
  case seed =>
    simp only [length, len_fun, len_prod, len_F2, Fintype.card_fin]
    ring
  case index =>
    simp only [len_fun, Fintype.card_fin]
    monomial_bound two
  case circuit =>
    refine (HasCirc.sum univ fun c _ => (hasCirc_output fits round).comp_proj
      (f := fun p : (Fin ν → Fin (2 * l) → Fin k → Fin n) × (Fin ν → Seed h n) => (p.1 c, p.2 c)) (by fun_prop)).mono ?_
    simp only [card_univ, Fintype.card_fin, len_fun, len_F2]
    monomial_bound two

end WorstCaseLpn.Generator
