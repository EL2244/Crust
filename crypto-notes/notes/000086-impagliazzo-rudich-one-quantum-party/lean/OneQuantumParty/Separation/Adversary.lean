import Shared.LinearAlgebra.Growth
import OneQuantumParty.NormalForm.Theorem
import OneQuantumParty.Separation.Splicing

/-!
# The adversary

When a random table is spliced into the function, the protocol becomes one with a random oracle, and Theorem 1.1
breaks it on average. So Eve reaches the success probability `c'` for an inverse polynomial fraction of the tables.
-/

noncomputable section
namespace OneQuantumParty.Separation
open Filter Shared Cryptography
variable (P : ProtocolFamily) {κ m N : ℕ}

/-- The probability that `g` guesses the first party's key from the transcript. -/
def guesses (f : LengthPreserving) (κ : ℕ) (g : List (Str (P.size κ)) → Str (P.size κ)) : ℝ :=
  P.prob f κ fun t a _ => g t = a

theorem guesses_mem (f : LengthPreserving) (κ : ℕ) (g) : 0 ≤ guesses P f κ g ∧ guesses P f κ g ≤ 1 := by
  obtain ⟨μ, -, h⟩ := (P.protocol κ).exists_law (upTo f (P.size κ))
  rw [guesses, ProtocolFamily.prob, h]
  exact ⟨μ.pr_nonneg _, μ.pr_le_one _⟩

/-- Whatever the function does on shorter strings, an Eve with `T` queries guesses the key with probability at least
`c'`, for a fraction `1 / N` of the tables on `m` bits. -/
def OftenBroken (κ m : ℕ) (c' : ℝ) (T N : ℕ) : Prop :=
  ∀ f, ∃ eve : List (Str (P.size κ)) → QueryAlg (Str m) (Str m) (Str (P.size κ)), (∀ t, (eve t).AtMost T) ∧
    1 / (N : ℝ) ≤ (unif (Table m)).pr fun H => c' ≤ guesses P (splice f H) κ fun t => (eve t).run H

/-- A variable in [0, 1] with mean at least `c + δ` reaches `c` with probability at least `δ`. -/
theorem le_pr_of_le_ex {α : Type} {μ : Law α} {φ : α → ℝ} {c δ : ℝ} (unit : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) (hδ : δ ≤ 1)
    (h : c + δ ≤ μ.ex φ) : δ ≤ μ.pr (c ≤ φ ·) := by
  rcases le_total 0 c with nonneg | nonpos
  · linarith [μ.ex_le_add_pr (bad := (c ≤ φ ·)) nonneg (fun a => (unit a).2) fun _ ha => (not_le.1 ha).le]
  · exact hδ.trans (μ.pr_eq_one fun a => nonpos.trans (unit a).1).ge

/-- The bound of Theorem 1.1 is polynomial in `n`, in `1 / δ` and in the length of the oracle's values. -/
theorem queryBound_le {n s : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (h : n + m + N ≤ s) :
    queryBound n (2 ^ m) (1 / N) ≤ s ^ 23 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (n + m + N : ℝ) ≤ s := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have log_le : Real.log (n * 2 ^ m * N) ≤ s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le hn), Real.log_le_sub_one_of_pos (one_pos.trans_le hN),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos two_pos) hm]
  calc queryBound n (2 ^ m) (1 / N) = n ^ 13 * N ^ 9 * Real.log (n * 2 ^ m * N) := by simp [queryBound]
    _ ≤ n ^ 13 * N ^ 9 * s := mul_le_mul_of_nonneg_left log_le (by positivity)
    _ ≤ s ^ 13 * s ^ 9 * s := by gcongr (?_ : ℝ) ^ 13 * (?_ : ℝ) ^ 9 * _ <;> linarith
    _ = s ^ 23 := by ring

/-- Theorem 1.1 with the loss `1 / N`, for one security parameter. -/
theorem oftenBroken {c c' : ℝ} {s : ℕ} (correct : ∀ f, c ≤ P.prob f κ fun _ a b => a = b) (hN : 1 ≤ N)
    (gap : 2 / (N : ℝ) ≤ c - c') (hm : 1 ≤ m) (hs : (P.size κ + 2) * (P.size κ + 1) + m + N ≤ s)
    (classical : (P.protocol κ).HasClassicalParty) : OftenBroken P κ m c' (attackConstant * s ^ 23) N := fun f => by
  -- The parties' oracle is `upTo (splice f H)`, and each of its values comes from one entry of `H`.
  let access : Access (Str m) (Str m) (ShortStr (P.size κ)) (Str (P.size κ)) :=
    { point x := resize m x.2, value x y := upTo (splice f fun _ => y) _ x }
  have card : Fintype.card (Str m) = 2 ^ m := by simp
  have few : (P.protocol κ).AtMost (P.size κ + 1) :=
    (P.queries_le κ).imp (fun h t => (h t).imp Nat.le_succ_of_le Nat.le_succ_of_le)
      fun h t => (h t).imp Nat.le_succ_of_le Nat.le_succ_of_le
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have le_one : 1 / (N : ℝ) ≤ 1 := (div_le_one pos).2 (by exact_mod_cast hN)
  obtain ⟨eve, queries, wins⟩ := (P.protocol κ).broken access (card ▸ Nat.pow_le_pow_right two_pos hm)
    (Nat.le_add_left 1 _) few classical (by positivity) le_one .alice
  refine ⟨eve, fun t => (queries t).mono (Nat.floor_le_of_le ?_), le_pr_of_le_ex (fun _ => guesses_mem ..) le_one ?_⟩
  · rw [card, Nat.cast_mul, Nat.cast_pow]
    refine mul_le_mul_of_nonneg_left (queryBound_le (Nat.mul_pos (by omega) (by omega)) hN (le_trans ?_ hs))
      (Nat.cast_nonneg _)
    gcongr
    exact P.messages_le κ
  · have agree : c ≤ agreement fun H => (P.protocol κ).prob (access.oracle H) :=
      Law.const_le_ex _ fun H => correct (splice f H)
    refine le_trans ?_ wins
    linarith [show 2 / (N : ℝ) = 1 / N + 1 / N by ring]

/-- If the gap between `c` and `c'` is an inverse polynomial, then so is the fraction of tables on which Eve wins,
and she makes polynomially many queries. -/
theorem eventually_oftenBroken {c c' : ℕ → ℝ} {d : ℕ} (correct : ∀ f κ, c κ ≤ P.prob f κ fun _ a b => a = b)
    (gap : ∀ᶠ κ : ℕ in atTop, 1 / (κ : ℝ) ^ d ≤ c κ - c' κ) (classical : ∀ κ, (P.protocol κ).HasClassicalParty) :
    ∃ T N, PolyBounded T ∧ PolyBounded N ∧
      ∀ᶠ κ in atTop, 1 ≤ N κ ∧ ∀ m, 1 ≤ m → m ≤ κ → OftenBroken P κ m (c' κ) (T κ) (N κ) := by
  have := P.size_poly
  refine ⟨fun κ => attackConstant * ((P.size κ + 2) * (P.size κ + 1) + κ + 2 * κ ^ d) ^ 23, fun κ => 2 * κ ^ d,
    by fun_prop, by fun_prop, ?_⟩
  filter_upwards [gap, eventually_ge_atTop 1] with κ gap pos
  have hN : 1 ≤ 2 * κ ^ d := Nat.mul_pos two_pos (Nat.pow_pos pos)
  refine ⟨hN, fun m hm le => oftenBroken P (correct · κ) hN (le_of_eq_of_le ?_ gap) hm (by omega) (classical κ)⟩
  push_cast
  rw [← div_div, div_self two_ne_zero]

end OneQuantumParty.Separation
