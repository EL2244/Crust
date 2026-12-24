import FlatLedger.ParameterSet
/-! The errors of ANY parameter set of these sizes: any fields of these orders, points, strata, bases, layout. -/
open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option exponentiation.threshold 300
namespace FlatLedger.PaymentProof
variable {B K F Inst : Type} [Field B] [Field K] [Field F] [Algebra F2 B] [Algebra F2 K] [Algebra B F] [Fintype K] [Fintype F]
structure Par.Sized (Q : Par F2 B K F Inst) : Prop where
  cK : Fintype.card K = 2 ^ 128
  cF : Fintype.card F = 2 ^ 112
  μ : Q.μ = 8
  k0 : Q.k0 = 1664
  A : Q.A = 39424
  t : Q.t = 128
  n : Q.n = 512
  dl : Q.dl ≤ 8
  D : ∀ i, #(Q.D i) ≤ 2 ^ 16
variable {Q : Par F2 B K F Inst}
theorem Par.Sized.half (s : Q.Sized) : Q.Half := by norm_num [Par.Half, Par.ℓ, Par.kk, s.μ, s.k0, s.A, s.t, s.n]
theorem Par.Sized.errors (s : Q.Sized) : Q.ε 0 ≤ 2 ^ 16 / (2 ^ 112 - 1) + 8 / 2 ^ 128 ∧ Q.ε 1 ≤ 1 / 2 ^ 109 ∧
    Q.ε 2 ≤ 1 / 2 ^ 109 ∧ Q.ε 3 ≤ 1 / 2 ^ 109 ∧ Q.ε 4 ≤ 1663 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128 ∧ Q.ε 5 ≤ 111 / 100 / 2 ^ 94 := by
  have ax : ∀ i, (Q.d i : ℝ) / (Fintype.card K - #(Q.D i)) ≤ 1 / 2 ^ 109 := fun i => by
    have h := s.D i
    have h1 : (#(Q.D i) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast h
    have h2 : ((5 * (#(Q.D i) - 1) : ℕ) : ℝ) ≤ 327680 := by exact_mod_cast (by omega)
    rw [s.cK]
    exact (div_le_div₀ (by norm_num) h2 (d := 2 ^ 128 - 2 ^ 16) (by norm_num) (by push_cast; linarith)).trans (by norm_num)
  have rk : Module.finrank F2 K = 128 := by
    have := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [s.cK, ZMod.card] at this
    exact (Nat.pow_right_injective (le_refl 2) this).symm
  refine ⟨?_, ax 0, ax 1, ax 2, ?_, ?_⟩ <;> simp only [Par.ε, Par.ℓ, s.cK, s.cF, s.t, s.n, s.A, s.k0]
  · have : (Q.dl : ℝ) ≤ 8 := by exact_mod_cast s.dl
    exact add_le_add (by norm_num) (div_le_div₀ (by norm_num) this (by norm_num) (by norm_num))
  · have := card_full (k := F2) (K := K) (g := 64) (by norm_num) fun d h n => by
      rw [rk] at h n
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 7)).1 h
      exact pow_dvd_pow 2 (show i ≤ 6 from Nat.le_of_lt_succ (lt_of_le_of_ne hi fun e => n (by rw [e]; rfl)))
    rw [s.cK, ZMod.card] at this
    have := (Nat.cast_le (α := ℝ)).2 this
    refine add_le_add (div_le_div₀ (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num)
    push_cast at this; linarith
  · norm_num
/-- The chosen set is one of them. -/
theorem Rows.sized (R : Rows Inst) : R.par.Sized :=
  ⟨cdK, cdF, rfl, rfl, rfl, rfl, rfl, le_rfl, fun i => (R.card_le i).2.trans (by norm_num)⟩
end FlatLedger.PaymentProof
