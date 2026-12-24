import NumberPartitioning.Statements
import NumberPartitioning.Solver.Basic
import NumberPartitioning.Scheme.Basic
import NumberPartitioning.Background.Digits
import NumberPartitioning.Background.Translation
import NumberPartitioning.Background.Polynomial

/-!
# From a solver to balancing every list (the last claim of Theorem 6.1)

The reals are scaled so that their sum is below `q`, and rounded. A signed sum of the rounded numbers that vanishes modulo
`q` then vanishes in the integers, and the same signs balance the reals.
-/

namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum Filter Finset

theorem Reduction.HasSize.mono {X Y Q A : Type} [Bits X] [Bits Y] [Bits Q] [Bits A] {T : Reduction X Y Q A} {s t : ℕ} :
    T.HasSize s → s ≤ t → T.HasSize t
  | ⟨s₁, s₂, total, circuits⟩, le => ⟨s₁, s₂, total.trans le, circuits⟩

/-- A classical reduction around a quantum circuit is a quantum circuit. -/
theorem Reduction.hasQuantumCirc_run {X Y Q A : Type} [Bits X] [Bits Y] [Bits Q] [Bits A] [Nonempty A]
    {T : Reduction X Y Q A} {S : Q → Law A} {s t : ℕ} (hT : T.HasSize t) (hS : HasQuantumCirc S s) :
    HasQuantumCirc (T.run S) (T.calls * s + 13 * (t + len X + len Y + T.calls * (len Q + len A))) := by
  obtain ⟨s₁, s₂, total, ask, finish⟩ := hT
  refine ((hasQCirc_coins enoughGates T.coins).bind_withInput enoughGates
    (hasQuantumCirc_withCalls (finish := fun v answers => T.finish (v, answers)) hS ask finish)).mono ?_
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
  omega

/-- A relation among the numbers `⌊2 ^ t a⌋` modulo `q > N 2 ^ t` balances the reals to within `N / 2 ^ t`. -/
theorem IsRelation.isBalancing {N t q : ℕ} {a : Fin N → ℝ} {x : Fin N → Coeff 1} (mem : ∀ i, a i ∈ Set.Icc 0 1)
    (room : N * 2 ^ t < q) (relation : IsRelation (fun i => (⌊2 ^ t * a i⌋₊ : ZMod q)) x) : IsBalancing (N / 2 ^ t) a x := by
  have small := natAbs_sum_signs_le x (y := fun i => ⌊2 ^ t * a i⌋₊) (b := 2 ^ t) fun i =>
    Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_right (by positivity) (mem i).2)
  rw [Fintype.card_fin] at small
  have multiple : (q : ℤ) ∣ ∑ i, (x i).val * ⌊2 ^ t * a i⌋₊ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <| by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact relation.2
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs multiple (small.trans_lt room)
  exact ⟨relation.1, by simpa using abs_combination_le (t := t) (d := 0) x (fun i => (mem i).1) (by rw [zero]; rfl)⟩

/-- A reduction that finds relations among any `N = Z²` residues, with `Z poly(m)` calls to a circuit of size `Z poly(m)`,
gives a circuit of size `N poly(m)` that balances every list. -/
theorem balancing_from_reduction (a k : ℕ) : ∃ c : ℕ, ∀ {m Z N₀ t : ℕ} {q : Modulus m} {S : Solver q (Fin N₀) 1}
    {T : Reduction (Fin (Z ^ 2) → ZMod q) (Fin (Z ^ 2) → Coeff 1) (Fin N₀ → ZMod q) (Fin N₀ → Coeff 1)},
    T.HasSize (Z ^ 2 * m ^ k) → HasQuantumCirc S (Z * m ^ a) → (∀ A, 3 / 4 ≤ (T.run S A).pr (IsRelation A)) →
    2 ≤ m → 1 ≤ Z → N₀ ≤ Z → T.calls ≤ Z * m ^ k → Z ^ 2 * 2 ^ t < q.val →
      CanBalance (Z ^ 2) (t + 1) (Z ^ 2 * m ^ c) ((Z ^ 2 : ℕ) / 2 ^ t) (1 / 2) := by
  obtain ⟨b, whole⟩ : ∃ b : ℕ, ∀ {m Z N₀ t : ℕ} {q : Modulus m} {S : Solver q (Fin N₀) 1}
      {T : Reduction (Fin (Z ^ 2) → ZMod q) (Fin (Z ^ 2) → Coeff 1) (Fin N₀ → ZMod q) (Fin N₀ → Coeff 1)},
      T.HasSize (Z ^ 2 * m ^ k) → HasQuantumCirc S (Z * m ^ a) → 2 ≤ m → 1 ≤ Z → N₀ ≤ Z → T.calls ≤ Z * m ^ k → t < m →
        HasQuantumCirc (fun d : Fin (Z ^ 2) → Str (t + 1) => T.run S fun i => numberOf (d i)) (Z ^ 2 * m ^ b) := by
    apply Exists.intro
    intro m Z N₀ t q S T sizeT sizeS hm hZ short calls ht
    apply ((T.hasQuantumCirc_run sizeT sizeS).comp enoughGates
      (hasCirc_family fun i => hasCirc_numberOf q.lt.le ht (hasCirc_wiring (IsProj.apply i)))).mono
    polynomial [short, calls, len_zmod_le q.lt.le, Coeff.len_le 1]
  obtain ⟨c, translate⟩ := translating_gates b
  refine ⟨c, fun {m Z N₀ t q S T} sizeT sizeS works hm hZ short calls room => ?_⟩
  have N_pos : 0 < Z ^ 2 := Nat.pow_pos hZ
  have ht : t < m := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ N_pos).trans_lt (room.trans q.lt))
  obtain ⟨A, size, close⟩ := translate (whole sizeT sizeS hm hZ short calls ht) hm N_pos
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos t)).trans (room.trans q.lt).le)
  refine ⟨A, size, fun list mem => ?_⟩
  have near := (close fun i => leadingDigits (t + 1) (list i)).pr_le (IsBalancing ((Z ^ 2 : ℕ) / 2 ^ t) list)
  simp only [numberOf_digits (mem _)] at near
  have found := (works fun i => ⌊2 ^ t * list i⌋₊).trans (Law.pr_mono _ fun x => IsRelation.isBalancing mem room)
  have error : (1 : ℝ) / 2 ^ (2 * m) ≤ 1 / 2 ^ 2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))
  linarith

/-- Take `B = 2 ^ ℓ`, `N = B ^ e` for a large constant `e`, and `m = 2 C log² N`. Given Theorem 6.1, the solver that an
adversary of size `B` provides lets a circuit of size `N poly(m)` cancel `C log² N` bits in every list. -/
theorem balancing_from_solver (worst_case : RandomListsSuffice) (lattices : BlockReduction) (a : ℕ) {C : ℕ} (hC : 1 ≤ C) :
    ∃ e c : ℕ, 1 ≤ e ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ {m N₀ : ℕ} {q : Modulus m}, m = 2 * C * (e * ℓ) ^ 2 → N₀ ≤ (2 ^ ℓ) ^ 4 →
      HasSolver q N₀ 1 (1 / 20) ((2 ^ ℓ) ^ 23 * m ^ a) →
        CanBalance (2 ^ (e * ℓ)) m (2 ^ (e * ℓ) * m ^ c) (1 / 2 ^ (C * (e * ℓ) ^ 2)) (1 / 2) := by
  obtain ⟨d, k, d_pos, reduces⟩ := worst_case lattices (2 * C)
  obtain ⟨c, balance⟩ := balancing_from_reduction a k
  obtain ⟨N₁, reduces⟩ := eventually_atTop.1 (reduces (1 / 4) (by norm_num))
  obtain ⟨e, e_large, e_d⟩ : ∃ e : ℕ, 23 ≤ e ∧ 2 / d ≤ e :=
    ⟨max 23 ⌈2 / d⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))⟩
  refine ⟨2 * e, c, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop 1] with ℓ ℓ_large ℓ_pos m N₀ q hm short ⟨S, sizeS, fails⟩
  have le_Z {j : ℕ} (hj : j ≤ 23) : (2 ^ ℓ) ^ j ≤ 2 ^ (e * ℓ) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_right (Nat.two_pow_pos ℓ) (hj.trans e_large)
  have square : (2 ^ (e * ℓ)) ^ 2 = 2 ^ (2 * e * ℓ) := by ring
  have n_large : 46 * ℓ ≤ 2 * e * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  have n_d : 4 * ℓ ≤ (2 * e * ℓ : ℕ) * d := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ d_pos).1 e_d) (Nat.cast_nonneg ℓ)]
  -- From here on, n = log N and Z = √N.
  generalize 2 * e * ℓ = n at *
  have Z_pos := Nat.two_pow_pos (e * ℓ)
  generalize 2 ^ (e * ℓ) = Z at *
  have n_lt : n < Z ^ 2 := square ▸ Nat.lt_two_pow_self
  have real : ((Z ^ 2 : ℕ) : ℝ) = 2 ^ n := by rw [square]; norm_num
  have log : Real.logb 2 (Z ^ 2 : ℕ) = n := by rw [real, Real.logb_two_two_pow]
  have bits : n ^ 2 ≤ C * n ^ 2 := Nat.le_mul_of_pos_left _ hC
  have linear : 3 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (by omega)
  rw [mul_assoc] at hm
  obtain ⟨T, calls, sizeT, works⟩ := reduces (Z ^ 2) (by omega) m N₀ q (by rw [log]; exact_mod_cast (by omega : n ^ 2 ≤ m))
    (by rw [log, mul_assoc]; exact_mod_cast hm.le) <|
      calc (N₀ : ℝ) ≤ 2 ^ ((4 * ℓ : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul']; exact_mod_cast short
        _ ≤ 2 ^ (n * d) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact n_d)
        _ = _ := by rw [real, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have polylog : Nat.log 2 (Z ^ 2) ^ k ≤ m ^ k := Nat.pow_le_pow_left (by rw [square, Nat.log_pow one_lt_two]; omega) k
  have root : ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ) ≤ Z := by
    refine le_trans ?_ (Real.rpow_one _).le
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Z)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 Z_pos) (by norm_num)
  have few_calls : (T.calls : ℝ) ≤ Z * m ^ k :=
    calls.trans (mul_le_mul root (by exact_mod_cast polylog) (by positivity) Z.cast_nonneg)
  have often (A) : 3 / 4 ≤ (T.run S A).pr (IsRelation A) :=
    le_trans (by norm_num) (works S (by linarith [failureRate_eq S]) A)
  have room : Z ^ 2 * 2 ^ (C * n ^ 2 + n) < q.val := by
    rw [square, ← pow_add]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans_lt q.2.2.1
  have balances := balance (sizeT.mono (Nat.mul_le_mul_left _ polylog)) (sizeS.mono (Nat.mul_le_mul_right _ (le_Z le_rfl)))
    often (by omega) Z_pos (short.trans (le_Z (by norm_num))) (by exact_mod_cast few_calls) room
  rw [← square]
  exact balances.mono (by omega) le_rfl (le_of_eq (by rw [real, pow_add]; field_simp)) le_rfl

end NumberPartitioning
