import SymmetricActions.Growth
import SymmetricActions.Circuits

/-! # Either a key or an attack (Theorems 13.2 and 15.4)

The parties run the layouts of Step 3. An eavesdropper gives tests for which none of them is a false symmetry (Step 2). So the
points can be sorted (Step 3), and the relabeling can be found (Step 4). -/

noncomputable section
namespace SymmetricActions
open Filter

/-- The size of the solver of Step 4 for the tests of Step 2. Here `X` is the number of tuples. -/
theorem solver_size_le {X J S η G R : ℝ} {C C' : ℕ} (two : 2 ≤ X) (nonneg : 0 ≤ J) (few : J ≤ X ^ C) (one : 1 ≤ S) (pos : 0 < η)
    (hG : 0 ≤ G) (room : X ^ ((C + 2) * C' + 3 * C) ≤ R) :
    (J + X) ^ C' * (S * X ^ C / (η / X ^ C) ^ 2 + G) ≤ R * S / η ^ 2 + R * G := by
  have power : 1 ≤ X ^ C := one_le_pow₀ (by linarith)
  have hX : 0 < X := by linarith
  have hS : 0 < S := by linarith
  have sum : J + X ≤ X ^ C * X * X := by
    linarith [mul_le_mul_of_nonneg_left two (zero_le_one.trans power), mul_le_mul_of_nonneg_right power hX.le,
      mul_le_mul_of_nonneg_left two (mul_nonneg (zero_le_one.trans power) hX.le)]
  calc (J + X) ^ C' * (S * X ^ C / (η / X ^ C) ^ 2 + G)
      = (J + X) ^ C' * ((X ^ C) ^ 3 * (S / η ^ 2) + G) := by field_simp
    _ ≤ (X ^ C * X * X) ^ C' * ((X ^ C) ^ 3 * (S / η ^ 2) + (X ^ C) ^ 3 * G) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) sum _)
          (add_le_add le_rfl (le_mul_of_one_le_left hG (one_le_pow₀ power))) (by positivity) (by positivity)
    _ = X ^ ((C + 2) * C' + 3 * C) * (S / η ^ 2 + G) := by ring
    _ ≤ R * (S / η ^ 2 + G) := mul_le_mul_of_nonneg_right room (by positivity)
    _ = _ := by ring

theorem KeyOrAttack.mono {A : Action} {n : ℕ} {M : Type} [Complexity.Bits M] {Q : QuantumModel} {P : Parties (A.Object n) M}
    {B B' D D' E : ℝ} (h : KeyOrAttack Q P B D) (nonneg : 0 ≤ E) (factor : B + E ≤ B') (term : D ≤ E + D') :
    KeyOrAttack Q P B' D' := ⟨h.1, fun eve S η one visible le computes => by
  obtain ⟨solver, size, solves⟩ := h.2 eve S η one visible le computes
  have pos : 0 < η := lt_of_lt_of_le (by positivity) visible
  have calls : 1 ≤ S / η ^ 2 := (one_le_div (by positivity)).2 ((pow_le_one₀ pos.le le).trans one)
  refine ⟨solver, size.mono ?_, solves⟩
  rw [mul_div_assoc, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right factor (zero_le_one.trans calls), le_mul_of_one_le_right nonneg calls]⟩

/-- Steps 2, 3 and 4 together. -/
theorem keyOrAttack_of (key : FalseSymmetryGivesKey) (solves : SortingSolves) {d : ℕ → ℕ} {b : ℕ → ℝ}
    (enough : EnoughLayouts d b) (hd : ∀ n, d n ≤ Nat.sqrt n) (hb : ∀ᶠ n : ℕ in atTop, b n ≤ n) :
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun n => n ^ d n) P ∧ SecureOnlyIfHard d P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        KeyOrAttack Q ((P n).acting (A.Object n)) (2 ^ (ε * b n)) (2 ^ ((ε + 3) * b n)) := by
  obtain ⟨layouts, usable, sortable⟩ := enough
  obtain ⟨P, time, converse, key⟩ := key d layouts usable
  refine ⟨P, time, converse, fun A hA Q ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, key⟩ := key A hA Q
  obtain ⟨C', solves⟩ := solves A hA Q
  filter_upwards [key, solves, sortable (((C + 2) * C' + 3 * C) * (j + 1)), hb, eventually_ge_atTop 2]
    with n key solves sortable hb two
  obtain ⟨k, sqrt_lt, le_degree, room, points, sortable⟩ := sortable
  refine ⟨key.1, fun eve S η one visible le computes => ?_⟩
  obtain ⟨tests, few, sizes, exposed⟩ := key.2 k ((hd n).trans_lt sqrt_lt) le_degree points eve S one computes
  -- Everything is measured in powers of the number `n ^ k` of tuples, and these stay below `2 ^ b n`.
  simp only [mul_comm _ k, pow_mul _ k] at room few sizes exposed
  have tuples : (2 : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast le_trans two (Nat.le_self_pow (Nat.ne_zero_of_lt sqrt_lt) n)
  have loss : 1 ≤ ((n : ℝ) ^ k) ^ C := one_le_pow₀ (by linarith)
  have loss_le : ((n : ℝ) ^ k) ^ C ≤ 2 ^ b n :=
    (pow_le_pow_right₀ (by linarith) ((Nat.le_mul_of_pos_right _ j.succ_pos).trans' (by omega))).trans room
  have nonneg : 0 ≤ b n := (Real.rpow_le_rpow_left_iff (x := 2) (by norm_num)).1 (by simpa using loss.trans loss_le)
  have pos : 0 < η := lt_of_lt_of_le (by positivity) visible
  have wide : 1 / 2 ^ n ^ 3 ≤ η / ((n : ℝ) ^ k) ^ C :=
    calc (1 : ℝ) / 2 ^ n ^ 3 ≤ 1 / 2 ^ (n + n) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
            (by linarith [Nat.mul_le_mul_left n (le_trans two (Nat.le_mul_self n))]))
      _ = 1 / 2 ^ n / 2 ^ (n : ℝ) := by rw [Real.rpow_natCast, pow_add, div_div]
      _ ≤ _ := div_le_div₀ pos.le visible (by linarith) (loss_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb))
  obtain ⟨solver, size, solves⟩ := solves k sqrt_lt le_degree tests _ _ (b n) (one_le_mul_of_one_le_of_one_le one loss) wide
    ((div_le_self pos.le loss).trans le) nonneg hb sizes
  have root : ((n : ℝ) ^ k) ^ ((C + 2) * C' + 3 * C) ≤ 2 ^ (ε * b n) := by
    refine le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) (((pow_mul ..).ge.trans room).trans ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [div_lt_iff₀ (by positivity)] at hj
    exact two_rpow_le (by push_cast; linarith [mul_le_mul_of_nonneg_right hj.le nonneg])
  refine ⟨solver, size.mono ((solver_size_le tuples (by positivity) (by exact_mod_cast few) one pos (by positivity) root).trans_eq ?_),
    fun x advantage => solves x (sortable _ _ (exposed x η visible advantage))⟩
  rw [add_mul, Real.rpow_add two_pos]

/-- The added term can be moved into the factor. -/
theorem KeyOrAttack.absorb {A : Action} {n : ℕ} {M : Type} [Complexity.Bits M] {Q : QuantumModel} {P : Parties (A.Object n) M}
    {b : ℝ} (h : KeyOrAttack Q P (2 ^ (1 / 2 * b)) (2 ^ ((1 / 2 + 3) * b))) (two : 2 ≤ b) : KeyOrAttack Q P (2 ^ (4 * b)) := by
  refine h.mono (by positivity) ?_ (add_zero _).ge
  have := two_rpow_le (show (1 / 2 + 3) * b + 1 ≤ 4 * b by linarith)
  rw [Real.rpow_add two_pos, Real.rpow_one] at this
  linarith [two_rpow_le (show 1 / 2 * b ≤ (1 / 2 + 3) * b by linarith)]

/-- **A hard object has a false symmetry,** whatever tests one tries. This is Steps 3 and 4 alone. -/
theorem exists_false_symmetry (solves : SortingSolves) {d : ℕ → ℕ} {b : ℕ → ℝ} (enough : EnoughLayouts d b)
    (range : ∀ᶠ n : ℕ in atTop, 0 ≤ b n ∧ b n ≤ n) :
    ∃ layouts, Usable d layouts ∧ ∀ A : Action, A.IsEfficient → ∀ Q : QuantumModel, ∀ᶠ n : ℕ in atTop,
      ∃ k, (∀ L ∈ layouts n, L.points.card < k) ∧
        ∀ tests : List (Test A n k), tests.length ≤ n ^ k → (∀ test ∈ tests, Q.Computes test (2 ^ b n)) →
          ∀ x, Hard Q x (2 ^ (4 * b n)) →
            ∃ L ∈ layouts n, L.IsFalseSymmetry (MulAction.stabilizer _ x) (LooksTrue tests (2 ^ (-b n)) x) := by
  obtain ⟨layouts, usable, sortable⟩ := enough
  refine ⟨layouts, usable, fun A hA Q => ?_⟩
  obtain ⟨C, solves⟩ := solves A hA Q
  filter_upwards [solves, sortable (2 * C + 1), eventually_ge_atTop 2, range]
    with n solves ⟨k, large, small, room, points, sortable⟩ two ⟨nonneg, linear⟩
  refine ⟨k, points, fun tests few sizes x hard => ?_⟩
  by_contra! none
  obtain ⟨solver, size, solves⟩ := solves k large small tests _ (2 ^ (-b n)) _ (Real.one_le_rpow one_le_two nonneg)
    (two_rpow_neg_nat _ ▸ two_rpow_le (neg_le_neg (linear.trans (Nat.cast_le.2 (Nat.le_self_pow three_ne_zero n)))))
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 nonneg)) nonneg linear sizes
  refine hard ⟨solver, size.mono ?_, fun g => (two_thirds_le two).trans (solves x (sortable _ _ none) g)⟩
  have tuples : 2 ≤ n ^ k := le_trans two (Nat.le_self_pow (by omega) n)
  have count : (tests.length + n ^ k) ^ C * 2 ≤ n ^ ((2 * C + 1) * k) := by
    rw [mul_comm _ k, pow_mul, pow_succ, pow_mul, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left (n ^ k) tuples; omega) C) tuples
  rw [← mul_one ((2 : ℝ) ^ b n), ← Real.rpow_zero 2, two_rpow_div,
    show b n + 0 + (2 : ℕ) * b n = 3 * b n by push_cast; ring,
    ← two_mul, ← mul_assoc, show 4 * b n = b n + 3 * b n by ring, Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast count) room) (by positivity)

end SymmetricActions
