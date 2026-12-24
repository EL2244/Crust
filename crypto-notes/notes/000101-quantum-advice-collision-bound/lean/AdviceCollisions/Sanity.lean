import AdviceCollisions.Conclusions
import AdviceCollisions.Limits
import AdviceCollisions.Mean.Marks

/-!
# Tests of the definitions

Nothing else depends on this file. It shows what counts as a collision, that an adversary can use advice held in phases, that the
hypotheses of the main statements can hold where their bounds are below `1`, and that two of them cannot be dropped.
-/

noncomputable section
namespace AdviceCollisions.Sanity
open Filter Matrix Shared.Quantum Cryptography Memory
open scoped ComplexOrder

/-! ## Collisions and advice -/

section
variable {V Block : Type} (H : V × Block → V) (salt : V)

theorem MD_two_blocks (m m' : Block) : MD H salt [m, m'] = H (H (salt, m), m') := rfl

/-- An edge from the salt to a vertex with a stored pair gives a collision of two blocks, but not of one. -/
theorem stored_pair_collides {m a b : Block} (ne : a ≠ b) (pair : H (H (salt, m), a) = H (H (salt, m), b)) :
    IsCollision 2 H salt ([m, a], [m, b]) ∧ ¬IsCollision 1 H salt ([m, a], [m, b]) :=
  ⟨⟨by simpa, by simp, by simp, pair⟩, fun h => by simpa using h.first_length⟩

theorem same_message_fails (B : ℕ) (message : List Block) : ¬IsCollision B H salt (message, message) := fun h => h.different rfl

end

/-- The advice may be stored in any basis, since the algorithm can change the basis back before its first query. -/
theorem advice_in_any_basis {V Block : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block]
    {S T : ℕ} (A : Adversary V Block S T) {U : Op (Fin S → Bool)} (hU : IsUnitary U) :
    ∃ A' : Adversary V Block S T, (∀ H, A'.advice H = U * A.advice H * Uᴴ) ∧ A'.success = A.success := by
  have left : Uᴴ * U = 1 := hU
  have undo {Out : Type} (W : Matrix Out (Fin S → Bool) ℂ) (ρ : Op (Fin S → Bool)) :
      W * Uᴴ * (U * ρ * Uᴴ) * (W * Uᴴ)ᴴ = W * ρ * Wᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = W * (Uᴴ * U) * ρ * (Uᴴ * U) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [left, Matrix.mul_one]
  refine ⟨{ A with
    advice := fun H => U * A.advice H * Uᴴ
    advice_isDensity := fun H => ⟨(A.advice_isDensity H).posSemidef.mul_mul_conjTranspose_same U, by
      rw [trace_mul_cycle, left, Matrix.one_mul, (A.advice_isDensity H).trace_eq_one]⟩
    algorithm := fun salt => { A.algorithm salt with
      prepare := (A.algorithm salt).prepare * Uᴴ
      prepare_isIsometry := (A.algorithm salt).prepare_isIsometry.mul (by simpa [IsIsometry] using mul_eq_one_comm.1 left) }
    queries_le := A.queries_le }, fun _ => rfl, funext fun B => ?_⟩
  simp only [Adversary.success, QueryChannel.prob, QueryChannel.run, QueryChannel.isometry]
  refine congrArg _ (funext fun H => congrArg _ (funext fun salt => ?_))
  rw [← Matrix.mul_assoc _ (A.algorithm salt).prepare, undo]

/-- Bits of advice can be moved into phases. Measuring such advice gives uniform bits, but the adversary does as well as before. -/
theorem advice_in_phases {N M S T : ℕ} [NeZero N] (A : Adversary (ZMod N) (Fin M) S T) (classical : A.HasClassicalAdvice) :
    ∃ A' : Adversary (ZMod N) (Fin M) S T, (∀ H z, A'.advice H z z = 1 / 2 ^ S) ∧ A'.success = A.success := by
  let hadamard : Op Bool := of fun y x => (((√2)⁻¹ : ℝ) : ℂ) * if y && x then -1 else 1
  have half : (((√2)⁻¹ : ℝ) : ℂ) * ((√2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have unitary : IsUnitary hadamard := by
    ext x y
    cases x <;> cases y <;> simp [-Complex.ofReal_inv, hadamard, Matrix.mul_apply, half] <;> norm_num
  obtain ⟨A', advice, success⟩ := advice_in_any_basis A (isIsometry_tensorPi fun _ => unitary)
  refine ⟨A', fun H z => ?_, success⟩
  obtain ⟨bits, eq⟩ := classical H
  have entry (y x) : hadamard y x * starRingEnd ℂ (hadamard y x) = 1 / 2 := by
    cases x <;> cases y <;> simp [-Complex.ofReal_inv, hadamard, half]
  simp [-one_div, advice, eq, Matrix.mul_apply, ketbra_apply, ket_apply, tensorPi_apply, ← Finset.prod_mul_distrib, entry]

/-! ## The bounds -/

/-- The limit on the length is needed: with `N + N!` blocks, an adversary without advice or queries always succeeds. -/
theorem length_must_be_limited (N M : ℕ) [NeZero N] (hM : 1 ≤ M) :
    ∃ A : Adversary (ZMod N) (Fin M) 0 0, A.success (N + N.factorial) = 1 := by
  obtain ⟨A, -, success⟩ := quantum_covers_classical N M 0 0 hM
    ⟨fun _ => Fin.elim0, fun _ _ => .ret (.replicate N ⟨0, hM⟩, .replicate (N + N.factorial) ⟨0, hM⟩), fun _ _ => trivial⟩
  exact ⟨A, by simp [success, ClassicalAdversary.success, QueryAlg.run, long_messages_collide N M, Law.pr]⟩

/-- At 4500 bits, Theorem 4.2 beats both `1` and the earlier bound. Compare `NothingNewAtRealSizes`. -/
theorem bound_improves {N S : ℕ} (hN : N = 2 ^ 4500) (hS : S = 2 ^ 1110) : bound N S S 6 < min 1 (S * S ^ 3 / N : ℝ) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ 10 := ⟨_, rfl⟩
  have x_pos : 0 < x := by rw [hx]; positivity
  have N_eq : (N : ℝ) = x ^ 450 := by rw [hN, hx, ← pow_mul]; push_cast; rfl
  have S_eq : (S : ℝ) = x ^ 111 := by rw [hS, hx, ← pow_mul]; push_cast; rfl
  have lg_eq : Real.logb 2 N = 4500 := by rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow, Nat.cast_ofNat]
  have root : (S : ℝ) ^ (2 / (6 : ℕ) : ℝ) = x ^ 37 := by
    rw [S_eq, ← Real.rpow_natCast, ← Real.rpow_mul x_pos.le, ← Real.rpow_natCast]
    norm_num
  have loss : 2 * (2 ^ 14 * 4500 : ℝ) ^ (2 * 6 + 16) < x ^ 74 := by rw [hx]; norm_num
  have few : (S * S ^ 3 / N : ℝ) ≤ 1 := by
    rw [S_eq, N_eq, ← pow_mul, ← pow_add, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by rw [hx]; norm_num) (by norm_num)
  rw [min_eq_right few, bound, min_self, root, lg_eq, ← mul_div_assoc, S_eq]
  refine div_lt_div_of_pos_right ?_ (by rw [N_eq]; positivity)
  generalize (2 ^ 14 * 4500 : ℝ) ^ (2 * 6 + 16) = logarithms at loss
  calc _ = 2 * logarithms * (x ^ 37 * (x ^ 111) ^ 3) := by ring
    _ < x ^ 74 * (x ^ 37 * (x ^ 111) ^ 3) := mul_lt_mul_of_pos_right loss (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- The range of `LongMessagesHaveAHigherThreshold` is not empty. With `N = n⁵`, `S = n²` and `B = T = n` we have `S T² B = N`, and
the probability of success tends to `0`. -/
theorem conjectured_threshold : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) (A : Adversary (ZMod (n ^ 5)) (Fin M) (n ^ 2) n),
    A.success n ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
  filter_upwards [(tendsto_pow_atTop (n := 5) (by norm_num)).eventually
    (long_messages_have_a_higher_threshold (1 / 5) (by norm_num) (1 / 20) (by norm_num))] with n threshold _ M A
  have n_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have power (y : ℝ) : ((n ^ 5 : ℕ) : ℝ) ^ y = (n : ℝ) ^ (5 * y) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, Nat.cast_ofNat]
  have le (k : ℕ) {y : ℝ} (le : k ≤ y) : (n : ℝ) ^ k ≤ (n : ℝ) ^ y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le n_ge le
  refine (threshold M (n ^ 2) n n le_rfl ?_ ?_ ?_ A).trans_eq ?_ <;> rw [power]
  · norm_num
  · exact le 3 (by norm_num)
  · exact le_of_eq_of_le (by push_cast; ring) (le 5 (by norm_num))
  · norm_num

/-! ## Proposition 5.2 -/

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The amplitude of an algorithm that reads two positions, and accepts if they hold the same value. -/
def isRepeat (f : Fin 2 → Option V) : ℂ := if ∃ v, f 0 = some v ∧ f 1 = some v then 1 else 0

/-- This amplitude needs a collision, and is not zero. -/
theorem repeat_is_amplitude (v : V) : IsAmplitude 4 ((4 * (Fintype.card V + 2)) ^ 9) (isRepeat (V := V)) ∧
    (∀ f : Fin 2 → Option V, collisionNumber f < 1 → isRepeat f = 0) ∧ isRepeat (fun _ => some v) = 1 := by
  refine ⟨?_, fun f few => ite_eq_right fun ⟨u, first, second⟩ => few.not_ge ?_, ite_eq_left ⟨v, rfl, rfl⟩⟩
  · have test := isBranch_proj (X := Fin 2) (Y := Option V) (In := Unit) fun _ =>
      ((HasQueries.query 0).pair (.query 1)).map fun p => ∃ v, p.1 = some v ∧ p.2 = some v
    have amplitude := test.fits.isAmplitude (by positivity) () ()
    convert amplitude using 1
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Fintype.card_unit]
      ring
    · ext f
      simp [isRepeat, proj]
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
    rw [Finset.filter_true_of_mem fun j _ => by fin_cases j; exacts [first, second]]
    simp

theorem one_is_amplitude : IsAmplitude 0 (4 * (Fintype.card V + 2)) fun _ : Fin 2 → Option V => (1 : ℂ) := by
  have amplitude := (Fits.const (O := inputOracle (X := Fin 2) (Y := Option V)) (D := 1) (C := (1 : Op Unit))
    Matrix.opNorm_one_le).isAmplitude one_pos () ()
  convert amplitude using 1
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    ring
  · simp

/-- With `2 ^ 200` values and the marks `⊥` and `⊤`, all hypotheses of the proposition hold for a nonzero amplitude, and the bound is
below `1`. The constant `1` meets all of them but the one on the collision number, which therefore cannot be dropped. -/
theorem mean_bound_has_content (hV : Fintype.card V = 2 ^ 200) :
    Sizes (Fintype.card (Fin 2)) (Fintype.card V) 1827 1827 1 215 1 ∧
      (W 1827 1827 1 215 / ((1 : ℕ) ^ 2 * Fintype.card V)) ^ 1 < 1 ∧
      (∃ φ : (Fin 2 → V ⊕ Bool) → ℂ, φ ≠ 0 ∧ IsAmplitude 1827 (2 ^ 1827) φ ∧
        ∀ f, (collisionNumber fun j => (f j).getLeft?) < 1 → φ f = 0) ∧
      IsAmplitude 1827 (2 ^ 1827) fun _ : Fin 2 → V ⊕ Bool => (1 : ℂ) := by
  have room : (4 * (Fintype.card V + 2)) ^ 9 ≤ 2 ^ 1827 := by
    rw [hV, show 1827 = 203 * 9 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) 9
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by rw [hV]; positivity)
  obtain ⟨amplitude, needs, nonzero⟩ := repeat_is_amplitude v
  refine ⟨by rw [hV]; constructor <;> norm_num, by rw [hV]; norm_num [W],
    ⟨_, fun zero => ?_, (amplitude.mono (by norm_num) room).substitute id fun _ => Sum.getLeft?, fun f => needs _⟩, ?_⟩
  · exact one_ne_zero (nonzero.symm.trans (congrFun zero fun _ => .inl v))
  · exact (one_is_amplitude.mono (by norm_num) ((Nat.le_self_pow (by norm_num) _).trans room)).substitute id fun _ => Sum.getLeft?

end AdviceCollisions.Sanity
