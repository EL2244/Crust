import QuantumIdealCipher.SymbolicExecution.ExactVectors
import QuantumIdealCipher.Background.Parts

/-! # Half a word is nearly as good as the whole

If the subspace is random, a modified test rarely passes when the true one fails, and a search with `d` tests errs at
most `d` times as often. So the amplitude of an error is `√(d δ)`, which is why a step costs the square root of its
depth. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {W Ω L : Type} [Fintype W] [Fintype Ω] {n : ℕ}

/-- A random subspace that contains each nonzero word, and also a uniformly random word, with probability at most `δ`.
The outcome `ω` is uniform in `Ω`. -/
structure Sparse (H : Ω → Submodule F2 (Word n)) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  each : ∀ g ≠ 0, ∑ ω, ind (g ∈ H ω) ≤ δ * Fintype.card Ω
  mean : ∑ g, ∑ ω, ind (g ∈ H ω) ≤ 2 ^ n * (δ * Fintype.card Ω)

/-- If the weights `m` are invariant under shifts that add any word to `f`, then `f` is uniformly distributed. -/
theorem sum_mul_of_shift {X : Type} [AddCommGroup X] [Fintype X] (f : X → Word n) (shift : Word n → X)
    (hf : ∀ x g, f (x + shift g) = f x + g) (m : X → ℝ) (hm : ∀ x g, m (x + shift g) = m x) (p : Word n → ℝ) :
    2 ^ n * ∑ x, m x * p (f x) = (∑ x, m x) * ∑ g, p g :=
  calc 2 ^ n * ∑ x, m x * p (f x) = ∑ _g : Word n, ∑ x, m x * p (f x) := by simp
    _ = ∑ g, ∑ x, m x * p (f x + g) := by
        refine sum_congr rfl fun g _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight (shift g))]
        simp only [Equiv.coe_addRight, hf, hm]
    _ = ∑ x, m x * ∑ g, p (f x + g) := by simp only [mul_sum, sum_comm (s := (univ : Finset X))]
    _ = (∑ x, m x) * ∑ g, p g := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => congrArg _ (Equiv.sum_comp (Equiv.addLeft (f x)) p)

/-- The true test, except that it is skipped, and counted as failed, unless it commutes with the tests of the other kind
in `U`. -/
def Careful (U : Submodule F2 (Form W)) (x : W → Word n) (a : Form W) : Prop := a ∈ U.perp ∧ combine x a = 0

/-- Somewhere on the path of the careful tests through the tree, the test modulo `H` has the other outcome. -/
def Misleads (H : Submodule F2 (Word n)) (U : Submodule F2 (Form W)) (t : DecisionTree (Form W) L)
    (x : W → Word n) : Prop :=
  ¬∀ a ∈ t.testsMade (Careful U x), combine x a ∈ H ↔ Careful U x a

variable {H : Ω → Submodule F2 (Word n)} {δ : ℝ} {U : Submodule F2 (Form W)}

theorem Along.careful {d : W → Word n} (h : Along U d) (x : W → Word n) : Careful U (x + d) = Careful U x := by
  ext a
  exact and_congr_right fun commutes => by rw [add_combine, h.combine_eq_zero commutes, add_zero]

variable [DecidableEq W]

/-- One test errs with probability at most `δ`. If the careful test is made and fails, it has seen a fixed nonzero word.
If it is skipped, the sum that it would have seen is uniformly distributed. -/
theorem Sparse.one_test (h : Sparse H δ) {m : (W → Word n) → ℝ} (nonneg : ∀ x, 0 ≤ m x)
    (even : ∀ d, Along U d → ∀ x, m (x + d) = m x) (a : Form W) :
    ∑ x, m x * ∑ ω, ind (combine x a ∈ H ω ∧ ¬Careful U x a) ≤ (∑ x, m x) * (δ * Fintype.card Ω) := by
  by_cases made : a ∈ U.perp
  · rw [sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nonneg x)
    by_cases zero : combine x a = 0
    · simpa [Careful, made, zero, ind] using mul_nonneg h.nonneg (Nat.cast_nonneg (Fintype.card Ω))
    · exact (sum_le_sum fun _ _ => ind_mono And.left).trans (h.each _ zero)
  · obtain ⟨u, hu, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one made
    rw [Submodule.perp_perp] at hu
    have uniform := sum_mul_of_shift (combine · a) (fun g i => u i • g)
      (fun x g => by simp only [add_combine, combine_smul_word, one, one_smul]) m
      (fun x g => even _ (along_smul hu g) x) fun g => ∑ ω, ind (g ∈ H ω)
    simp only [Careful, made, false_and, not_false_eq_true, and_true]
    refine le_of_mul_le_mul_left ?_ (pow_pos two_pos n)
    rw [uniform, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.mean (sum_nonneg fun x _ => nonneg x)

theorem sum_ind_mem_testsMade (t : DecisionTree (Form W) L) (passes : Form W → Prop) :
    ∑ a, ind (a ∈ t.testsMade passes) ≤ t.depth := by
  classical
  have count : ∑ a, ind (a ∈ t.testsMade passes) = (t.testsMade passes).toFinset.card := by
    simp only [ind_eq, sum_boole]
    congr 2
    ext
    simp
  rw [count]
  exact Nat.cast_le.2 ((List.toFinset_card_le _).trans (t.length_testsMade_le _))

/-- A tree of depth `d` misleads with probability at most `d δ`. -/
theorem Sparse.misleads (h : Sparse H δ) {φ : Ket (W → Word n)} (spread : Spread U φ) {t : DecisionTree (Form W) L}
    {d : ℕ} (depth : t.depth ≤ d) :
    ∑ ω, normSq (keep (Misleads (H ω) U t) φ) ≤ d * δ * (Fintype.card Ω * normSq φ) := by
  -- The weight of the words `x`, if the test `a` is on their path.
  let m (a : Form W) (x : W → Word n) : ℝ := ‖φ x‖ ^ 2 * ind (a ∈ t.testsMade (Careful U x))
  let errs (a : Form W) (x : W → Word n) (ω : Ω) : Prop := combine x a ∈ H ω ∧ ¬Careful U x a
  have union (ω x) : ‖φ x‖ ^ 2 * ind (Misleads (H ω) U t x) ≤ ∑ a, m a x * ind (errs a x ω) := by
    simp only [m, mul_assoc, ← mul_sum, ← ind_and]
    refine mul_le_mul_of_nonneg_left (ind_le_sum fun wrong => ?_) (sq_nonneg _)
    refine by_contra fun none => wrong fun a made => ?_
    exact ⟨fun passes => by_contra fun fails => none ⟨a, made, passes, fails⟩, fun passes => passes.2 ▸ zero_mem _⟩
  have total : ∑ a, ∑ x, m a x ≤ normSq φ * d := by
    rw [sum_comm, normSq, sum_mul]
    refine sum_le_sum fun x _ => (mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (sum_ind_mem_testsMade t _).trans (Nat.cast_le.2 depth)
  calc _ ≤ ∑ ω, ∑ x, ∑ a, m a x * ind (errs a x ω) :=
        sum_le_sum fun ω _ => (normSq_keep ..).trans_le (sum_le_sum fun x _ => union ω x)
    _ = ∑ a, ∑ x, m a x * ∑ ω, ind (errs a x ω) := by
        simp only [mul_sum]
        exact sum_comm.trans ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm)
    _ ≤ ∑ a, (∑ x, m a x) * (δ * Fintype.card Ω) := by
        refine sum_le_sum fun a _ => ?_
        refine h.one_test (fun _ => mul_nonneg (sq_nonneg _) (ind_nonneg _)) (fun d along x => ?_) a
        simp only [m, spread d along, along.careful]
    _ ≤ normSq φ * d * (δ * Fintype.card Ω) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right total (mul_nonneg h.nonneg (Nat.cast_nonneg _))
    _ = _ := by ring

end QuantumIdealCipher
