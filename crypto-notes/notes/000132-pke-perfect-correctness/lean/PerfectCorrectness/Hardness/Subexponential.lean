import PerfectCorrectness.Hardness.SizeBounds

/-! # Subexponential security is super-half-exponential -/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

variable {q : ℕ}

/-- The bound `2 ^ n ^ (1 / q)`. -/
def subexponential (q n : ℕ) : ℕ := 2 ^ Nat.nthRoot q n

theorem superHalfExponential_subexponential (hq : q ≠ 0) : SuperHalfExponential (subexponential q) := fun c pos => by
  have hc : c ≠ 0 := by omega
  have reaches {k n : ℕ} (le : ((k * c) ^ q) ^ c ≤ n) : 2 ^ k ≤ afterLoss (subexponential q) c n := by
    rw [le_afterLoss_iff hc, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos ((Nat.le_nthRoot_iff hq).2 ((Nat.le_nthRoot_iff hc).2 le))
  -- One application gets from a polynomial in `log n` to a polynomial in `n`, and the next from there to `2 ^ n`.
  obtain ⟨a, poly⟩ := (((PolyBounded.id.mul (.const c)).pow q).pow c).exists_le_pow
  filter_upwards [eventually_polylog_le ((((PolyBounded.id.succ.mul (.const a)).mul (.const c)).pow q).pow c),
    eventually_ge_atTop 2] with n polylog two
  refine reaches ((poly n two).trans (le_trans ?_ (reaches polylog)))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le a

theorem sizeBound_subexponential (hq : q ≠ 0) : SizeBound (subexponential q) :=
  (superHalfExponential_subexponential hq).sizeBound (nthRoot_mono hq) (PTime.self.nthRoot q) <|
    .of_forall fun _ => (Nat.le_self_pow hq _).trans (Nat.pow_nthRoot_le (.inl hq))

theorem exists_atSize_subexponential {P : ℕ → ℕ → ℝ → Prop} (h : Subexponentially P) (hP : Monotonic P) :
    ∃ q ≠ 0, AtSize (subexponential q) P := by
  obtain ⟨q, secure⟩ := (subexponentially_iff hP).1 h
  refine ⟨q + 1, q.succ_ne_zero, ?_⟩
  filter_upwards [secure, eventually_ge_atTop 1] with n secure pos
  exact secure _ ((Nat.pow_le_pow_right ((Nat.le_nthRoot_iff q.succ_ne_zero).2 (by simpa using pos)) q.le_succ).trans
    (Nat.pow_nthRoot_le (.inl q.succ_ne_zero)))

end PerfectCorrectness
