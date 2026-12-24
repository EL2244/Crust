import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys

/-! # The parameters of the scheme

The general construction of Three XORs has three parameters W, j and m. It has an overhead U = 2^(E j), for an absolute constant E, and
runs in time polynomial in 2^(U² m). For the security parameter t = 2^ℓ we let U be a small power of log ℓ, and m = ℓ/U². -/

noncomputable section
namespace CircuitMinimization
open Pke Pke.GeneralProof Filter Unif
open Pke.IndependentFactors (Sig.ka)

/-- The exponent of the overhead. -/
abbrev E₀ : ℕ := Generic.E Sig.ka

/-- The largest j with 2^(R j) ≤ log ℓ. -/
def ratio (R ℓ : ℕ) : ℕ := ℓ.log2.log2 / R

/-- The triple (W, j, m). -/
def parameters (R ℓ : ℕ) : ℕ × ℕ × ℕ := (4 * R * (E₀ * ratio R ℓ + 4), ratio R ℓ, ℓ / U (ratio R ℓ) ^ 2)

/-- The parameters, and the bound on the running time, can be computed from t in polynomial time. -/
theorem parameters_time (R ℓ₀ : ℕ) : PTime (Coded.enc : ℕ → Unif.Tree) fun t =>
    (args (parameters R (max t.log2 ℓ₀)), 2 ^ top (parameters R (max t.log2 ℓ₀))) := by
  have t : PTime (Coded.enc : ℕ → Unif.Tree) fun t => t := .self
  have ℓ : PTime (Coded.enc : ℕ → Unif.Tree) fun t => max t.log2 ℓ₀ := t.log2.maxNat (.const _)
  have bound : PBound (Coded.enc : ℕ → Unif.Tree) fun t => 2 ^ max t.log2 ℓ₀ :=
    ((t.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const (2 ^ ℓ₀))).of_le fun _ => by
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (max_le (by omega) (by omega))
  have j := ℓ.log2.log2.divNat (.const R)
  have square := ((PTime.powNat (.const 2) j (bound.two_pow_of_le fun _ =>
    (Nat.div_le_self ..).trans ((Nat.log2_le_self _).trans (Nat.log2_le_self _)))).powConst E₀).powConst 2
  have m := ℓ.divNat square
  exact (((PTime.const (4 * R)).mulNat (((PTime.const E₀).mulNat j).addNat (.const 4))).cons (j.cons (m.cons .nil))).pair
    (.powNat (.const 2) (square.mulNat m) (bound.two_pow_of_le fun _ => Nat.mul_div_le ..))

variable {R : ℕ} (pos : 0 < R)
include pos

theorem ratio_tendsto : Tendsto (ratio R) atTop atTop :=
  ((LowExp.id.div_const one_pos pos).tendsto one_pos).comp (tendsto_log2.comp tendsto_log2)

/-- The number 2^j is about the R-th root of log ℓ. So m is larger than every fixed power of it. -/
theorem parameters_large (c : ℕ) : ∀ᶠ ℓ : ℕ in atTop, (2 ^ ratio R ℓ) ^ R ≤ ℓ.log2 ∧ ℓ.log2 ≤ 2 ^ (R * (ratio R ℓ + 1)) ∧
    (2 ^ ratio R ℓ) ^ c + c + (ℓ.log2 + 1) * 2 ≤ ℓ / U (ratio R ℓ) ^ 2 := by
  have polynomial : ∀ᶠ x : ℕ in atTop, (x ^ c + c + (x + 1) * 2) * (x ^ E₀) ^ 2 ≤ 2 ^ x := by growth
  filter_upwards [tendsto_log2.eventually polynomial, tendsto_log2.eventually_ge_atTop 1, eventually_ge_atTop 1] with ℓ small _ _
  have root : (2 ^ ratio R ℓ) ^ R ≤ ℓ.log2 :=
    (pow_mul ..).ge.trans ((Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..)).trans (Nat.log2_self_le (by omega)))
  have below : 2 ^ ratio R ℓ ≤ ℓ.log2 := (Nat.le_self_pow pos.ne' _).trans root
  refine ⟨root, Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ _ pos)),
    (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _)))).2
      (le_trans ?_ (small.trans (Nat.log2_self_le (by omega))))⟩
  gcongr

end CircuitMinimization
