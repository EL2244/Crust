import BranchingTimeSpace.Shoup.Relations
import BranchingTimeSpace.Shoup.Roots

/-!
# Multiplying coprime degrees

If `θ` and `η` are nonzero and have coprime degrees `a` and `b`, then `θ η` has degree `a b`. Each of its powers is a known
combination of the `a b` products `θⁱ ηʲ`, so its minimal polynomial is a linear relation among `a b + 1` known vectors.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial Finset

variable {L : Type} [Field L] [Algebra Bit L] {f g : Poly} {θ η : L}

/-- If `n` squarings fix `θ η`, then `n b` of them fix `η` too, and so they fix `θ`. -/
theorem dvd_period_of_mul (hf : Irreducible f) (hg : Irreducible g) (hθ : aeval θ f = 0) (hη : aeval η g = 0) (ne : g ≠ X)
    (coprime : f.natDegree.Coprime g.natDegree) {n : ℕ} (fixed : (θ * η) ^ 2 ^ n = θ * η) : f.natDegree ∣ n := by
  have nonzero : η ≠ 0 := fun zero => ne ((minpoly.eq_of_irreducible_of_monic hg hη (monic_of_ne_zero hg.ne_zero)).trans
    (minpoly.eq_of_irreducible_of_monic irreducible_X (by simpa using zero) monic_X).symm)
  have both := FiniteField.pow_pow_eq_self_of_dvd fixed (dvd_mul_right n g.natDegree)
  rw [mul_pow, (pow_two_pow_eq_self_iff hg hη _).2 (dvd_mul_left ..)] at both
  exact coprime.dvd_of_dvd_mul_right ((pow_two_pow_eq_self_iff hf hθ _).1 (mul_right_cancel₀ nonzero both))

/-- The coordinates of `θ ^ k` in the basis `1, θ, θ², …` are the coefficients of `X ^ k` modulo `f`. -/
theorem pow_eq_sum (hf : Irreducible f) (hθ : aeval θ f = 0) (k : ℕ) :
    θ ^ k = ∑ i : Fin f.natDegree, (X ^ k %ₘ f).coeff i • θ ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range fun i => (X ^ k %ₘ f).coeff i • θ ^ i,
    ← aeval_eq_sum_range' (natDegree_modByMonic_lt _ (monic_of_ne_zero hf.ne_zero) hf.ne_one),
    aeval_modByMonic_eq_self_of_root hθ, aeval_X_pow]

/-- The coefficient of `θⁱ ηʲ` in `(θ η) ^ k`, where `t = (i, j)`. -/
def productPower (f g : Poly) (k : ℕ) (t : Fin f.natDegree × Fin g.natDegree) : Bit :=
  (X ^ k %ₘ f).coeff t.1 * (X ^ k %ₘ g).coeff t.2

theorem IsRelation.aeval_mul {n : ℕ} {h : Poly} (relation : IsRelation n (productPower f g) h) (hf : Irreducible f)
    (hg : Irreducible g) (hθ : aeval θ f = 0) (hη : aeval η g = 0) : aeval (θ * η) h = 0 := by
  have power (k : ℕ) : (θ * η) ^ k = ∑ t, productPower f g k t • (θ ^ t.1.val * η ^ t.2.val) := by
    rw [mul_pow, pow_eq_sum hf hθ k, pow_eq_sum hg hη k, sum_mul_sum, Fintype.sum_prod_type]
    simp only [productPower, smul_mul_smul_comm]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le relation.1), ← Fin.sum_univ_eq_sum_range]
  simp only [power, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  simp only [← Finset.sum_smul, mul_comm (h.coeff _)]
  rw [relation.2 t, zero_smul]

/-- The minimal polynomial of `θ η`. The polynomial `X`, whose root is zero, has degree one and contributes nothing. -/
def compositum (f g : Poly) : Poly :=
  if f = X then g else if g = X then f
  else findRelation (f.natDegree * g.natDegree) (fun k t => productPower f g k t) fun h => h = 0

theorem compositum_spec {a b : ℕ} (hf : IrreducibleOfDegree f a) (hg : IrreducibleOfDegree g b) (coprime : a.Coprime b) :
    IrreducibleOfDegree (compositum f g) (a * b) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  unfold compositum
  split_ifs with fX gX
  · exact ⟨hg, by simp [fX]⟩
  · exact ⟨hf, by simp [gX]⟩
  obtain ⟨θ, hθ⟩ := exists_root hf
  obtain ⟨η, hη⟩ := exists_root hg
  obtain ⟨h, some⟩ := exists_isRelation (n := f.natDegree * g.natDegree) (productPower f g) (by simp)
  obtain ⟨relation, ne⟩ := (found_findRelation _ _ (Trivial := fun h => h = 0) rfl fun _ _ hg hh => by
    rw [hg, hh, add_zero]).of_exists some
  exact irreducibleOfDegree_of_root ne (relation.aeval_mul hf hg hθ hη) relation.1 fun n fixed =>
    coprime.mul_dvd_of_dvd_of_dvd (dvd_period_of_mul hf hg hθ hη gX coprime fixed)
      (dvd_period_of_mul hg hf hη hθ fX coprime.symm (by rwa [mul_comm]))

@[ptime] theorem ptime_compositum {α : Type} {e : α → Complexity.Tree} {f g : α → Poly} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => compositum (f a) (g a) := by polytime

end BranchingTimeSpace.Shoup
