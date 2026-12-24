import DeterminantPCP.Statements
import DeterminantPCP.Curve.Algorithm

/-!
# Vectors from a curve

This file proves Proposition A.1, which gives the vectors of Lemma 6.2. Section 6.1 takes them from the tower of Garcia and
Stichtenoth, by way of its genus and the Riemann–Roch theorem. That tower is one of Drinfeld modular curves, as Elkies
observed. We use the related curves of Appendix A, the Drinfeld modular curves with full level structure. Their symmetry lets
us write down enough functions by hand, so that no places, divisors or genus are needed, and everything happens among power
series in one variable `t`. The field has `q = ℓ²` elements.

* **The functions** (`Torsion`, `Forms`). Take the series `v` that are sent to zero by `n` applications of the additive
  map `φ(v) = v + t v^ℓ + (1 + t) v^q`. A form of weight `m` is a combination of products of at most `m` reciprocals
  `1 / v`, where a factor `t` counts as `ℓ - 1` of them.
* **The points** (`Galois`, `Points`) are the elements of the Galois group of those series. The value of a form at a point
  is the constant term of its conjugate.
* **Few zeros** (`AreBranches.zeros_le`). The product of the conjugates of a form is a function of `t` of low degree. So a
  nonzero form of weight `m` vanishes on at most a fraction `m / (ℓ - 1)` of the points, counted with multiplicity.
* **The code** (`Words`) consists of the forms of weight 2. It is defined over the field with `q` elements, because at
  `t = 0` the Frobenius map is `v ↦ v + φ v`.
* **Constant rate** (`Rate`). A large subgroup is a 2-group, and a form with nonzero trace has independent conjugates
  under it.
* **All sizes** (`Eisenstein`, `Growth`). The number of points tends to infinity with `n`, by bounded factors.
* **The algorithm** (`Truncation`, `Conjugates`, `Algorithm`, `Systematic`) works with the first coefficients of the series.
  It finds the points by linear algebra, and brings the code into systematic form.

A product of two words has weight 4, which gives the fraction `4 / (ℓ - 1)` of zeros.
-/

noncomputable section

namespace DeterminantPCP

open Complexity Curve

/-- A field with `4 ^ j` elements suits the curve with `ℓ = 2 ^ j`. -/
theorem admissible (F : Type) [Field F] [Fintype F] {j ℓ : ℕ} (hj : 2 ≤ j) (hF : Fintype.card F = 4 ^ j) (hℓ : ℓ = 2 ^ j) :
    Admissible ℓ ∧ Fintype.card F = ℓ ^ 2 ∧ CharP F 2 :=
  have size : Fintype.card F = 2 ^ (j * 2) := by rw [hF, mul_comm, pow_mul]; rfl
  ⟨⟨⟨j, hℓ⟩, hℓ ▸ Nat.pow_le_pow_right Nat.two_pos hj⟩, by rw [size, hℓ, pow_mul], charP_of_card_eq_prime_pow size⟩

/-- The vectors are computed in time polynomial in `s`. -/
theorem ptime_squareCode (F : Type) [Field F] [Fintype F] [Coded F] {j : ℕ} (hj : 3 ≤ j) (hF : Fintype.card F = 4 ^ j) :
    ∃ (N : ℕ → ℕ) (u : ∀ s, Fin (N s + 1) → Fin s → F), PTime enc N ∧ PTime enc u ∧
      ∀ s, 1 ≤ s → s ≤ N s + 1 ∧ N s + 1 ≤ (2 ^ j) ^ 5 * s ∧ IsSquareCode (u s) (4 / (2 ^ j - 1)) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨_, hF, _⟩ := admissible F (by omega) hF hℓ
  have := ell_bounds ℓ
  let k := AlgebraicClosure F
  -- Try all the levels that have polynomially many torsion points.
  let b (s : ℕ) := (ℓ ^ 5 * max s 1).log2 + 1
  have small {α : Type} {e : α → Tree} {s n : α → ℕ} (hs : PTime e s) (lt : ∀ a, n a < b (s a)) :
      PBound e fun a => 2 ^ n a :=
    (PTime.pbound (n := fun a => ℓ ^ 5 * max (s a) 1) (by polytime)).two_pow_of_le_log 1 fun a =>
      (Nat.le_of_lt_succ (lt a)).trans_eq (one_mul _).symm
  obtain ⟨count, hcount, is_count, -⟩ := ptime_level k hF (e := ext enc fun s => Fin (b s)) (n := fun p => p.2.val)
    (by polytime) (small (s := Sigma.fst) (by polytime) fun p => p.2.2)
  obtain ⟨n, hn, good⟩ := PDec.exists_ptime (e := enc) (ι := fun s => Fin (b s)) (by polytime)
    (p := fun s n => (ℓ - 1) * max s 1 ≤ count ⟨s, n⟩ + 1 ∧ count ⟨s, n⟩ + 1 ≤ ℓ ^ 5 * max s 1) (by polytime) fun s => by
      obtain ⟨n, many, few⟩ := exists_level k ℓ (m := (ℓ - 1) * max s 1) (Nat.mul_pos (by omega) (by omega))
      replace few := few.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ℓ 1))).trans_eq
        (show _ = ℓ ^ 5 * max s 1 by ring))
      have power := (Nat.pow_le_pow_left (show 2 ≤ ℓ by omega) n).trans ((pow_le_card_point k ℓ n).trans few)
      refine ⟨⟨n, Nat.lt_succ_of_le ((Nat.le_log2 (Nat.pos_of_ne_zero (by positivity) |>.trans_le power).ne').2 power)⟩, ?_⟩
      rw [is_count]
      exact ⟨many, few⟩
  simp only [is_count] at good
  obtain ⟨N, hN, is_N, codes⟩ := ptime_level k hF (e := enc) (n := fun s => (n s).val) hn (small (by polytime) fun s => (n s).2)
  have room (s : ℕ) : s ≤ Module.finrank k (code k ℓ (n s + 1)) :=
    (le_max_left s 1).trans (Nat.le_of_mul_le_mul_left ((good s).1.trans (card_point_le k ℓ _)) (by omega))
  obtain ⟨u, hu, code⟩ := codes (fun s => s) (by polytime) room
  refine ⟨N, u, hN, hu, fun s pos => ⟨is_N s ▸ (room s).trans finrank_code_le, ?_, by simpa [hℓ] using code s⟩⟩
  rw [is_N, ← hℓ]
  simpa [max_eq_left pos] using (good s).2

/-- **Proposition A.1.** -/
theorem curveCode : CurveCode := by
  intro F _ _ _ j hj hF
  obtain ⟨N, u, hN, hu, spec⟩ := ptime_squareCode F hj hF
  refine ⟨fun s => ⟨N s, u s⟩, by polytime, fun s pos => ?_⟩
  obtain ⟨long, short, code⟩ := spec s pos
  refine ⟨long, short, code.basis, fun Λ => or_iff_not_imp_left.2 fun nonzero => ?_⟩
  obtain ⟨Q, same⟩ := (exists_quadraticForm_iff fun v => v ⬝ᵥ Λ.mulVec v).2
    ⟨Λ, fun v => by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]⟩
  have few := code.distance Q
  simp only [same] at few
  exact few (not_forall.1 nonzero)

end DeterminantPCP
