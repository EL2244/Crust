import AndGates.Explicit.Algebras
import AndGates.Explicit.Orders
import Shared.Algebra.Fields.Trace

/-!
# Descending to a subfield

A field of degree `n m` has a subfield of degree `n`, onto which the relative trace maps it. The trace of one of the basis
vectors generates this subfield. To see this, let `ζ` be a primitive `n`-th root of unity. The *resolvent*
`Σ ζ ^ i x ^ 2 ^ i` is a nonzero linear map, and it vanishes at `x` if the trace of `x` lies in a smaller field.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Finset Polynomial

/-- The trace from a field of degree `n m` to its subfield of degree `n`. -/
def relativeTrace {R : Type} [CommRing R] (n m : ℕ) (x : R) : R := ∑ k ∈ range m, x ^ 2 ^ (n * k)

section Field

variable {F : Type} [Field F] {n m : ℕ} {ζ : F}

/-- Lagrange's resolvent. -/
def resolvent (ζ : F) (n : ℕ) (x : F) : F := ∑ i ∈ range n, ζ ^ i * x ^ 2 ^ i

theorem sum_shift {g : ℕ → F} (periodic : ∀ i, g (n + i) = g i) (d : ℕ) :
    ∑ i ∈ range n, g (d + i) = ∑ i ∈ range n, g i := by
  have := sum_range_add g n d
  rw [add_comm n, sum_range_add] at this
  simp only [periodic] at this
  linear_combination this

/-- The resolvent vanishes on proper subfields. -/
theorem dvd_of_resolvent_ne_zero (hζ : IsPrimitiveRoot ζ n) {y : F} (hn : y ^ 2 ^ n = y) (ne : resolvent ζ n y ≠ 0)
    {d : ℕ} (hd : y ^ 2 ^ d = y) : n ∣ d := by
  have shift := sum_shift (n := n) (g := fun i => ζ ^ i * y ^ 2 ^ i) (by simp [pow_add, pow_mul, hn, hζ.pow_eq_one]) d
  simp only [pow_add, pow_mul, hd, mul_assoc, ← mul_sum] at shift
  exact hζ.dvd_of_pow_eq_one d (mul_right_cancel₀ ne (shift.trans (one_mul _).symm))

variable [Fintype F] [Algebra 𝔽₂ F]

/-- Every basis has a member whose trace generates the subfield. -/
theorem exists_natDegree_minpoly_relativeTrace (dim : Module.finrank 𝔽₂ F = n * m) (hζ : IsPrimitiveRoot ζ n) {ι : Type}
    (b : Module.Basis ι 𝔽₂ F) : ∃ j, (minpoly 𝔽₂ (relativeTrace n m (b j))).natDegree = n := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap 𝔽₂ F).injective 2
  have pos : 0 < n * m := dim ▸ Module.finrank_pos
  have card : Fintype.card F = 2 ^ (n * m) := by rw [Module.card_eq_pow_finrank (K := 𝔽₂), dim, ZMod.card]
  -- As a polynomial, the resolvent has too small a degree to vanish everywhere.
  obtain ⟨j, ne⟩ : ∃ j, resolvent ζ (n * m) (b j) ≠ 0 := by
    by_contra! zero
    have zero : F2.linearMap (.mk' (resolvent ζ (n * m)) fun x y => by
      simp only [resolvent, add_pow_char_pow, mul_add, sum_add_distrib]) = 0 := b.ext zero
    have roots := FiniteField.card_le_of_linearized_eq_zero one_lt_two (c := fun i : Fin (n * m) => ζ ^ i.val) (s := univ)
      (fun h => by simpa using congrFun h ⟨0, pos⟩) fun x _ => (sum_range _).symm.trans (LinearMap.congr_fun zero x)
    rw [card_univ, card, Nat.pow_le_pow_iff_right one_lt_two] at roots
    omega
  have factors (m : ℕ) (x : F) : resolvent ζ (n * m) x = resolvent ζ n (relativeTrace n m x) := by
    induction m with
    | zero => simp [resolvent, relativeTrace]
    | succ m ih =>
      simp only [resolvent, relativeTrace] at ih ⊢
      rw [Nat.mul_succ, sum_range_add, ih]
      simp [sum_range_succ, add_pow_char_pow, mul_add, sum_add_distrib, pow_add, pow_mul ζ, pow_mul x, hζ.pow_eq_one]
  have fixed : relativeTrace n m (b j) ^ 2 ^ n = relativeTrace n m (b j) := by
    have := sum_shift (n := m) (g := fun k => b j ^ 2 ^ (n * k))
      (fun k => by simp only [mul_add, pow_add, pow_mul (b j), ← card, FiniteField.pow_card]) 1
    simpa only [relativeTrace, sum_pow_char_pow, ← pow_mul (b j), ← pow_add, add_comm 1, mul_add, mul_one] using this
  have period := FiniteField.pow_card_pow_eq_self_iff (.of_finite 𝔽₂ (relativeTrace n m (b j)))
  rw [ZMod.card] at period
  exact ⟨j, Nat.dvd_antisymm ((period n).1 fixed)
    (dvd_of_resolvent_ne_zero hζ fixed (factors .. ▸ ne) ((period _).2 dvd_rfl))⟩

end Field

/-- The minimal polynomial of the trace of `X ^ j`, from `𝔽₂[X] / (f)` to its subfield of degree `n`. -/
def candidate (f : 𝔽₂[X]) (n j : ℕ) : 𝔽₂[X] := minpoly 𝔽₂ (relativeTrace n (f.natDegree / n) (AdjoinRoot.root f ^ j))

theorem irreducible_candidate {f : 𝔽₂[X]} (hf : Irreducible f) (n j : ℕ) : Irreducible (candidate f n j) :=
  have := Fact.mk hf
  have := AdjoinRoot.finite_of_ne_zero hf.ne_zero
  have inField (F : Type) [Field F] [Finite F] [Algebra 𝔽₂ F] (x : F) := minpoly.irreducible (.of_finite 𝔽₂ x)
  inField (AdjoinRoot f) _

theorem exists_natDegree_candidate {f : 𝔽₂[X]} {n : ℕ} (hf : Irreducible f) (pos : 0 < order f) (roots : n ∣ order f)
    (dvd : n ∣ f.natDegree) : ∃ j : Fin f.natDegree, (candidate f n j).natDegree = n := by
  have := Fact.mk hf
  have := @Fintype.ofFinite _ (AdjoinRoot.finite_of_ne_zero hf.ne_zero)
  obtain ⟨j, hj⟩ := exists_natDegree_minpoly_relativeTrace (F := AdjoinRoot f)
    ((AdjoinRoot.finrank_eq_natDegree hf.ne_zero).trans (Nat.mul_div_cancel' dvd).symm)
    ((IsPrimitiveRoot.orderOf (AdjoinRoot.root f)).pow pos (Nat.div_mul_cancel roots).symm)
    (AdjoinRoot.powerBasis hf.ne_zero).basis
  rw [PowerBasis.basis_eq_pow] at hj
  exact ⟨j, hj⟩

variable {α : Type} {e : α → Tree} {n m j : α → ℕ} {f : α → 𝔽₂[X]}

theorem ptime_relativeTrace {R : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)] {x : ∀ a, R a} (add : PAdd e R)
    (mul : PMul e R) (hn : PTime e n) (hm : PTime e m) (hx : PTime e x) :
    PTime e fun a => relativeTrace (n a) (m a) (x a) := by
  polytime [ptime_pow_two_pow]

theorem ptime_candidate (hf : PTime e f) (nonconstant : ∀ a, 0 < (f a).natDegree) (hn : PTime e n) (hj : PTime e j) :
    PTime e fun a => candidate (f a) (n a) (j a) := by
  obtain ⟨_, ring, root⟩ := computedAlgebra_adjoinRoot hf nonconstant
  have hm : PTime e fun a => (f a).natDegree / n a := by polytime
  have := ring.ptime_minpoly (ptime_relativeTrace ring.add ring.mul hn hm (.pow ring.mul root hj))
  exact this

/-- An irreducible polynomial whose degree and order are multiples of `n` yields one of degree `n`, in polynomial time. -/
theorem exists_subfield (hn : PTime e n) (hf : PTime e f)
    (h : ∀ a, Irreducible (f a) ∧ 0 < order (f a) ∧ n a ∣ order (f a) ∧ n a ∣ (f a).natDegree) :
    ∃ g : α → 𝔽₂[X], PTime e g ∧ ∀ a, Irreducible (g a) ∧ (g a).natDegree = n a := by
  have nonconstant (a) := (h a).1.natDegree_pos
  have computed : PTime (ext e fun a => Fin (f a).natDegree) fun p => candidate (f p.1) (n p.1) p.2 :=
    ptime_candidate hf.weaken (fun p => nonconstant p.1) hn.weaken (.finVal .var)
  obtain ⟨j, hj, degree⟩ := PDec.exists_ptime (p := fun a (j : Fin _) => (candidate (f a) (n a) j).natDegree = n a)
    (.fin (ptime_natDegree hf)) (.eq (ptime_natDegree computed) hn.weaken) fun a =>
      let ⟨irreducible, pos, roots, dvd⟩ := h a
      exists_natDegree_candidate irreducible pos roots dvd
  exact ⟨_, ptime_candidate hf nonconstant hn hj.finVal, fun a => ⟨irreducible_candidate (h a).1 _ _, degree a⟩⟩

end AndGates.Shoup
