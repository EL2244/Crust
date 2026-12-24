import PolynomialFactoring.Berlekamp.Factors
import PolynomialFactoring.Arithmetic.Zeros

/-!
# From splitting to finding all roots

The product of the distinct linear factors of a polynomial is easy to compute. Splitting its set of roots again and
again finds them all.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Field

variable {K : Type} [Field K] {g t : K[X]} {S : Finset K}

theorem two_le_card_zeros [Fintype K] (dvd : g ∣ vanishing S) (pos : 0 < g.natDegree) (reducible : ¬Irreducible g) :
    2 ≤ (zeros g).card := by
  have le := natDegree_le_of_dvd (dvd_vanishing_zeros dvd) (monic_vanishing _).ne_zero
  have : g.natDegree ≠ 1 := fun one =>
    reducible (irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos Nat.one_pos).2 one))
  rw [natDegree_vanishing] at le
  omega

theorem Separates.sharesProperFactor (h : Separates t (zeros g)) : SharesProperFactor g t := by
  obtain ⟨⟨x, hx, zero⟩, y, hy, ne⟩ := h
  exact ⟨fun coprime => isCoprime_vanishing_iff.1 (coprime.of_isCoprime_of_dvd_left (vanishing_zeros_dvd g)) x hx zero,
    fun dvd => ne (eval_eq_zero_of_dvd_of_eval_eq_zero dvd (mem_zeros.1 hy).2)⟩

/-- An irreducible polynomial that has a root is linear, and the root can be read from its coefficients. -/
theorem eq_of_irreducible_of_root {x : K} (irreducible : Irreducible g) (root : g.eval x = 0) :
    -g.coeff 0 * g.leadingCoeff⁻¹ = x := by
  have one : g.natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irreducible root)
  rw [eval_eq_sum_range, one, Finset.sum_range_succ, Finset.sum_range_one] at root
  rw [mul_inv_eq_iff_eq_mul₀ (leadingCoeff_ne_zero.2 irreducible.ne_zero), leadingCoeff, one]
  linear_combination -root

end Field

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {n : α → ℕ}

/-- Given a nonzero polynomial of degree at most `n` over `F`, an algorithm makes a list that contains all its roots in
the subfield `K`. -/
def FindsRoots (e : α → Tree) (K F : α → Type) [∀ a, Field (K a)] [∀ a, Coded (F a)] [∀ a, CommRing (F a)]
    [∀ a, Algebra (K a) (F a)] (n : α → ℕ) : Prop :=
  ∃ roots : ∀ a, (F a)[X] → List (F a), (PTime (ext e fun a => (F a)[X]) fun p => roots p.1 p.2) ∧
    ∀ a μ c, μ ≠ 0 → μ.natDegree ≤ n a → μ.eval (algebraMap (K a) (F a) c) = 0 → algebraMap (K a) (F a) c ∈ roots a μ

/-- An algorithm that splits sets of at most `n` roots finds all the roots of a polynomial of degree at most `n`. -/
theorem findsRoots_of_splits [∀ a, Fintype (K a)] (hK : Effective e K)
    (splitter : SplitsWhen (ext e fun a => (K a)[X]) (fun p => zeros p.2) fun p =>
      2 ≤ (zeros p.2).card ∧ (zeros p.2).card ≤ n p.1) : FindsRoots e K K n := by
  obtain ⟨split, time, splits⟩ : ∃ split : ∀ a, (K a)[X] → (K a)[X],
      (PTime (ext e fun a => (K a)[X]) fun p => split p.1 p.2) ∧
      ∀ a g, 2 ≤ (zeros g).card ∧ (zeros g).card ≤ n a → Separates (split a g) (zeros g) :=
    let ⟨split, time, splits⟩ := splitter
    ⟨fun a g => split ⟨a, g⟩, time, fun a g => splits ⟨a, g⟩⟩
  -- Factor the product of the distinct linear factors, and read a root from each factor.
  obtain ⟨factors, time, correct⟩ := exists_factorization_of_candidates (e := ext e fun a => (K a)[X])
    (f := fun p => vanishing (zeros p.2)) (by effective) (by effective) (fun p g => [split p.1 g]) (by effective)
  refine ⟨fun a μ => (factors ⟨a, μ⟩).map fun g => -g.coeff 0 * g.leadingCoeff⁻¹,
    time.map (f := fun _ g => -g.coeff 0 * g.leadingCoeff⁻¹) (by effective), fun a μ c ne le root => ?_⟩
  have mem : c ∈ zeros μ := mem_zeros.2 ⟨ne, root⟩
  obtain ⟨irreducible, prod⟩ := correct ⟨a, μ⟩
    (fun g dvd pos reducible => ⟨_, List.mem_singleton_self _, (splits a g ⟨two_le_card_zeros dvd pos reducible,
      (card_zeros_le g).trans
        ((natDegree_le_of_dvd (dvd.trans (vanishing_zeros_dvd μ)) ne).trans le)⟩).sharesProperFactor⟩)
    (by rw [natDegree_vanishing]; exact Finset.card_pos.2 ⟨c, mem⟩)
  have root := (congrArg (eval c) prod).trans (eval_vanishing_eq_zero.2 mem)
  rw [eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at root
  obtain ⟨g, hg, root⟩ := root
  exact List.mem_map.2 ⟨g, hg, eq_of_irreducible_of_root (irreducible g hg) root⟩

/-- For a polynomial over an extension, the roots in the subfield are among the roots of its coordinates. -/
theorem FindsRoots.extension {h : ∀ a, (K a)[X]} (finds : FindsRoots e K K n) (hK : Effective e K) (hh : Modulus e h) :
    FindsRoots e K (fun a => AdjoinRoot (h a)) n := by
  obtain ⟨roots, time, correct⟩ := finds
  have := hh.ptime
  refine ⟨fun a μ => (List.range ((h a).natDegree + 1)).flatMap fun j =>
    (roots a (coordinate μ j)).map fun c => AdjoinRoot.of (h a) c, by effective, fun a μ c ne le root => ?_⟩
  obtain ⟨j, hj, ne⟩ := exists_coordinate_ne_zero (hh.monic a) ne
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj),
    List.mem_map.2 ⟨c, correct a _ c ne ((natDegree_coordinate_le ..).trans le) ?_, rfl⟩⟩
  rw [AdjoinRoot.algebraMap_eq] at root
  simp [eval_coordinate (hh.monic a), root, remainder_eq (hh.monic a)]

end PolynomialFactoring
