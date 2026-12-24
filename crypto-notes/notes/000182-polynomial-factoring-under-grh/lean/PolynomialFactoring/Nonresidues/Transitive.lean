import PolynomialFactoring.Arithmetic.Permutation
import PolynomialFactoring.Berlekamp.Roots
import PolynomialFactoring.Nonresidues.Finds

/-!
# Roots that are permuted transitively

Suppose that known polynomials permute a set of unknown roots, and can take any of them to any other. Then every subset
can be split. Take a polynomial that moves one of its elements to another. If it maps the subset to itself, the
permutation rule applies. If not, some elements stay and others leave.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

/-- The list `l` is a factorization of `f` into irreducible polynomials. -/
def IsFactorization {K : Type} [Field K] (f : K[X]) (l : List K[X]) : Prop := (∀ g ∈ l, Irreducible g) ∧ l.prod = f

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {S : ∀ a, Finset (K a)}
  {n : α → ℕ}

/-- If the permutations `σ j`, for `j < n`, take any element of `S` to any other, then all of `S` is found. -/
theorem finds_factorization_of_transitive (σ : ∀ a, ℕ → (K a)[X]) (hK : Effective e K)
    (hyp : HasNonresiduesBelow e K n) (hn : PTime e n) (hS : PTime e fun a => vanishing (S a))
    (hσ : PTime (ext e fun _ => ℕ) fun p => σ p.1 p.2) (nonempty : ∀ a, (S a).Nonempty)
    (usable : ∀ a (r : ℕ), 0 < r → r ≤ (S a).card → (r : K a) ≠ 0 ∧ r < n a)
    (transitive : ∀ a, ∀ x ∈ S a, ∀ y ∈ S a, ∃ j < n a, (σ a j).eval x = y ∧ Set.InjOn (σ a j).eval (S a)) :
    Finds e fun a => IsFactorization (vanishing (S a)) := by
  have := hK.finite
  have (a : α) := Fintype.ofFinite (K a)
  -- The permutation rule is run for every divisor `g` and every `j`.
  have hK' := (hK.pull _ (ptree_ext (ι := fun a => (K a)[X]))).pull _ (ptree_ext (ι := fun _ => ℕ))
  obtain ⟨split, time, splits⟩ := SplitsWhen.permutation (σ := fun p => σ p.1.1 p.2) hK'
    ((hyp.pull _ ptree_ext).pull _ ptree_ext) hn.weaken.weaken
    (PTime.vanishingZeros (g := fun p => p.1.2) hK' (by ptime)) (by ptime)
  let tried (a : α) (g : (K a)[X]) (j : ℕ) : (K a)[X] := split ⟨⟨a, g⟩, j⟩
  replace time : PTime (ext (ext e fun a => (K a)[X]) fun _ => ℕ) fun p => tried p.1.1 p.1.2 p.2 := time
  obtain ⟨factors, time, correct⟩ := exists_factorization_of_candidates hK hS
    (fun a g => ((List.range (n a)).map fun j => tried a g j) ++ (List.range (n a)).map fun j => g.comp (σ a j))
    (by clear_value tried; effective)
  refine ⟨factors, time, fun a => correct a (fun g dvd pos reducible => ?_) (by simpa using nonempty a)⟩
  have ne := ne_zero_of_natDegree_gt pos
  have subset : zeros g ⊆ S a := fun x hx =>
    eval_vanishing_eq_zero.1 (eval_eq_zero_of_dvd_of_eval_eq_zero dvd (mem_zeros.1 hx).2)
  obtain ⟨x, hx, y, hy, differ⟩ := Finset.one_lt_card.1 (two_le_card_zeros dvd pos reducible)
  obtain ⟨j, lt, rfl, inj⟩ := transitive a x (subset hx) y (subset hy)
  by_cases maps : Set.MapsTo (σ a j).eval (zeros g) (zeros g)
  · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 lt)), Separates.sharesProperFactor ?_⟩
    exact splits ⟨⟨a, g⟩, j⟩ ⟨fun r pos le => usable a r pos (le.trans (Finset.card_le_card subset)),
      ((zeros g).finite_toSet.injOn_iff_bijOn_of_mapsTo maps).1 (inj.mono (Finset.coe_subset.2 subset)),
      x, hx, differ.symm⟩
  · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 lt)), Separates.sharesProperFactor ?_⟩
    exact ⟨⟨x, hx, by simpa [ne] using hy⟩, by simpa [Set.MapsTo, ne] using maps⟩

end PolynomialFactoring
