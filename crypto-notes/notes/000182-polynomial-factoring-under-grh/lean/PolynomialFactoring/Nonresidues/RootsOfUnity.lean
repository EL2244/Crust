import PolynomialFactoring.Berlekamp.Reduction
import PolynomialFactoring.Nonresidues.Names
import PolynomialFactoring.Nonresidues.Transitive

/-!
# The field of the `r`th roots of unity

It is given by an irreducible factor of `Φᵣ`. The keys of these factors are permuted transitively, and there are fewer
than `r` of them. So they are found with nonresidues for the primes below `r` alone, and they tell the factors apart. In
a field that is too small to hold the keys, Berlekamp's reduction tries every element.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Classical

/-- Take the linear factor for the key of one factor of `g`, and substitute the name into it. The result vanishes on
that factor and on no other. -/
theorem exposesFactors_cyclotomic {K : Type} [Field K] [Finite K] {r : ℕ} [Fact r.Prime] [NeZero (r : K)] {t : K}
    {l : List K[X]} (inj : Set.InjOn (eval t) (cyclotomicFactors K r))
    (keys : IsFactorization (vanishing ((cyclotomicFactors K r).image (eval t))) l) :
    ExposesFactors (fun _ => l.map fun f => f.comp (factorName r t)) (cyclotomic r K) := fun g dvd pos reducible => by
  obtain ⟨x, y, hx, hy, differ⟩ := exists_roots_minpoly_ne dvd pos reducible
  have primitive {z : AlgebraicClosure K} (root : aeval z g = 0) : IsPrimitiveRoot z r :=
    aeval_cyclotomic_eq_zero.1 (aeval_eq_zero_of_dvd_aeval_eq_zero dvd root)
  have mem {z : AlgebraicClosure K} (root : aeval z g = 0) : minpoly K z ∈ cyclotomicFactors K r :=
    mem_cyclotomicFactors.2 ⟨z, primitive root, rfl⟩
  have zero := eval_vanishing_eq_zero.2 (mem_image_of_mem (eval t) (mem hx))
  rw [← keys.2, eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at zero
  obtain ⟨f, hf, zero⟩ := zero
  have value {z : AlgebraicClosure K} (root : aeval z g = 0) :
      aeval z (f.comp (factorName r t)) = 0 ↔ f.eval ((minpoly K z).eval t) = 0 := by
    rw [aeval_comp, aeval_factorName (primitive root), aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero]
  refine ⟨_, List.mem_map_of_mem hf, fun coprime => ?_, fun dvd => differ (inj (mem hx) (mem hy) ?_)⟩
  · exact (aeval_ne_zero_of_isCoprime coprime x).elim (· hx) (· ((value hx).2 zero))
  · exact (eq_of_irreducible_of_root (keys.1 f hf) zero).symm.trans
      (eq_of_irreducible_of_root (keys.1 f hf) ((value hy).1 (aeval_eq_zero_of_dvd_aeval_eq_zero dvd hy)))

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {r n : α → ℕ}

/-- Over a small prime field, any polynomial can be factored. -/
theorem finds_factorization_of_not_countsTo {f : ∀ a, (K a)[X]} (hK : Effective e K) (hn : PTime e n) (hf : PTime e f)
    (prime : ∀ a, (Nat.card (K a)).Prime) (small : ∀ a, ¬CountsTo (K a) (n a)) (pos : ∀ a, 0 < (f a).natDegree) :
    Finds e fun a => IsFactorization (f a) := by
  have := hK.finite
  have (a : α) := Fintype.ofFinite (K a)
  have roots : FindsRoots e K K fun a => (f a).natDegree :=
    ⟨fun a _ => (List.range (n a + 1)).map fun i : ℕ => (i : K a), by effective, fun a _ c _ _ _ =>
      let ⟨i, le, eq⟩ := exists_cast_eq_of_not_countsTo (prime a) (small a) c
      List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le le), eq⟩⟩
  exact roots.exists_factorization (fun a => ⟨1, 1, .singleton (Fin 1) (K a), by simp⟩) hK hK.card hK.mul.one
    (.const 1) hf pos

variable [∀ a, Fact (r a).Prime]

theorem ptime_cyclotomic (hK : Effective e K) (hr : PTime e r) : PTime e fun a => cyclotomic (r a) (K a) := by
  simp only [cyclotomic_prime]
  effective

/-- The keys of the factors of `Φᵣ` are found. -/
theorem finds_keys {t : ∀ a, K a} (hK : Effective e K) (hr : PTime e r) (ht : PTime e t)
    (hyp : HasNonresiduesBelow e K r) (counts : ∀ a, CountsTo (K a) (r a))
    (names : ImplicitSet e (fun a => cyclotomicFactors (K a) (r a)) fun a => eval (t a)) :
    Finds e fun a => IsFactorization (vanishing ((cyclotomicFactors (K a) (r a)).image (eval (t a)))) := by
  have (a : α) := (counts a).neZero
  obtain ⟨-, σ, hσ, value⟩ := implicitFun_powerRoots (j := fun p : Σ _ : α, ℕ => if r p.1 ∣ p.2 then 1 else p.2)
    (hK.pull _ ptree_ext) hr.weaken (fun p => counts p.1) (by polytime)
    (fun p => by split_ifs with h; exacts [Nat.Prime.not_dvd_one Fact.out, h]) ht.weaken names.weaken
  refine finds_factorization_of_transitive (fun a j => σ ⟨a, j⟩) hK hyp hr (ptime_vanishing_image hK names.polynomial)
    hσ (fun a => cyclotomicFactors_nonempty.image _) (fun a i pos le => ?_) fun a => ?_
  · have lt := (le.trans card_image_le).trans_lt card_cyclotomicFactors_lt
    exact ⟨counts a i pos lt.le, lt⟩
  · refine forall_mem_image.2 fun f hf => forall_mem_image.2 fun g hg => ?_
    obtain ⟨j, lt, coprime, rfl, maps, inj⟩ := exists_powerRoots_eq hf hg
    replace value := value ⟨a, j⟩
    simp only [ite_eq_right coprime] at value
    rw [coe_image]
    exact ⟨j, lt, value f hf, .image_of_comp (((names.injOn a).comp inj maps).congr fun f hf => (value f hf).symm)⟩

/-- **With nonresidues for the primes below `r`, the polynomial `Φᵣ` is factored.** -/
theorem finds_factorization_cyclotomic (hK : Effective e K) (hr : PTime e r) (prime : ∀ a, (Nat.card (K a)).Prime)
    (hyp : HasNonresiduesBelow e K r) : Finds e fun a => IsFactorization (cyclotomic (r a) (K a)) := by
  have cube := hr.powConst 3
  have hK' {c : α → Prop} := hK.pull _ (ptree_sub (c := c))
  have Φ := ptime_cyclotomic hK hr
  refine .of_cases (PDec.countsTo hK cube) ?_ (finds_factorization_of_not_countsTo hK' cube.restrict Φ.restrict
    (fun p => prime p.1) (fun p => p.2) fun p => by simpa [natDegree_cyclotomic] using NeZero.pos (r p.1))
  have counts (p : {a // CountsTo (K a) (r a ^ 3)}) := p.2.mono (Nat.le_self_pow three_ne_zero _)
  obtain ⟨t, ht, names⟩ := exists_factor_names (hK' (c := fun a => CountsTo (K a) (r a ^ 3))) hr.restrict fun p => p.2
  obtain ⟨l, hl, keys⟩ := finds_keys hK' hr.restrict ht (hyp.pull _ ptree_sub) counts names
  have name := ptime_factorName hK' hr.restrict counts ht
  obtain ⟨factors, time, correct⟩ := exists_factorization_of_candidates hK' Φ.restrict
    (fun p _ => (l p).map fun f => f.comp (factorName (r p.1) (t p)))
    (hl.map (f := fun p f => f.comp (factorName (r p.1) (t p)))
      (PTime.compPolynomial (hK'.pull _ ptree_ext) .var name.weaken)).weaken
  refine ⟨factors, time, fun p => correct p ?_ (by simpa [natDegree_cyclotomic] using NeZero.pos (r p.1))⟩
  have := hK.finite p.1
  have := (counts p).neZero
  exact exposesFactors_cyclotomic (names.injOn p) (keys p)

end PolynomialFactoring
