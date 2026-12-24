import PolynomialFactoring.Arithmetic.Radicals

/-!
# The permutation rule (Lemma 9.2)

A polynomial that permutes the unknown roots, and moves one of them, splits them. A power of the permutation has a cycle
of prime length `r`. Over a field with the `r`th roots of unity, a Lagrange resolvent along that cycle takes two values
that differ by such a root, and radicals tell them apart. The power, the prime and the resolvent are found by trial.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial
open Function (minimalPeriod)

/-- A point that a permutation moves lies on a cycle of prime length of one of its powers. -/
theorem exists_prime_cycle {β : Type} {σ : β → β} {S : Finset β} {x : β} (perm : Set.BijOn σ S S) (hx : x ∈ S)
    (moved : σ x ≠ x) : ∃ k ≤ S.card, ∃ r ≤ S.card, r.Prime ∧ minimalPeriod σ^[k] x = r := by
  have same : minimalPeriod (perm.mapsTo.restrict σ S S) ⟨x, hx⟩ = minimalPeriod σ x :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, Set.MapsTo.coe_iterate_restrict]
  have pos : 0 < minimalPeriod σ x :=
    same ▸ Function.minimalPeriod_pos_of_mem_periodicPts (perm.bijective.injective.mem_periodicPts _)
  have small : minimalPeriod σ x ≤ S.card := same ▸ Function.minimalPeriod_le_card.trans (by simp)
  obtain ⟨r, prime, k, hk⟩ := Nat.exists_prime_and_dvd (mt Function.minimalPeriod_eq_one_iff_isFixedPt.1 moved)
  rw [hk] at pos small
  have kpos : 0 < k := Nat.pos_of_mul_pos_left pos
  refine ⟨k, (Nat.le_mul_of_pos_left _ prime.pos).trans small, r, (Nat.le_mul_of_pos_right _ kpos).trans small,
    prime, ?_⟩
  rw [Function.minimalPeriod_iterate_eq_div_gcd kpos.ne', hk, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ kpos]

section Resolvent

variable {K L : Type} [Field K] [Field L] {S : Finset K} {σ : K[X]} {x : K}

/-- A polynomial of low degree that agrees on `S` with the `k`th iterate of `σ`. -/
def iterateOn (S : Finset K) (σ : K[X]) (k : ℕ) : K[X] := (fun g => σ.comp g %ₘ vanishing S)^[k] X

theorem eval_iterateOn (maps : Set.MapsTo σ.eval S S) (hx : x ∈ S) (k : ℕ) :
    (iterateOn S σ k).eval x = σ.eval^[k] x := by
  induction k with
  | zero => simp [iterateOn]
  | succ k ih =>
    rw [iterateOn, Function.iterate_succ_apply', eval_modByMonic_vanishing hx, eval_comp, Function.iterate_succ_apply']
    exact congrArg σ.eval ih

/-- Along a cycle, the weighted sum of the `j`th powers is not zero for some `j`, because a polynomial can vanish on all
of the cycle but its first point. -/
theorem exists_cycle_sum_ne_zero (φ : K →+* L) (ζ : L) {τ : K → K} {r : ℕ} (maps : Set.MapsTo τ S S) (hx : x ∈ S)
    (pos : 0 < r) (cycle : minimalPeriod τ x = r) :
    ∃ j ≤ S.card, ∑ i ∈ Finset.range r, ζ ^ i * φ (τ^[i] x) ^ j ≠ 0 := by
  classical
  by_contra! zero
  have total : ∑ i ∈ Finset.range r, ζ ^ i * φ ((vanishing (S.erase x)).eval (τ^[i] x)) = 0 := by
    simp only [eval_eq_sum_range, map_sum, Finset.mul_sum, map_mul, map_pow, mul_left_comm (ζ ^ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [natDegree_vanishing, Finset.mem_range_succ_iff] at hj
    rw [← Finset.mul_sum, zero j (hj.trans Finset.card_erase_le), mul_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 pos)] at total
  · simp at total
  · intro i hi ne
    have away : τ^[i] x ≠ x := Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod ne (cycle ▸ Finset.mem_range.1 hi)
    rw [eval_vanishing_eq_zero.2 (Finset.mem_erase.2 ⟨away, maps.iterate i hx⟩), map_zero, mul_zero]

/-- The Lagrange resolvent `∑ ζⁱ τⁱ(x)ʲ` of the permutation `τ = σᵏ`. -/
def lagrangeResolvent (φ : K →+* L) (ζ : L) (S : Finset K) (σ : K[X]) (k r j : ℕ) : L[X] :=
  ∑ i ∈ Finset.range r, C (ζ ^ i) * (iterateOn S σ (k * i)).map φ ^ j

/-- One step along the cycle divides the Lagrange resolvent by `ζ`, and for some `j` it is not zero there. -/
theorem exists_isResolvent [DecidableEq L] (φ : K →+* L) {ζ : L} {k r : ℕ} (hζ : IsPrimitiveRoot ζ r) (pos : 0 < r)
    (maps : Set.MapsTo σ.eval S S) (hx : x ∈ S) (cycle : minimalPeriod σ.eval^[k] x = r) :
    ∃ j ≤ S.card, IsResolvent r (lagrangeResolvent φ ζ S σ k r j) (S.image φ) := by
  obtain ⟨j, hj, ne⟩ := exists_cycle_sum_ne_zero φ ζ (maps.iterate k) hx pos cycle
  have value (y) (hy : y ∈ S) : (lagrangeResolvent φ ζ S σ k r j).eval (φ y) =
      ∑ i ∈ Finset.range r, ζ ^ i * φ ((σ.eval^[k])^[i] y) ^ j := by
    simp only [lagrangeResolvent, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_map, eval₂_at_apply,
      eval_iterateOn maps hy, Function.iterate_mul]
  have next : σ.eval^[k] x ∈ S := maps.iterate k hx
  refine ⟨j, hj, _, Finset.mem_image_of_mem φ hx, _, Finset.mem_image_of_mem φ next, ζ, hζ, by rwa [value x hx], ?_⟩
  have shift := (Finset.sum_range_succ (fun i => ζ ^ i * φ ((σ.eval^[k])^[i] x) ^ j) r).symm.trans
    (Finset.sum_range_succ' ..)
  have returns : (σ.eval^[k])^[r] x = x := cycle ▸ Function.iterate_minimalPeriod
  rw [returns, hζ.pow_eq_one, pow_zero, Function.iterate_zero_apply, add_left_inj] at shift
  rw [value x hx, value _ next, shift, Finset.mul_sum]
  simp only [Function.iterate_succ_apply, pow_succ', mul_assoc]

theorem vanishing_image [DecidableEq L] (φ : K →+* L) (S : Finset K) : vanishing (S.image φ) = (vanishing S).map φ := by
  simp [vanishing_eq_prod, Finset.prod_image φ.injective.injOn, Polynomial.map_prod]

end Resolvent

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {S : ∀ a, Finset (K a)}
  {σ : ∀ a, (K a)[X]} {k r n : α → ℕ}

@[effective] protected theorem PTime.iterateOn (hK : Effective e K) (hS : PTime e fun a => vanishing (S a))
    (hσ : PTime e σ) (hk : PTime e k) : PTime e fun a => iterateOn (S a) (σ a) (k a) := by
  have : Modulus e fun a => vanishing (S a) := ⟨hS, fun _ => monic_vanishing _⟩
  refine .iterate_of_invariant (f := fun a g => (σ a).comp g %ₘ vanishing (S a))
    (SmallIf.natDegree_le hK (PTime.natDegree hS).succ.pbound) (fun a i _ => ?_) (by effective) hk (PTime.X hK)
  cases i with
  | zero => simp
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact Nat.le_succ_of_le (natDegree_modByMonic_le _ (monic_vanishing _))

/-- The polynomial `σ` maps `S` to itself, and its `k`th iterate has a cycle of length `r` there. -/
def HasCycle {K : Type} [Field K] (S : Finset K) (σ : K[X]) (k r : ℕ) : Prop :=
  Set.MapsTo σ.eval S S ∧ ∃ x ∈ S, minimalPeriod σ.eval^[k] x = r

/-- A cycle of prime length `r` splits the set over any extension `L` in which we have a primitive `r`th root of unity
and a nonresidue. -/
theorem SplitsWhen.image_of_hasCycle {L : α → Type} [∀ a, Coded (L a)] [∀ a, Field (L a)] [∀ a, DecidableEq (L a)]
    (φ : ∀ a, K a →+* L a) (ζ ν : ∀ a, L a) (hK : Effective e K) (hL : Effective e L)
    (hφ : PTime (ext e K) fun p => φ p.1 p.2) (hζ : PTime e ζ) (hν : PTime e ν) (hS : PTime e fun a => vanishing (S a))
    (hσ : PTime e σ) (hk : PTime e k) (hr : PTime e r) (prime : ∀ a, (r a).Prime)
    (primitive : ∀ a, IsPrimitiveRoot (ζ a) (r a)) (nonresidue : ∀ a x, x ^ r a ≠ ν a) :
    SplitsWhen e (fun a => (S a).image (φ a)) fun a => HasCycle (S a) (σ a) (k a) (r a) := by
  have image : PTime e fun a => vanishing ((S a).image (φ a)) := by
    simp only [vanishing_image]
    exact PTime.mapPolynomial hK hL hφ hS
  let u (a : α) (j : ℕ) := lagrangeResolvent (φ a) (ζ a) (S a) (σ a) (k a) (r a) j
  have hu : PTime (ext e fun _ => ℕ) fun p => u p.1 p.2 := by
    simp only [u]
    effective
  have trial : SplitsWhen (ext e fun _ => ℕ) (fun p => (S p.1).image (φ p.1)) fun p =>
      IsResolvent (r p.1) (u p.1 p.2) ((S p.1).image (φ p.1)) :=
    .isResolvent (ν := fun p => ν p.1) (hL.pull Sigma.fst ptree_ext) image.weaken hu hr.weaken hν.weaken
      (fun p => prime p.1) fun p => nonresidue p.1
  exact (SplitsWhen.search (P := fun a j => IsResolvent (r a) (u a j) ((S a).image (φ a))) trial hL image
    (PTime.card_of_vanishing hS)).mono fun a ⟨maps, x, hx, cycle⟩ =>
      exists_isResolvent (φ a) (primitive a) (prime a).pos maps hx cycle

/-- The rule, once the power `k` and the prime `r` are known. -/
theorem SplitsWhen.hasCycle (hK : Effective e K) (hyp : HasNonresiduesBelow e K n)
    (hS : PTime e fun a => vanishing (S a)) (hσ : PTime e σ) (hk : PTime e k) (hr : PTime e r)
    (prime : ∀ a, (r a).Prime ∧ (r a : K a) ≠ 0 ∧ r a < n a) :
    SplitsWhen e S fun a => HasCycle (S a) (σ a) (k a) (r a) := by
  obtain ⟨h, ζ, ν, hh, hζ, hν, found⟩ : ∃ h ζ ν : ∀ a, (K a)[X], Modulus e h ∧ PTime e ζ ∧ PTime e ν ∧
      ∀ a, IsNonresidue (r a) (h a) (ζ a) (ν a) := by
    obtain ⟨find, time, correct⟩ := hyp
    have time := time.subst (f := find) hr
    have correct (a : α) := correct a _ (prime a).2.2 (prime a).1 (prime a).2.1
    exact ⟨_, _, _, ⟨time.fst, fun a => (correct a).monic⟩, time.snd.fst, time.snd.snd, correct⟩
  have : ∀ a, Fact (Irreducible (h a)) := fun a => ⟨(found a).irreducible⟩
  exact .of_extension hK hh hS <| .image_of_hasCycle (L := fun a => AdjoinRoot (h a)) (fun a => AdjoinRoot.of (h a))
    (fun a => AdjoinRoot.mk (h a) (ζ a)) (fun a => AdjoinRoot.mk (h a) (ν a)) hK (hK.adjoinRoot hh)
    (PTime.adjoinRootOf (hK.pull _ ptree_ext) (hh.pull _ ptree_ext) .var) (PTime.adjoinRootMk hK hh hζ)
    (PTime.adjoinRootMk hK hh hν) hS hσ hk hr (fun a => (prime a).1) (fun a => (found a).primitive)
    fun a => (found a).not_pow

/-- The rule needs nonresidues only for the primes up to the size of the set. -/
theorem SplitsWhen.permutation (hK : Effective e K) (hyp : HasNonresiduesBelow e K n) (hn : PTime e n)
    (hS : PTime e fun a => vanishing (S a)) (hσ : PTime e σ) :
    SplitsWhen e S fun a => (∀ r : ℕ, 0 < r → r ≤ (S a).card → (r : K a) ≠ 0 ∧ r < n a) ∧
      Set.BijOn (σ a).eval (S a) (S a) ∧ ∃ x ∈ S a, (σ a).eval x ≠ x := by
  have card := PTime.card_of_vanishing hS
  let Works (a : α) (k r : ℕ) : Prop := (r.Prime ∧ (r : K a) ≠ 0 ∧ r < n a) ∧ HasCycle (S a) (σ a) k r
  have trial : SplitsWhen (ext (ext e fun _ => ℕ) fun _ => ℕ) (fun p => S p.1.1) fun p => Works p.1.1 p.1.2 p.2 :=
    .of_test (by effective) (by effective) (.hasCycle (by effective)
      (((hyp.pull _ ptree_ext).pull _ ptree_ext).pull _ ptree_sub) hS.weaken.weaken.restrict
      hσ.weaken.weaken.restrict (by effective) (by effective) fun p => p.2)
  refine (SplitsWhen.search (P := fun a k => ∃ r ≤ (S a).card, Works a k r)
    (.search (P := fun (p : Σ _ : α, ℕ) r => Works p.1 p.2 r) trial (by effective) hS.weaken card.weaken)
    hK hS card).mono fun a ⟨usable, perm, x, hx, moved⟩ => ?_
  obtain ⟨k, hk, r, hr, prime, cycle⟩ := exists_prime_cycle perm hx moved
  exact ⟨k, hk, r, hr, ⟨prime, usable r prime.pos hr⟩, perm.mapsTo, x, hx, cycle⟩

/-- **The permutation rule.** A polynomial that permutes a set of unknown roots, and moves one of them, splits the set
in polynomial time. This is Lemma 9.2 for the only implicit sets that are needed here: sets of field elements, fewer
than the characteristic. -/
theorem exists_split_of_permutation (hK : Effective e K) (hyp : HasNonresidues e K)
    (hS : PTime e fun a => vanishing (S a)) (hσ : PTime e σ) :
    ∃ g : ∀ a, (K a)[X], PTime e g ∧ ∀ a, (∀ r : ℕ, 0 < r → r ≤ (S a).card → (r : K a) ≠ 0) →
      Set.BijOn (σ a).eval (S a) (S a) → (∃ x ∈ S a, (σ a).eval x ≠ x) → Separates (g a) (S a) := by
  obtain ⟨find, time, correct⟩ := hyp
  obtain ⟨g, hg, splits⟩ :=
    SplitsWhen.permutation hK ⟨find, time, fun a r _ => correct a r⟩ (PTime.card_of_vanishing hS).succ hS hσ
  exact ⟨g, hg, fun a char perm moves => splits a ⟨fun r pos le => ⟨char r pos le, Nat.lt_succ_of_le le⟩, perm, moves⟩⟩

end PolynomialFactoring
