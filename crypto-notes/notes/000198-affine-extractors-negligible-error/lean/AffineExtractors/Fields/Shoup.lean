import AffineExtractors.Fields.Berlekamp
import Shared.Algebra.Fields.Subfields

/-!
# Shoup's construction of a field of prime degree

The paper cites Shoup for the fact that `𝔽_(2^N)` can be constructed deterministically in time `poly(N)`. It uses this
only for primes `N`, and this file proves that case.

Start with the field of an `N`-th root of unity, and keep adjoining an `N`-th root of the last root, by factoring. The
order of the root grows exponentially, while the degree stays below `N` until it becomes a multiple of `N`. So that
happens within `N` steps. The field that we want is then a subfield, and linear algebra finds it.
-/

noncomputable section

namespace AffineExtractors.Fields

open Complexity Finset Polynomial

/-! ## Roots of unity -/

section
variable {N k : ℕ} {f g : 𝔽₂[X]}

theorem squarefree_cyclotomic_of_odd (odd : Odd N) : Squarefree (cyclotomic N 𝔽₂) :=
  have : NeZero (N : 𝔽₂) := ⟨ZMod.natCast_ne_zero_iff_odd.2 odd⟩
  squarefree_cyclotomic N 𝔽₂

/-- The degree `d` of an element of order `N ^ (k + 1)` divides `N ^ k (N - 1)`, and `N ^ (k + 1)` divides `2 ^ d - 1`.
So unless `N` divides `d`, both `d` and `k` are small. -/
theorem small_of_not_dvd (prime : N.Prime) (odd : Odd N) (irreducible : Irreducible f)
    (dvd : f ∣ cyclotomic (N ^ (k + 1)) 𝔽₂) (h : ¬N ∣ f.natDegree) : k < f.natDegree ∧ f.natDegree < N := by
  have coprime := (Nat.coprime_two_left.2 odd).pow_right (k + 1)
  have order (d) : f.natDegree ∣ d ↔ 2 ^ d ≡ 1 [MOD N ^ (k + 1)] := by
    rw [natDegree_of_dvd_cyclotomic_of_irreducible (p := 2) (f := 1) (ZMod.card 2) coprime dvd irreducible,
      ← orderOf_units, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
    simp
  have two := prime.two_le
  constructor
  · have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow irreducible.natDegree_pos.ne'))
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 ((order _).1 dvd_rfl).symm)
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left two _).trans (le.trans (Nat.sub_le _ _)))
  · have euler := (order _).2 (Nat.ModEq.pow_totient coprime)
    rw [Nat.totient_prime_pow_succ prime] at euler
    have := Nat.le_of_dvd (by omega) (((prime.coprime_iff_not_dvd.2 h).pow_left k).symm.dvd_of_dvd_mul_left euler)
    omega

/-- In the field `𝔽₂[X]/(f)`, the nonconstant elements that `N` squarings fix are those of degree `N`. -/
theorem isFixed_iff_natDegree_minpoly [Fact (Irreducible f)] (prime : N.Prime)
    (integral : IsIntegral 𝔽₂ (AdjoinRoot.mk f g)) :
    IsFixed f N g ↔ (minpoly 𝔽₂ (AdjoinRoot.mk f g)).natDegree = N := by
  have fixed (j) : f ∣ g ^ 2 ^ j - g ↔ (minpoly 𝔽₂ (AdjoinRoot.mk f g)).natDegree ∣ j := by
    rw [← FiniteField.pow_card_pow_eq_self_iff integral, ZMod.card, ← map_pow, AdjoinRoot.mk_eq_mk]
  have constant : (∀ c, ¬f ∣ g - C c) ↔ ¬f ∣ g ^ 2 ^ 1 - g := by
    rw [pow_one, sq, ← mul_sub_one, (Fact.out : Irreducible f).prime.dvd_mul, not_or]
    exact nonconstant_iff
  rw [IsFixed, constant, fixed, fixed, Nat.dvd_prime prime, Nat.dvd_one]
  have := prime.ne_one
  omega

end

/-! ## The algorithm -/

variable {α : Type*} {e : α → Tree} {N : α → ℕ} {f : α → 𝔽₂[X]}

/-- The first stage climbs the tower of roots of unity until the degree is a multiple of `N`. -/
theorem finds_multiple_degree (prime : ∀ a, (N a).Prime) (odd : ∀ a, Odd (N a)) (hN : PTime e N) :
    Finds e fun a (f : 𝔽₂[X]) => Irreducible f ∧ N a ∣ f.natDegree := by
  -- A level of the tower is its height `k` and the minimal polynomial of an element of order `N ^ (k + 1)`.
  let Level (a) (s : ℕ × 𝔽₂[X]) :=
    (Irreducible s.2 ∧ s.2 ∣ cyclotomic (N a ^ (s.1 + 1)) 𝔽₂) ∧ s.1 ≤ N a ∧ s.2.natDegree ≤ N a * N a
  have lifts {a s} (h : Level a s) : expand 𝔽₂ (N a) s.2 ∣ cyclotomic (N a ^ (s.1 + 1 + 1)) 𝔽₂ := by
    rw [pow_succ, ← cyclotomic_expand_eq_cyclotomic (prime a) (dvd_pow_self _ s.1.succ_ne_zero)]
    exact _root_.map_dvd _ h.1.2
  have squarefree {a s} (h : Level a s) := (squarefree_cyclotomic_of_odd (odd a).pow).squarefree_of_dvd (lifts h)
  obtain ⟨ground, hground, ground_spec⟩ := berlekamp (e := e) (f := fun a => cyclotomic (N a) 𝔽₂)
    (fun a => squarefree_cyclotomic_of_odd (odd a)) (fun a => by simpa [natDegree_cyclotomic] using (prime a).pos)
    ((ptime_ofFn (c := fun _ _ => 1) hN (by polytime)).congr fun a => by
      have := Fact.mk (prime a)
      simp only [cyclotomic_prime, ofFn_eq_sum_monomial, sum_range, X_pow_eq_monomial])
  obtain ⟨above, habove, above_spec⟩ := berlekamp (e := ext e fun a => {s // Level a s}) (fun x => squarefree x.2.2)
    (fun x => by simpa [natDegree_expand] using ⟨x.2.2.1.1.natDegree_pos, (prime x.1).pos⟩)
    (ptime_expand (fun x => (prime x.1).pos) hN.weaken (by polytime))
  obtain ⟨top, htop, spec⟩ := finds_by_descent (e := e) (Inv := Level) (Done := fun a s => N a ∣ s.2.natDegree)
    (rank := fun a s => N a - s.1) (start := fun a => (0, ground a)) (next := fun x => (x.2.val.1 + 1, above x))
    (fun a => ⟨by simpa using ground_spec a, Nat.zero_le _,
      ((natDegree_le_of_dvd (ground_spec a).2 (cyclotomic_ne_zero _ _)).trans_eq (natDegree_cyclotomic _ _)).trans
        ((Nat.totient_le _).trans (Nat.le_mul_self _))⟩)
    (fun a s level h => by
      obtain ⟨low, small⟩ := small_of_not_dvd (prime a) (odd a) level.1.1 level.1.2 h
      obtain ⟨irreducible, dvd⟩ := above_spec ⟨a, s, level⟩
      have le := natDegree_le_of_dvd dvd (squarefree level).ne_zero
      rw [natDegree_expand] at le
      exact ⟨⟨⟨irreducible, dvd.trans (lifts level)⟩, low.trans small, le.trans (Nat.mul_le_mul_right _ small.le)⟩,
        Nat.sub_succ_lt_self _ _ (low.trans small)⟩)
    (((SmallIf.le hN.pbound).prod (smallIf_natDegree_le (hN.mulNat hN))).mono fun _ _ => And.right)
  exact ⟨_, htop.snd, fun a => ⟨(spec a).1.1.1, (spec a).2⟩⟩

/-- The second stage finds a generator `g` of the subfield of degree `N`, and then the linear relation among
`1, g, …, g ^ N`, which is its minimal polynomial. -/
theorem finds_subfield (prime : ∀ a, (N a).Prime) (h : ∀ a, Irreducible (f a) ∧ N a ∣ (f a).natDegree) (hN : PTime e N)
    (hf : PTime e f) : Finds e fun a (p : 𝔽₂[X]) => Irreducible p ∧ p.natDegree = N a := by
  have ne (a) := (h a).1.ne_zero
  obtain ⟨g, hg, generates⟩ := finds_fixed (fun a => (h a).1.natDegree_pos) hf hN
  obtain ⟨p, hp, relation⟩ := finds_solution (fun a p => p.comp (g a)) (fun _ _ _ => add_comp) ne hf hN.succ
    (by simpa only [X_pow_comp] using ptime_pow_mod (fun x => ne x.1) hg.weaken (PTime.finVal .var) hf.weaken)
  refine ⟨p, hp, fun a => ?_⟩
  have := Fact.mk (h a).1
  have := AdjoinRoot.finite_of_ne_zero (ne a)
  have integral (x : AdjoinRoot (f a)) : IsIntegral 𝔽₂ x := IsIntegral.of_finite 𝔽₂ x
  have degree : (minpoly 𝔽₂ (AdjoinRoot.mk (f a) (g a))).natDegree = N a := by
    obtain ⟨q, monic, irreducible, degree⟩ := FiniteField.exists_irreducible 𝔽₂ (prime a).ne_zero
    obtain ⟨x, root⟩ := FiniteField.exists_aeval_eq_zero (L := AdjoinRoot (f a)) irreducible
      (degree ▸ (h a).2.trans (AdjoinRoot.finrank_eq_natDegree (ne a)).symm.dvd)
    obtain ⟨y, rfl⟩ := AdjoinRoot.mk_surjective x
    have iff (y) := isFixed_iff_natDegree_minpoly (prime a) (integral (AdjoinRoot.mk _ y))
    exact (iff _).1 (generates a y ((iff y).2 (minpoly.eq_of_irreducible_of_monic irreducible root monic ▸ degree)))
  have vanishes (q : 𝔽₂[X]) : f a ∣ q.comp (g a) ↔ minpoly 𝔽₂ (AdjoinRoot.mk (f a) (g a)) ∣ q := by
    rw [minpoly.dvd_iff, ← AdjoinRoot.aeval_eq, ← aeval_comp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  obtain ⟨nonzero, low, dvd⟩ := relation a _
    ⟨minpoly.ne_zero (integral _), Nat.lt_succ_of_le degree.le, (vanishes _).2 dvd_rfl⟩
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (integral _)) (monic_of_ne_zero nonzero) ((vanishes _).1 dvd)
    (degree ▸ Nat.le_of_lt_succ low)]
  exact ⟨minpoly.irreducible (integral _), degree⟩

/-- **Shoup's theorem for prime degrees.** An irreducible polynomial of degree `N` over `𝔽₂` is found deterministically,
in time polynomial in `N`. -/
theorem shoup (prime : ∀ a, (N a).Prime) (hN : PTime e N) :
    Finds e fun a (f : 𝔽₂[X]) => Irreducible f ∧ f.natDegree = N a := by
  -- For `N = 2` the answer is a constant, and the two stages run idly on `M = 3`.
  obtain ⟨M, hM, spec⟩ : Finds e fun a (M : ℕ) => M.Prime ∧ Odd M ∧ (N a ≠ 2 → M = N a) :=
    ⟨fun a => if N a = 2 then 3 else N a, by polytime, fun a => by
      by_cases two : N a = 2
      · simpa [two] using ⟨Nat.prime_three, 1, rfl⟩
      · simpa [two] using ⟨prime a, (prime a).odd_of_ne_two two⟩⟩
  obtain ⟨large, hlarge, multiple⟩ := finds_multiple_degree (fun a => (spec a).1) (fun a => (spec a).2.1) hM
  obtain ⟨f, hf, found⟩ := finds_subfield (fun a => (spec a).1) multiple hM hlarge
  obtain ⟨quadratic, -, h⟩ := FiniteField.exists_irreducible 𝔽₂ two_ne_zero
  refine ⟨fun a => if N a = 2 then quadratic else f a, by polytime, fun a => ?_⟩
  by_cases two : N a = 2
  · simpa [two] using h
  · simpa [two, (spec a).2.2 two] using found a

end AffineExtractors.Fields
