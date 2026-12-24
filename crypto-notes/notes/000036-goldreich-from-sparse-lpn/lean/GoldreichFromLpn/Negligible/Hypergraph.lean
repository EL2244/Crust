import GoldreichFromLpn.Negligible.Formulas

/-!
# An explicit hypergraph in which small sets have unique neighbours

A random hypergraph fails with an inverse-polynomial probability, so a negligible advantage needs one that is chosen
with more care. Ours has an edge for each point of the plane modulo `p`. The edge consists of the values of ten
polynomials at this point, so there are `p²` edges on `10 p` vertices.

Suppose that every vertex of a set `S` of edges is covered twice. That imposes `5 |S|` linear equations on the
coefficients of the polynomials, while the points have only `2 |S|` coordinates. So the coefficients would depend on too
few parameters.
-/

noncomputable section
namespace GoldreichFromLpn
open Finset Polynomial

variable {F : Type} {p t : ℕ}

/-- The monomials of degree below `t` in each of two variables, at the point `P`. -/
def monomials [CommRing F] (t : ℕ) (P : F × F) (i : Fin t × Fin t) : F := P.1 ^ i.1.val * P.2 ^ i.2.val

/-- Some polynomial vanishes on a small set, and not at a given further point. -/
theorem exists_interpolant [Field F] {S : Finset (F × F)} (small : #S < t) {P : F × F} (new : P ∉ S) :
    ∃ u, monomials t P ⬝ᵥ u ≠ 0 ∧ ∀ Q ∈ S, monomials t Q ⬝ᵥ u = 0 := by
  classical
  have one (π : F × F → F) : ∃ u : Fin t → F, ∀ x, ∑ i, u i * x ^ i.val = 0 ↔ ∃ Q ∈ S, π Q ≠ π P ∧ x = π Q := by
    let f : F[X] := Lagrange.nodal {Q ∈ S | π Q ≠ π P} π
    have degree : f.natDegree < t := Lagrange.natDegree_nodal.trans_lt ((card_filter_le ..).trans_lt small)
    refine ⟨fun i => f.coeff i, fun x => ?_⟩
    rw [Fin.sum_univ_eq_sum_range fun i => f.coeff i * x ^ i, ← eval_eq_sum_range' degree]
    simp only [f, Lagrange.eval_nodal, prod_eq_zero_iff, sub_eq_zero, mem_filter, and_assoc]
  obtain ⟨u, hu⟩ := one Prod.fst
  obtain ⟨v, hv⟩ := one Prod.snd
  have product (Q : F × F) :
      monomials t Q ⬝ᵥ (fun i => u i.1 * v i.2) = (∑ i, u i * Q.1 ^ i.val) * ∑ i, v i * Q.2 ^ i.val := by
    rw [dotProduct, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [monomials]; ring
  refine ⟨fun i => u i.1 * v i.2, ?_, fun Q mem => ?_⟩ <;> simp only [product, ne_eq, mul_eq_zero, hu, hv]
  · rintro (⟨_, -, ne, eq⟩ | ⟨_, -, ne, eq⟩) <;> exact ne eq.symm
  · have : Q.1 ≠ P.1 ∨ Q.2 ≠ P.2 := not_and_or.1 fun same => new (Prod.ext same.1 same.2 ▸ mem)
    exact this.imp (fun ne => ⟨Q, mem, ne, rfl⟩) fun ne => ⟨Q, mem, ne, rfl⟩

/-- A bound on the degree that Gaussian elimination reaches, for sets of at most `t` points. -/
def eliminationDegree (t : ℕ) : ℕ := 1 + 4 ^ t * (t + t + 2 + t * t) + t * t

/-- If the polynomial with the coefficients `c` takes each of its values on `S` at least twice, then `|S| / 2` of its
coefficients are redundant, given the coordinates of the points. -/
theorem exists_few_parameters [Field F] [DecidableEq F] {A : Finset F} {S : Finset (F × F)} (minus : -1 ∈ A)
    (known : ∀ P ∈ S, P.1 ∈ A ∧ P.2 ∈ A) (small : #S ≤ t) (c : Fin t × Fin t → F)
    (twice : ∀ P ∈ S, ∃ Q ∈ S, monomials t Q ⬝ᵥ c = monomials t P ⬝ᵥ c ∧ Q ≠ P) :
    ∃ Y : Finset F, 2 * #Y + #S ≤ 2 * (t * t) ∧ ∀ i, Expressible (A ∪ Y) (eliminationDegree t) (c i) := by
  -- Choose one point for each value. Each of the other points, which are at least half of all, gives an equation.
  obtain ⟨first, mem, same, constant⟩ : ∃ first : F × F → F × F, (∀ P ∈ S, first P ∈ S) ∧
      (∀ P ∈ S, monomials t (first P) ⬝ᵥ c = monomials t P ⬝ᵥ c) ∧
      ∀ P Q, monomials t Q ⬝ᵥ c = monomials t P ⬝ᵥ c → first Q = first P := by
    choose! pick mem value using fun v (h : ∃ P ∈ S, monomials t P ⬝ᵥ c = v) => h
    exact ⟨fun P => pick (monomials t P ⬝ᵥ c), fun P h => mem _ ⟨P, h, rfl⟩, fun P h => value _ ⟨P, h, rfl⟩,
      fun _ _ => congrArg pick⟩
  have half : #{P ∈ S | first P = P} ≤ #{P ∈ S | ¬first P = P} := by
    refine (card_le_card fun P h => ?_).trans (card_image_le (f := first))
    obtain ⟨Q, memQ, value, ne⟩ := twice P (mem_filter.1 h).1
    have eq := (constant P Q value).trans (mem_filter.1 h).2
    exact mem_image.2 ⟨Q, mem_filter.2 ⟨memQ, fun fixed => ne (fixed.symm.trans eq)⟩, eq⟩
  have total := card_filter_add_card_filter_not (s := S) fun P => first P = P
  have monomial (P) (h : P ∈ S) (i) : Expressible A (t + t) (monomials t P i) :=
    ((Expressible.pow (known P h).1 _).mul (.pow (known P h).2 _)).mono (Nat.add_le_add i.1.2.le i.2.2.le)
  obtain ⟨free, w, count, entries, spans⟩ := exists_expressible_span (L := t + t + 2 + t * t) minus (by simp; omega)
    (fun P => monomials t P - monomials t (first P)) {P ∈ S | ¬first P = P}
    (fun P h i => ((monomial P (mem_filter.1 h).1 i).sub minus (monomial _ (mem P (mem_filter.1 h).1) i)).mono
      (Nat.le_add_right ..))
    fun P h => by
      obtain ⟨memP, other⟩ := mem_filter.1 h
      obtain ⟨u, ne, zero⟩ := exists_interpolant ((card_erase_lt_of_mem memP).trans_le small) (notMem_erase P S)
      have firsts (Q) (memQ : Q ∈ S) : monomials t (first Q) ⬝ᵥ u = 0 :=
        zero _ (mem_erase.2 ⟨fun eq => other (eq ▸ constant Q _ (same Q memQ)), mem Q memQ⟩)
      refine ⟨u, by rwa [sub_dotProduct, firsts P memP, sub_zero], fun Q hQ ne => ?_⟩
      rw [sub_dotProduct, firsts Q (mem_filter.1 hQ).1, zero Q (mem_erase.2 ⟨ne, (mem_filter.1 hQ).1⟩), sub_zero]
  obtain ⟨y, eq⟩ := spans c fun P h => by rw [sub_dotProduct, same P (mem_filter.1 h).1, sub_self]
  rw [Fintype.card_prod, Fintype.card_fin] at count
  refine ⟨free.image y, by have := card_image_le (s := free) (f := y); omega, fun i => ?_⟩
  rw [← eq, Finset.sum_apply]
  refine (Expressible.sum fun i' h => (Expressible.mem (mem_union_right A (mem_image_of_mem y h))).mul
    ((entries i' i).subset subset_union_left)).mono ?_
  unfold eliminationDegree
  gcongr <;> omega

/-- Each coefficient is this power of the one before. -/
def growthRate (t : ℕ) : ℕ := (10 * (t * t) * (eliminationDegree t + 1) + 1) ^ (10 * (t * t)) + 1

/-- The coefficients of the ten polynomials are `2`, `2 ^ E`, `2 ^ E²`, and so on. -/
def coefficient (p t : ℕ) (j : Fin 10) (i : Fin t × Fin t) : ZMod p :=
  2 ^ growthRate t ^ (finProdFinEquiv (j, finProdFinEquiv i)).val

/-- The `j`-th vertex of the edge `P`. -/
def neighbour (t : ℕ) (P : ZMod p × ZMod p) (j : Fin 10) : ZMod p := monomials t P ⬝ᵥ coefficient p t j

/-- **Among any `t` or fewer edges, one has a vertex to itself,** if the prime is large enough. -/
theorem exists_unique_neighbour (prime : p.Prime) (large : 2 ^ growthRate t ^ (10 * (t * t)) ≤ p)
    {S : Finset (ZMod p × ZMod p)} (nonempty : S.Nonempty) (small : #S ≤ t) :
    ∃ j, ∃ P ∈ S, ∀ Q ∈ S, neighbour t Q j = neighbour t P j → Q = P := by
  have : Fact p.Prime := ⟨prime⟩
  by_contra! twice
  obtain ⟨A, minus, known, fewA⟩ : ∃ A : Finset (ZMod p), -1 ∈ A ∧ (∀ P ∈ S, P.1 ∈ A ∧ P.2 ∈ A) ∧ #A ≤ #S + #S + 1 :=
    ⟨insert (-1) (S.image Prod.fst ∪ S.image Prod.snd), mem_insert_self .., fun P h =>
      ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ h)),
        mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))⟩,
      (card_insert_le ..).trans
        (Nat.succ_le_succ ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))⟩
  choose Y few express using fun j => exists_few_parameters minus known small (coefficient p t j) (twice j)
  have many := le_card_of_expressible_powers (A := A ∪ univ.biUnion Y)
      (B := eliminationDegree t) large (Nat.lt_succ_self _) fun i lt => by
    obtain ⟨⟨j, i'⟩, eq⟩ := finProdFinEquiv.surjective (⟨i, lt⟩ : Fin (10 * (t * t)))
    have := (express j (finProdFinEquiv.symm i')).subset
      (union_subset_union_right (subset_biUnion_of_mem Y (mem_univ j)))
    rwa [coefficient, Equiv.apply_symm_apply, eq] at this
  have parameters := (card_union_le A _).trans (Nat.add_le_add fewA (card_biUnion_le (s := univ) (t := Y)))
  have saved := sum_le_sum (s := univ) fun j _ => few j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at saved
  rw [← mul_sum] at saved
  have := card_pos.2 nonempty
  omega

end GoldreichFromLpn
