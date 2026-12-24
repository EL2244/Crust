import AdditiveBases.Limits
import AdditiveBases.Consequences.Cycles
import AdditiveBases.Consequences.Orientations
import AdditiveBases.Consequences.Permanents
/-!
# Tests of the definitions

Objects that meet the hypotheses of the statements, and objects that fail their conclusions.
-/
namespace AdditiveBases.Sanity
open Finset MvPolynomial

/-! ## Theorem 1.1 in integers -/

/-- Take `2(q - 1)` integer matrices whose determinants are not divisible by `p`, where `q = p ^ m`. Then every vector of integers
is congruent modulo `q` to the sum of some set of their columns. -/
theorem in_integers {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (M : Fin (2 * (p ^ m - 1)) → Matrix (Fin n) (Fin n) ℤ)
    (coprime : ∀ k, ¬ (p : ℤ) ∣ (M k).det) (w : Fin n → ℤ) :
    ∃ U : Finset (Fin (2 * (p ^ m - 1)) × Fin n), ∀ i, ∑ e ∈ U, M e.1 i e.2 ≡ w i [ZMOD p ^ m] := by
  have unit (k) : IsUnit ((Int.castRingHom (ZMod (p ^ m))).mapMatrix (M k)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, eq_intCast, ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 (coprime k)).pow_left
  choose b columns using fun k => exists_basis_of_isUnit (unit k)
  have basis := union_of_bases _ n (hp.isPrimePow.pow hm) b
  rw [pool_eq_map, isAdditiveBasis_map] at basis
  obtain ⟨U, -, sum⟩ := basis fun i => w i
  refine ⟨U, fun i => ?_⟩
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ (p ^ m)).1 (by simpa [columns] using congrFun sum i)

/-! ## The running example in Z_3^2 -/

def a : Fin 2 → ZMod 3 := ![1, 0]
def b : Fin 2 → ZMod 3 := ![0, 1]
def c : Fin 2 → ZMod 3 := ![1, 1]
def d : Fin 2 → ZMod 3 := ![1, -1]

/-- The two bases `a, b` and `c, d` miss the vector (0, -1), and the three bases `a, d`, `b, d` and `c, d` miss nothing. -/
theorem subset_sums : (¬ ∃ U ≤ ({a, b, c, d} : Multiset _), U.sum = ![0, -1]) ∧ IsAdditiveBasis {a, d, b, d, c, d} := by
  simp only [IsAdditiveBasis, ← Multiset.mem_powerset, ← Multiset.mem_map]
  decide +kernel

/-- The product over `a, b, c` is nonzero, and the factor for `d` makes it zero. -/
theorem product_with_period :
    ∏ i, factor 3 (![a, b, c] i) ≠ 0 ∧ ∏ i, factor 3 (![a, b, c, d] i) = 0 := by
  constructor
  · intro zero
    have := coeff_product (p := 3) (v := ![a, b, c]) (T := univ) 0
    rw [zero] at this
    revert this
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    decide +kernel
  · ext g
    rw [coeff_product]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    revert g
    decide +kernel

/-- The coefficient of x₁²x₂² in Theorem 6.1 is nonzero for `a, b, d, d` and zero for `a, b, c, d`. -/
theorem top_coefficient : (({a, b, d, d} : Multiset _).map linearForm).prod.coeff (allExponents 2 2) ≠ 0 ∧
    (({a, b, c, d} : Multiset _).map linearForm).prod.coeff (allExponents 2 2) = 0 := by
  have rows : multiplicities (![0, 0, 1, 1] : Fin 4 → Fin 2) = allExponents 2 2 := by
    ext i; rw [multiplicities_apply, allExponents_apply]; revert i; decide
  have permanent (v : Fin 4 → Fin 2 → ZMod 3) :
      (({v 0, v 1, v 2, v 3} : Multiset _).map linearForm).prod.coeff (allExponents 2 2) =
        (Matrix.of fun i j => v j ((![0, 0, 1, 1] : Fin 4 → Fin 2) i)).permanent := by
    rw [permanent_eq_scaledCoeff, rows, scaledCoeff, formProduct, Fin.prod_univ_four]
    simp [mul_assoc, show (2 * 2 : ZMod 3) = 1 from rfl, show (4 : ZMod 3) = 1 from rfl]
  exact ⟨(permanent ![a, b, d, d]).trans_ne (by decide +kernel), (permanent ![a, b, c, d]).trans (by decide +kernel)⟩

/-! ## The counts in Theorems 5.2 and 6.1 -/

theorem outside_zero : outside {0} ({0, c, c, d} : Multiset _) = 3 := by
  simp only [outside, Set.mem_singleton_iff]
  convert (by decide : Multiset.countP (· ≠ 0) {0, c, c, d} = 3)

theorem codim_bot {F : Type*} [Field F] (n : ℕ) : codim (⊥ : Submodule F (Fin n → F)) = n := by
  simpa [codim] using (⊥ : Submodule F (Fin n → F)).finrank_quotient_add_finrank

/-- d(K) is the largest size of a multiset in which only the empty subset has sum zero, which is Davenport's constant less 1. -/
theorem davenport_isGreatest {p : ℕ} [Fact p.Prime] {K : Type*} [AddCommGroup K] [Finite K]
    (hK : IsPGroup p (Multiplicative K)) :
    IsGreatest {m | ∃ B : Multiset K, B.card = m ∧ ∀ U ≤ B, U.sum = 0 → U = 0} (davenport K) := by
  constructor
  · obtain ⟨s, q, ⟨e⟩⟩ := exists_cyclic_decomposition K
    refine ⟨univ.val.map fun x : Σ i, Fin (q i - 1) => e.symm (generator q x.1), by simp [davenport_eq hK e], fun U le sum => ?_⟩
    obtain ⟨U, -, rfl⟩ := exists_subset_of_le le
    rw [eq_empty_of_sum_generator q (U := U) (e.symm.injective (by rw [map_sum, map_zero]; exact sum))]
    rfl
  · rintro _ ⟨B, rfl, free⟩
    refine not_lt.1 fun long => ?_
    have zero := olson hK B long
    obtain ⟨k, v, rfl⟩ := exists_family B
    rw [Multiset.map_map] at zero
    exact product_ne_zero_of_zeroSumFree (p := p) (v := v) (T := univ)
      (fun U hU sum => val_eq_zero.1 (Multiset.map_eq_zero.1 (free _ (Multiset.map_le_map (val_le_iff.2 hU)) sum))) zero

/-! ## Graphs -/

/-- Two vertices joined by `2(p - 1)` parallel edges meet the hypotheses of `Orientations`. -/
theorem parallel_edges {p : ℕ} (hp : p.Prime) (d : Fin 2 → ZMod p) (total : ∑ x, d x = (2 * (p - 1) : ℕ)) :
    ∃ tail : Fin (2 * (p - 1)) → Fin 2, ∀ x, d x = Nat.card {e // tail e = x} := by
  refine (orientations p (Fin 2) _ (fun _ => s(0, 1)) hp (fun i => {i}) (fun i j ne => disjoint_singleton.2 ne)
    (fun i => ?_) d (by simpa using total)).imp fun _ h => h.2
  convert SimpleGraph.connected_top (V := Fin 2)
  ext x y
  simp only [coe_singleton, Set.image_singleton, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, SimpleGraph.top_adj]
  revert x y
  decide

/-- A single edge does not give both of its ends the out-degree 2 modulo 3, although the sum is right. -/
theorem single_edge : ∑ _ : Fin 2, (2 : ZMod 3) = Nat.card (Fin 1) ∧
    ¬ ∃ tail : Fin 1 → Fin 2, ∀ x, (2 : ZMod 3) = Nat.card {e // tail e = x} := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- A pair of opposite arcs is a cycle, and so is a directed triangle whose pairs of opposite arcs have nonzero sums. -/
theorem short_cycles : HasZeroSumCycle (fun x _ : Fin 2 => (![1, 2] x : ZMod 3)) ∧
    HasZeroSumCycle fun x y : Fin 3 => if y = x + 1 then 0 else (1 : ZMod 2) :=
  ⟨⟨0, id, Function.injective_id, by decide⟩, ⟨1, id, Function.injective_id, by decide⟩⟩

/-- The example of Letzter and Morrison: on `(q - 1)n` vertices, some labeling has no cycle with sum zero. Loops do not count. -/
theorem no_zero_sum_cycle (q n : ℕ) :
    ∃ w : Fin ((q - 1) * n) → Fin ((q - 1) * n) → Fin n → ZMod q, (∀ x, w x x = 0) ∧ ¬ HasZeroSumCycle w := by
  have e : Fin ((q - 1) * n) ≃ Σ _ : Fin n, Fin (q - 1) := Fintype.equivOfCardEq (by simp [mul_comm])
  refine ⟨fun x y => if x = y then 0 else generator (fun _ => q) (e x).1, fun x => ite_eq_left rfl, ?_⟩
  rintro ⟨k, c, distinct, sum⟩
  have moves (i : Fin (k + 2)) : c i ≠ c (i + 1) := distinct.ne (by simp)
  simp only [ite_eq_right (moves _)] at sum
  have empty := eq_empty_of_sum_generator (fun _ => q) (U := univ.map ⟨e ∘ c, e.injective.comp distinct⟩) (by rwa [sum_map])
  exact univ_nonempty.ne_empty (map_eq_empty.1 empty)

/-! ## Other finite fields -/

/-- The field of order `p ^ α` has a basis as in `BasesOverFiniteFields`. -/
theorem galois_field (p : ℕ) [Fact p.Prime] {α : ℕ} (pos : α ≠ 0) :
    Nonempty (Module.Basis (Fin α) (ZMod p) (GaloisField p α)) :=
  ⟨Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p pos)⟩

end AdditiveBases.Sanity
