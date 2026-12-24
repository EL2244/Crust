import ReversibleCircuits.Ring.Moves
/-!
# No bias lasts for ever (Lemma 2.4)

The moves generate every even permutation. Commutators lead from the moves to all CNOT gates, from these and a bit of `y₂³`
to a Toffoli gate, from Toffoli gates to maps that move only four strings, and from these to 3-cycles.

The paper twice conjugates by general affine maps, which we do without. We take a second commutator to reach one Toffoli gate,
and permute the wires to get the others. And we make the paper's 3-cycle at every string, so that any two strings that differ in
one bit lie on a 3-cycle. That is enough, because such steps connect all the strings.
-/
namespace ReversibleCircuits
open Equiv Function Finset
open scoped commutatorElement

variable {n m : ℕ} {K : Subgroup (Perm (Str n))}

theorem exists_wire_outside {S : Finset (Fin n)} (L : List (Fin n)) (h : L.length < #S) : ∃ v ∈ S, v ∉ L := by
  simpa using exists_mem_notMem_of_card_lt_card (L.toFinset_card_le.trans_lt h)

/-- `K` contains every NOT and CNOT gate. -/
structure HasAffineGates (K : Subgroup (Perm (Str n))) : Prop where
  not : ∀ u, CanAdd K u fun _ => 1
  cnot : ∀ u v, v ≠ u → CanAdd K u (· v)

/-- `K` contains every NOT, CNOT and Toffoli gate. -/
structure HasToffoliGates (K : Subgroup (Perm (Str n))) : Prop extends HasAffineGates K where
  toffoli : ∀ w : Triple n, CanAdd K (w 0) fun x => x (w 1) * x (w 2)

/-! ## From one quadratic function to all Toffoli gates -/

/-- Three CNOT gates swap two wires, so `K` can permute the wires at will. -/
theorem HasAffineGates.relabel_mem (h : HasAffineGates K) (τ : Perm (Fin n)) : relabel τ ∈ K := by
  induction τ using Perm.swap_induction_on with
  | one => exact K.one_mem
  | swap_mul τ u v ne ih =>
    obtain ⟨π, mem, hπ⟩ := h.cnot u v ne.symm
    obtain ⟨σ, mem', hσ⟩ := h.cnot v u ne
    have : relabel (Equiv.swap u v) = π * σ * π := by
      ext x k
      simp only [relabel_apply, symm_swap, comp_apply, swap_apply_def, Perm.mul_apply, hπ, hσ, Pi.add_apply, Pi.single_apply,
        ne, ne.symm, ite_true, ite_false]
      split_ifs with hu hv hv
      · exact absurd (hu.symm.trans hv) ne
      · rw [hu]; generalize x u = a, x v = b; revert a b; decide
      · rw [hv]; generalize x u = a, x v = b; revert a b; decide
      · simp
    rw [map_mul, this]
    exact K.mul_mem (K.mul_mem (K.mul_mem mem mem') mem) ih

/-- If `K` can add a quadratic function `q` in which the product of the bits `j` and `l` occurs, then it has a Toffoli gate:
commutators with `xⱼ ↦ xⱼ + xᵥ` and `xₗ ↦ xₗ + xᵥ'` turn `q` into `xᵥ xᵥ'`. -/
theorem HasAffineGates.hasToffoliGates (h : HasAffineGates K) (hn : 4 ≤ n) {u j l : Fin n} {q : Str n → ZMod 2}
    (can : CanAdd K u q)
    (product : ∀ x a b, q x + q (x + Pi.single j a) + (q (x + Pi.single l b) + q (x + Pi.single l b + Pi.single j a)) = a * b) :
    HasToffoliGates K := by
  obtain ⟨v, -, hv⟩ := exists_wire_outside (S := univ) [u, j, l] (by simp; omega)
  obtain ⟨v', -, hv'⟩ := exists_wire_outside (S := univ) [u, l, v] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv hv'
  have once := can.add (can.subst (h.cnot j v hv.2.1) (ignores_bit hv.1))
  have twice : CanAdd K u fun x => x v * x v' :=
    (once.add (once.subst (h.cnot l v' hv'.2.1) (ignores_bit hv'.1))).congr fun x => by
      simpa [hv.2.2] using product x (x v) (x v')
  -- Relabelling the wires takes this Toffoli gate to any other.
  refine ⟨h, fun w => ?_⟩
  obtain ⟨τ, hτ⟩ := Perm.exists_extending_pair _ w (triple (Ne.symm hv.1) (Ne.symm hv'.1) (Ne.symm hv'.2.2)).injective w.injective
  obtain ⟨π, mem, hπ⟩ := twice
  refine ⟨_, K.mul_mem (K.mul_mem (h.relabel_mem τ) mem) (K.inv_mem (h.relabel_mem τ)), fun x => funext fun k => ?_⟩
  rw [conj_relabel_apply, hπ, ← show τ u = w 0 from hτ 0, ← show τ v = w 1 from hτ 1, ← show τ v' = w 2 from hτ 2]
  simp [Pi.single_apply, symm_apply_eq]

/-! ## From Toffoli gates to 3-cycles -/

/-- With one spare wire `v`, we can add to `u` the indicator of any subcube, lengthening the product one bit at a time. -/
theorem HasToffoliGates.subcube (h : HasToffoliGates K) (p : Str n) {S : Finset (Fin n)} {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S)
    (ne : u ≠ v) : CanAdd K u fun x => if ∀ a ∈ S, x a = p a then 1 else 0 := by
  induction S using Finset.induction_on generalizing u v with
  | empty => simpa using h.not u
  | insert a S _ ih =>
    rw [mem_insert, not_or] at hu hv
    have literal : CanAdd K u fun x => (x a + p a + 1) * x v :=
      ((h.toffoli (triple hu.1 ne (Ne.symm hv.1))).add ((h.cnot u v ne.symm).mul_const (p a + 1))).congr fun x => by
        change x a * x v + _ = _
        ring
    refine (literal.commutator (ih hv.2 hu.2 ne.symm) (fun x y same => ?_) fun x y same => ?_).congr fun x => ?_
    · simp only [same a (Ne.symm hv.1)]
    · exact if_congr (forall₂_congr fun b hb => by rw [same b (ne_of_mem_of_not_mem hb hu.2)]) rfl rfl
    · simp only [forall_mem_insert, (by decide : ∀ b c : ZMod 2, b + c + 1 = if b = c then 1 else 0), ite_and, ite_mul,
        one_mul, zero_mul]

/-- So we can flip the wire `u` on just the four strings of the plane through `p` in the directions `u` and `v`. -/
theorem HasToffoliGates.plane (h : HasToffoliGates K) (p : Str n) {u v : Fin n} (ne : u ≠ v) :
    ∃ π ∈ K, π p = p + Pi.single u 1 ∧ ∀ x, π x ≠ x ↔ ∀ a, a ≠ u → a ≠ v → x a = p a := by
  obtain ⟨π, mem, hπ⟩ := h.subcube p (S := {u, v}ᶜ) (by simp) (by simp) ne
  exact ⟨π, mem, by simp [hπ], fun x => by simp [hπ]⟩

/-- Two such planes can meet in just `p`, and then the commutator is a 3-cycle through `p` and its neighbour. -/
theorem HasToffoliGates.threeCycle (h : HasToffoliGates K) (hn : 4 ≤ n) (p : Str n) (u : Fin n) :
    ∃ σ ∈ K, σ.IsThreeCycle ∧ σ p = p + Pi.single u 1 := by
  obtain ⟨v, -, hv⟩ := exists_wire_outside (S := univ) [u] (by simp; omega)
  obtain ⟨u', -, hu'⟩ := exists_wire_outside (S := univ) [u, v] (by simp; omega)
  obtain ⟨v', -, hv'⟩ := exists_wire_outside (S := univ) [u, v, u'] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv hu' hv'
  obtain ⟨π, mem, flips, moves⟩ := h.plane p (Ne.symm hv)
  obtain ⟨π', mem', -, moves'⟩ := h.plane p (Ne.symm hv'.2.2)
  have meet (x) : π x ≠ x ∧ π' x ≠ x ↔ x = p := by
    rw [moves, moves', funext_iff]
    exact ⟨fun ⟨h, h'⟩ a => by have := h a; have := h' a; grind, fun h => ⟨fun a _ _ => h a, fun a _ _ => h a⟩⟩
  refine ⟨⁅π, π'⁆, K.mul_mem (K.mul_mem (K.mul_mem mem mem') (K.inv_mem mem)) (K.inv_mem mem'),
    Perm.isThreeCycle_commutatorElement (a := p) (by ext x; simpa [Perm.support] using meet x), ?_⟩
  obtain ⟨b, rfl⟩ := π'.surjective p
  have moved : π' b ≠ b := fun e => ((meet _).2 rfl).2 (congrArg π' e)
  have stays : π.symm b = b := π.symm_apply_eq.2 (not_not.1 fun ne => moved ((meet b).1 ⟨Ne.symm ne, moved⟩).symm)
  change π (π' (π.symm (π'.symm (π' b)))) = _
  rw [symm_apply_apply, stays, flips]

/-- NOT, CNOT and Toffoli gates generate every even permutation. -/
theorem HasToffoliGates.alternatingGroup_le (h : HasToffoliGates K) (hn : 4 ≤ n) : alternatingGroup (Str n) ≤ K := by
  let Linked (d : Str n) := ∀ p, Relation.ReflTransGen (Perm.ThreeCycleLinked K) p (p + d)
  have zero : Linked 0 := fun p => by rw [add_zero]
  have edge (u c) : Linked (Pi.single u c) := by
    rcases bit_cases c with rfl | rfl
    · simpa using zero
    intro p
    obtain ⟨σ, mem, three, hσ⟩ := h.threeCycle hn p u
    have moved : σ p ≠ p := by simp [hσ]
    exact .single (.inr ⟨σ, mem, three, moved, hσ ▸ σ.injective.ne moved⟩)
  refine Perm.alternatingGroup_le_of_threeCycle_connected fun p q => ?_
  have := sum_induction (s := univ) (fun u => Pi.single u ((q - p) u)) Linked
    (fun d e hd he p => add_assoc p d e ▸ (hd p).trans (he _)) zero (fun u _ => edge u _) p
  rwa [univ_sum_single, add_sub_cancel] at this

/-! ## The ring -/

namespace WireRing
variable (R : WireRing n m)

/-- The group that the moves generate. -/
noncomputable def generated : Subgroup (Perm (Str n)) := ⨆ i, (R.move i).group

theorem canAdd_term {i : ZMod m} {u : Fin n} {φ : Str n → ZMod 2} (hu : u ∈ R.block i) (hφ : R.IsTerm (i + 1) φ) :
    CanAdd R.generated u φ :=
  ((R.move i).canAdd hu (R.mem_terms.2 hφ)).mono (le_iSup (fun i => (R.move i).group) i)

/-- Going around the ring, we can add any bit to any other. -/
theorem hasAffineGates [NeZero m] : HasAffineGates R.generated := by
  refine ⟨fun u => (R.partition u).exists.elim fun i hu => R.canAdd_term hu (.one _), fun u => ?_⟩
  obtain ⟨i, hu, -⟩ := R.partition u
  have reach (k : ℕ) : ∀ v ∈ R.block (i + 1 + k), v ≠ u → CanAdd R.generated u (· v) := by
    induction k with
    | zero => exact fun v hv _ => R.canAdd_term hu (.bit ⟨v, by simpa using hv⟩)
    | succ k ih =>
      intro v hv ne
      obtain ⟨between, mem, outside⟩ := exists_wire_outside [u] ((R.four_le (i + 1 + k)).trans_lt' (by simp))
      exact (ih between mem (by simpa using outside)).trans
        (R.canAdd_term mem (.bit ⟨v, by simpa [add_assoc] using hv⟩)) (ignores_bit ne)
  intro v
  obtain ⟨j, hv, -⟩ := R.partition v
  exact reach (j - (i + 1)).val v (by simpa using hv)

/-- The element of `𝔽₆₄` that the wire `v` of the block `y₂` stands for. -/
noncomputable def basis (v : R.block 2) : F64 := R.field (Pi.single v 1)

theorem field_add_single (x : Str n) (v : R.block 2) (a : ZMod 2) :
    R.field ((R.block 2).restrict (x + Pi.single v.1 a)) = R.field ((R.block 2).restrict x) + a • R.basis v := by
  rw [basis, ← map_smul, ← map_add]
  exact congrArg _ (funext fun k => by simp [Pi.single_apply])

/-- The cube is not affine: the product of any two of the bits of `y₂` occurs in some bit of `y₂³`. -/
theorem exists_product_in_cube {j l : R.block 2} (ne : j ≠ l) : ∃ v, ∀ x a b,
    R.cube x v + R.cube (x + Pi.single j.1 a) v +
      (R.cube (x + Pi.single l.1 b) v + R.cube (x + Pi.single l.1 b + Pi.single j.1 a) v) = a * b := by
  have nonzero : R.field.symm (R.basis j * R.basis l * (R.basis j + R.basis l)) ≠ 0 := by
    have : R.basis j + R.basis l ≠ 0 := fun e => by simpa [ne] using congrFun (R.field.injective (CharTwo.add_eq_zero.1 e)) j
    simpa [basis] using this
  obtain ⟨v, hv⟩ := ne_iff.1 nonzero
  refine ⟨v, fun x a b => ?_⟩
  have identity (y α β : F64) : y ^ 3 + (y + α) ^ 3 + ((y + β) ^ 3 + (y + β + α) ^ 3) = α * β * (α + β) := by
    linear_combination (2 * y ^ 3 + 3 * y ^ 2 * (α + β) + 3 * y * (α ^ 2 + α * β + β ^ 2) + (α ^ 2 + β ^ 2) * (α + β)) *
      CharTwo.two_eq_zero (R := F64)
  have linear (y z : F64) : R.field.symm y v + R.field.symm z v = R.field.symm (y + z) v := by simp
  simp only [cube, field_add_single, linear, identity]
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [(bit_cases _).resolve_left hv]

theorem six_le (R : WireRing n m) : 6 ≤ n := by simpa [R.card_block_two] using card_le_univ (R.block 2)

/-- **Lemma 2.4**, the half that matters: the moves generate every even permutation. -/
theorem alternatingGroup_le [NeZero m] : alternatingGroup (Str n) ≤ R.generated := by
  have := R.six_le
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.1 (R.card_block_two ▸ by omega : 1 < #(R.block 2))
  obtain ⟨v, product⟩ := R.exists_product_in_cube (j := ⟨j, hj⟩) (l := ⟨l, hl⟩) (by simpa)
  obtain ⟨u, hu⟩ := card_pos.1 ((R.four_le 1).trans_lt' (by simp))
  have can : CanAdd R.generated u (R.cube · v) := R.canAdd_term hu (by rw [one_add_one_eq_two]; exact .cube v)
  exact (R.hasAffineGates.hasToffoliGates (by omega) can product).alternatingGroup_le (by omega)

end WireRing
end ReversibleCircuits
