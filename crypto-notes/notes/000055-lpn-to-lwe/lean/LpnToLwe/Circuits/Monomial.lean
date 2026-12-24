import LpnToLwe.Circuits.Reader
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Binomial

/-!
# Product gates and the monomial reader

The XOR of `t` bits, written as a polynomial over the integers, has the coefficient `± 2 ^ (t - 1)` on the product of
all the bits, and yet its value is 0 or 1. We split it into its `2 ^ (t - 1)` patterns of bits, of which at most one
occurs, and take these as the checks of the product.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {R Y ι B : Type} [CommRing R] {V : Submodule R (Y → R)}

/-- Checks that exclude each other make a gate of order 1. -/
theorem exists_gate_of_exclusive [Fintype ι] {w : Y → Prop} (fail : ι → Y → Prop)
    (checked : ∀ k, (fun y => 𝟙[w y] + 𝟙[fail k y]) ∈ V) (exclusive : ∀ y k k', fail k y → fail k' y → k = k') :
    ∃ g : Gate Y, g.wire = w ∧ g.IsChecked V ∧ g.Fits (Fintype.card ι) 1 := by
  classical
  let number : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  refine ⟨⟨w, Fintype.card ι, fun y => (univ.filter (fail · y)).map number⟩, rfl, fun i hi => ?_, le_rfl,
    fun y => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, number k = i := ⟨(Fintype.equivFin ι).symm ⟨i, hi⟩, by simp [number]⟩
    simpa only [mem_map', mem_filter, mem_univ, true_and] using checked k
  · exact (card_map _).trans_le (card_le_one.2 fun k hk k' hk' =>
      exclusive y k k' (by simpa using hk) (by simpa using hk'))

section Product
variable {π : Y → Prop} {p : ι → Y → Prop} {s : Finset ι}

/-- Expanding the indicator of a pattern with ones on `u` and zeros on `z` gives proper subproducts, and the whole
product with the sign `(-1) ^ #z` if the pattern involves all the bits. -/
theorem pattern_sub_product_mem (sub : ∀ u ⊂ s, (fun y => 𝟙[π y ∧ ∀ r ∈ u, p r y]) ∈ V) {u z : Finset ι} (hu : u ⊆ s)
    (hz : z ⊆ s) (disjoint : Disjoint u z) :
    (fun y => 𝟙[π y ∧ (∀ r ∈ u, p r y) ∧ ∀ r ∈ z, ¬p r y] - 𝟙[#u + #z = #s] * (-1) ^ #z * 𝟙[π y ∧ ∀ r ∈ s, p r y]) ∈
      V := by
  classical
  induction z using Finset.induction_on generalizing u with
  | empty =>
    by_cases all : u = s
    · simpa [all, Pi.zero_def] using V.zero_mem
    · have proper : u ⊂ s := hu.lt_of_ne all
      simpa [(card_lt_card proper).ne] using sub u proper
  | insert a z ha ih =>
    rw [insert_subset_iff] at hz
    rw [disjoint_insert_right] at disjoint
    convert sub_mem (ih hu hz.2 disjoint.2)
      (ih (insert_subset hz.1 hu) hz.2 (disjoint_insert_left.2 ⟨ha, disjoint.2⟩)) using 1
    funext y
    simp only [Pi.sub_apply, card_insert_of_notMem ha, card_insert_of_notMem disjoint.1, forall_mem_insert,
      add_right_comm #u 1, ← add_assoc]
    have short : #u + #z ≠ #s := by
      have := card_le_card (insert_subset hz.1 (union_subset hu hz.2))
      rw [card_insert_of_notMem (by simp [ha, disjoint.1]), card_union_of_disjoint disjoint.2] at this
      omega
    by_cases hp : p a y <;> simp [hp, short, pow_succ]

/-- **Lemma 8.4.** A product of `t` bits, times a condition `π`, that comes after all its proper subproducts is a gate
of order 1 with `2 ^ (t - 1)` checks. -/
theorem exists_productGate (nonempty : s.Nonempty) (sub : ∀ u ⊂ s, (fun y => 𝟙[π y ∧ ∀ r ∈ u, p r y]) ∈ V) :
    ∃ g : Gate Y, g.wire = (fun y => π y ∧ ∀ r ∈ s, p r y) ∧ g.IsChecked V ∧ g.Fits (2 ^ (#s - 1)) 1 := by
  classical
  have half : Fintype.card (s.powerset.filter fun z => Odd #z) = 2 ^ (#s - 1) := by
    obtain ⟨a, ha⟩ := nonempty
    rw [Fintype.card_coe, card_filter, ← card_erase_of_mem ha, ← card_powerset, card_eq_sum_ones]
    conv_lhs => rw [← insert_erase ha, sum_powerset_insert (notMem_erase a s), ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    simp only [card_insert_of_notMem fun h => notMem_erase a s (mem_powerset.1 hz h), Nat.odd_iff]
    split_ifs <;> omega
  rw [← half]
  -- There is one check for each pattern with an odd number of zeros.
  refine exists_gate_of_exclusive (fun z y => π y ∧ (∀ r ∈ s \ z.1, p r y) ∧ ∀ r ∈ z.1, ¬p r y) (fun ⟨z, hz⟩ => ?_) ?_
  · rw [mem_filter, mem_powerset] at hz
    convert pattern_sub_product_mem sub sdiff_subset hz.1 sdiff_disjoint using 2
    simp only [card_sdiff_add_card_eq_card hz.1, hz.2.neg_one_pow, ind_true]
    ring
  · rintro y ⟨z, hz⟩ ⟨z', hz'⟩ ⟨-, ones, zeros⟩ ⟨-, ones', zeros'⟩
    have sub := mem_powerset.1 (mem_filter.1 hz).1
    have sub' := mem_powerset.1 (mem_filter.1 hz').1
    ext r
    exact ⟨fun h => by_contra fun h' => zeros r h (ones' r (mem_sdiff.2 ⟨sub h, h'⟩)),
      fun h' => by_contra fun h => zeros' r h' (ones r (mem_sdiff.2 ⟨sub' h', h⟩))⟩

/-- Appending a product gate, at the price of a gate with its number of checks. -/
theorem Pricing.Builds.product {P : Pricing Y} {n : ℕ} (price : ∀ g : Gate Y, g.Fits (2 ^ (#s - 1)) 1 → P.Costs [g] n)
    (nonempty : s.Nonempty) (sub : ∀ u ⊂ s, (fun y => 𝟙[π y ∧ ∀ r ∈ u, p r y]) ∈ V) :
    P.Builds V n fun V' => (fun y => 𝟙[π y ∧ ∀ r ∈ s, p r y]) ∈ V' := by
  obtain ⟨g, wire, checked, fits⟩ := exists_productGate nonempty sub
  refine ⟨[g], n, le_rfl, ⟨by rwa [withPublic_empty], trivial⟩, price g fits, fun V' le => le ?_⟩
  simpa only [wire] using wire_mem_extend (V := V) (List.mem_singleton_self g)

end Product

/-! ## The monomial reader -/

/-- The product of the bits in `s`. -/
def monomial (s : Finset B) (y : B → F2) : Prop := ∀ r ∈ s, y r = 1

/-- The number of multilinear monomials of degree at most `t` in `n` variables. -/
def monomialCount (n t : ℕ) : ℕ := ∑ i ∈ range (t + 1), n.choose i

theorem card_monomials [Fintype B] (t : ℕ) :
    Fintype.card {s : Finset B // #s < t} = ∑ i ∈ range t, (Fintype.card B).choose i := by
  classical
  rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := card) (t := range t) fun s hs => by simpa using hs]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext s
  have := mem_range.1 hi
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  omega

theorem card_monomials_le [Fintype B] (t : ℕ) :
    Fintype.card {s : Finset B // #s < t} ≤ monomialCount (Fintype.card B) t := by
  rw [card_monomials, monomialCount, sum_range_succ]
  exact Nat.le_add_right _ _

theorem monomialCount_le_pow (n t : ℕ) : monomialCount n t ≤ (n + 1) ^ t := Nat.sum_choose_le_add_one_pow n t

/-- The bound `(3 n / t) ^ t`. -/
theorem monomialCount_le {n t x : ℕ} (hx : 1 ≤ x) (hn : n ≤ t * x) : monomialCount n t ≤ (3 * x) ^ t := by
  obtain rfl | pos := t.eq_zero_or_pos
  · simp [monomialCount]
  suffices ∑ i ∈ range (t + 1), (n.choose i : ℝ) ≤ (3 * x) ^ t by exact_mod_cast this
  calc _ ≤ ∑ i ∈ range (t + 1), ((t * x).choose i : ℝ) := by gcongr
    _ ≤ _ := Nat.sum_choose_le_exp_mul_div_pow (Nat.le_mul_of_pos_right t hx)
    _ = (Real.exp 1 * x) ^ t := by push_cast; field_simp
    _ ≤ _ := by grw [Real.exp_one_lt_three]

variable (R B) in
/-- **Example 8.8.** The monomial reader of arity `t`. Its input wires are the monomials of degree less than `t`, and
its gates are those of degree `t`. -/
theorem exists_monomialReader [Fintype B] [DecidableEq B] {t : ℕ} (ht : 0 < t) :
    ∃ ρ : Reader R B, (∀ i, ∃ s, #s < t ∧ ρ.input i = monomial s) ∧ ρ.Fits (2 ^ (t - 1)) 1 ∧
      ρ.size ≤ monomialCount (Fintype.card B) t := by
  let input (s : {s : Finset B // #s < t}) := monomial s.1
  have low (s : Finset B) (hs : #s < t) : (fun y => 𝟙[monomial s y]) ∈ forms R (Set.range input) :=
    mem_forms ⟨⟨s, hs⟩, rfl⟩
  choose gate wire checked fits using fun s : {s : Finset B // #s = t} =>
    exists_productGate (V := forms R (Set.range input)) (π := fun _ => True) (p := fun r y => y r = 1) (s := s.1)
      (card_pos.1 (s.2.symm ▸ ht)) fun u hu => by simpa [monomial] using low u ((card_lt_card hu).trans_eq s.2)
  refine ⟨{ Input := _, input, gates := univ.toList.map gate, isCircuit := ?_, constant := ?_, products := ?_,
            writing := ?_ }, fun s => ⟨s, s.2, rfl⟩, List.forall_mem_map.2 fun s _ => ?_, ?_⟩
  · exact isCircuit_of_isChecked (List.forall_mem_map.2 fun s _ => by rw [withPublic_empty]; exact checked s)
  · simpa [monomial] using low ∅ ht
  · intro s r
    suffices (fun y => 𝟙[monomial (insert r s.1) y]) ∈ extend (forms R (Set.range input)) (univ.toList.map gate) by
      simpa only [monomial, forall_mem_insert, input] using this
    rcases ((card_insert_le r s.1).trans (Nat.succ_le_of_lt s.2)).lt_or_eq with lt | eq
    · exact le_extend (low _ lt)
    · simpa only [wire, true_and, monomial] using wire_mem_extend (V := forms R (Set.range input))
        (List.mem_map_of_mem (f := gate) (mem_toList.2 (mem_univ ⟨_, eq⟩)))
  · refine fun s r β β' =>
      ⟨_, Submodule.smul_mem _ 𝟙[r ∈ s.1 → β' = 1] (low (s.1.erase r) (card_erase_le.trans_lt s.2)),
        fun y _ => (ind_and _ _).symm.trans (congrArg ind ?_)⟩
    simp only [input, monomial, mem_erase, Function.update_apply]
    grind
  · simpa only [s.2] using fits s
  · simp only [Reader.size, card_monomials, List.length_map, length_toList, card_univ, Fintype.card_finset_len,
      monomialCount, sum_range_succ, le_refl]

end LpnToLwe
