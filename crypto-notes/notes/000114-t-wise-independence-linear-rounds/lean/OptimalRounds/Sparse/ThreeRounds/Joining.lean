import OptimalRounds.Sparse.ThreeRounds.SetsOfWords

/-!
# Sets with a common word (Lemma 12.6(b))

If two sets of words share one word, their alternating groups generate that of the union. Permute the common word when
the other words of the first set have given values, and likewise for the second set. The commutator permutes it only
when all other words have given values, and so we obtain 3-cycles of single states.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function
open scoped commutatorElement

variable {Pos W : Type} [DecidableEq Pos] [DecidableEq W]

/-- Permute the word `i₀`, but only if the other words in `C` have the same values as in `x`. -/
def controlled (i₀ : Pos) (C : Finset Pos) (x : Pos → W) : Perm W →* Perm (Pos → W) :=
  let gate (g : Perm W) (y : Pos → W) := if ∀ i ∈ C, i ≠ i₀ → y i = x i then update y i₀ (g (y i₀)) else y
  have one (y) : gate 1 y = y := by simp [gate]
  have mul (g h y) : gate (g * h) y = gate g (gate h y) := by
    by_cases hy : ∀ i ∈ C, i ≠ i₀ → y i = x i
    · simp +contextual [gate, hy]
    · simp only [gate, ite_eq_right hy]
  { toFun g := ⟨gate g, gate g⁻¹, fun y => by rw [← mul, inv_mul_cancel, one],
      fun y => by rw [← mul, mul_inv_cancel, one]⟩
    map_one' := Equiv.ext one
    map_mul' g h := Equiv.ext (mul g h) }

section
variable {i₀ : Pos} {C C' : Finset Pos} {x y : Pos → W}

theorem controlled_apply (g : Perm W) (y : Pos → W) :
    controlled i₀ C x g y = update y i₀ (if ∀ i ∈ C, i ≠ i₀ → y i = x i then g (y i₀) else y i₀) := by
  change ite _ _ _ = _
  split_ifs <;> simp

theorem controlled_update (g : Perm W) (y : Pos → W) (w : W) :
    controlled i₀ C x g (update y i₀ w) = update y i₀ (if ∀ i ∈ C, i ≠ i₀ → y i = x i then g w else w) := by
  simp +contextual [controlled_apply]

theorem controlled_mem (mem : i₀ ∈ C) (g : Perm W) : controlled i₀ C x g ∈ supportedOn W C := by
  refine mem_supportedOn (fun y i hi => ?_) fun y y' agree i hi => ?_
  · rw [controlled_apply, update_of_ne (by rintro rfl; exact hi mem)]
  · simp +contextual [controlled_apply, update_apply, agree, mem, hi]

/-- The commutator of two controlled permutations needs both controls. -/
theorem commutator_controlled (g h : Perm W) :
    ⁅controlled i₀ C x g, controlled i₀ C' x h⁆ = controlled i₀ (C ∪ C') x ⁅g, h⁆ := by
  refine Equiv.ext fun y => ?_
  rw [← update_eq_self i₀ y]
  simp only [commutatorElement_def, ← map_inv, Perm.mul_apply, controlled_update, mem_union, or_imp, forall_and]
  congr 1
  split_ifs <;> first | tauto | simp

end

variable [Fintype W] [Nonempty W] {K K' : Finset Pos}

/-- `Alt(K)` takes any tuple that is distinct on `K` to any other with the same words outside `K`. -/
theorem altOn_transitive {ι : Type} [Fintype ι] (few : Fintype.card ι + 2 ≤ Fintype.card W ^ #K) {x y : ι → Pos → W}
    (hx : ∀ j j', (∀ i ∈ K, x j i = x j' i) → j = j') (hy : ∀ j j', (∀ i ∈ K, y j i = y j' i) → j = j')
    (outside : ∀ j, ∀ i ∉ K, x j i = y j i) : ∃ g ∈ altOn W K, ∀ j, g (x j) = y j := by
  let e : K ↪ Pos := Embedding.subtype _
  obtain ⟨g, even, maps⟩ := alternatingGroup.exists_extending_pair (x := fun j => x j ∘ e) (y := fun j => y j ∘ e)
    (by simpa using few) (fun j j' h => hx j j' fun i hi => congrFun h ⟨i, hi⟩)
    fun j j' h => hy j j' fun i hi => congrFun h ⟨i, hi⟩
  refine ⟨onWords e g, ?_, fun j => funext fun i => ?_⟩
  · have : altOn W K = (alternatingGroup (K → W)).map (onWords e) := by
      rw [← altOn_univ, map_altOn]
      exact congrArg _ (by ext; simp [e])
    exact this.ge ⟨g, even, rfl⟩
  · by_cases hi : i ∈ K
    · exact (onWords_inside e g _ ⟨i, hi⟩).trans (congrFun (maps j) ⟨i, hi⟩)
    · rw [onWords_outside e g _ (by simpa [e] using hi), outside j i hi]

omit [Nonempty W] in
/-- Two sets that cover the state and share the word `i₀` generate the 3-cycles of states that differ only there. -/
theorem threeCycle_mem_sup [Fintype Pos] (five : 5 ≤ Fintype.card W) (cover : K ∪ K' = univ) {i₀ : Pos} (mem : i₀ ∈ K)
    (mem' : i₀ ∈ K') (x : Pos → W) {p q r : W} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Perm.threeCycle (update x i₀ p) (update x i₀ q) (update x i₀ r) ∈ altOn W K ⊔ altOn W K' := by
  have one_control {C : Finset Pos} (mem : i₀ ∈ C) : (alternatingGroup W).map (controlled i₀ C x) ≤ altOn W C := by
    have : (⊤ : Subgroup (Perm W)).map (controlled i₀ C x) ≤ supportedOn W C :=
      Subgroup.map_le_iff_le_comap.2 fun g _ => controlled_mem mem g
    rw [← commutator_perm, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono this this
  have both_controls : alternatingGroup W ≤ (altOn W K ⊔ altOn W K').comap (controlled i₀ univ x) := by
    rw [← commutator_alternatingGroup_eq_self (by simpa using five)]
    refine Subgroup.commutator_le.2 fun g hg h hh => ?_
    rw [Subgroup.mem_comap, ← cover, ← commutator_controlled]
    exact Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_sup_left (one_control mem ⟨g, hg, rfl⟩)) (Subgroup.mem_sup_right (one_control mem' ⟨h, hh, rfl⟩)))
  have swaps (p q : W) : controlled i₀ univ x (Equiv.swap p q) = Equiv.swap (update x i₀ p) (update x i₀ q) := by
    ext y i
    simp only [controlled_apply, swap_apply_def, eq_update_iff, mem_univ, ite_apply, update_apply]
    grind
  rw [Perm.threeCycle, ← swaps, ← swaps, ← map_mul]
  exact both_controls (Perm.isThreeCycle_threeCycle hpq hpr hqr).mem_alternatingGroup

/-- **Lemma 12.6(b).** -/
theorem altOn_union_le (five : 5 ≤ Fintype.card W) (meet : ¬Disjoint K K') :
    altOn W (K ∪ K') ≤ altOn W K ⊔ altOn W K' := by
  obtain ⟨ι, _, _, e, I, I', cover, rfl, rfl⟩ := exists_cover K K'
  obtain ⟨i₀, mem, mem'⟩ := not_disjoint_iff.1 (mt (disjoint_map e).2 meet)
  rw [← map_union, ← map_altOn, ← map_altOn, ← map_altOn, ← Subgroup.map_sup, cover, altOn_univ]
  -- Conjugating those 3-cycles by `Alt(C)` links any two states that differ only in `C`.
  have linked {C : Finset ι} (hC : i₀ ∈ C) (le : altOn W C ≤ altOn W I ⊔ altOn W I') (x y : ι → W)
      (outside : ∀ i ∉ C, x i = y i) : Perm.ThreeCycleLinked (altOn W I ⊔ altOn W I') x y := by
    refine or_iff_not_imp_left.2 fun ne => ?_
    obtain ⟨p, q, r, hpq, hpr, hqr⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card W)
    obtain ⟨g, hg, maps⟩ := altOn_transitive (K := C) (x := fun j : Bool => update x i₀ (if j then p else q))
      (y := fun j => if j then x else y)
      (le_trans (by simp; omega) (Nat.le_self_pow (card_ne_zero_of_mem hC) _))
      (fun j j' h => by have := h i₀ hC; simp only [update_self] at this; grind)
      (fun j j' h => by cases j <;> cases j' <;> first | rfl | exact (ne (funext fun i => by grind)).elim)
      (fun j i hi => by rw [update_of_ne (by rintro rfl; exact hi hC)]; cases j <;> simp [outside i hi])
    have inj := g.injective.comp (update_injective x i₀)
    have cycle := mul_mem (mul_mem (le hg) (threeCycle_mem_sup five cover mem mem' x hpq hpr hqr)) (inv_mem (le hg))
    have hx : g (update x i₀ p) = x := maps true
    have hy : g (update x i₀ q) = y := maps false
    have hxr : x ≠ g (update x i₀ r) := fun h => hpr (inj (hx.trans h))
    have hyr : y ≠ g (update x i₀ r) := fun h => hqr (inj (hy.trans h))
    rw [Perm.conj_threeCycle, hx, hy] at cycle
    refine ⟨_, cycle, Perm.isThreeCycle_threeCycle ne hxr hyr, ?_⟩
    simp [Perm.threeCycle_apply ne hxr hyr, Ne.symm ne, hyr.symm]
  refine Subgroup.map_mono (Perm.alternatingGroup_le_of_threeCycle_connected fun x y => ?_)
  refine .head (linked mem le_sup_left x (I.piecewise y x) fun i hi => by simp [hi])
    (.single (linked mem' le_sup_right _ y fun i hi => ?_))
  exact piecewise_eq_of_mem _ _ _ ((mem_union.1 (cover ▸ mem_univ i)).resolve_right hi)

/-- Suppose that a property of sets passes to the union of two sets that meet. Then every set with the property lies in
a component, which swallows all such sets that it meets. -/
theorem exists_component {α : Type} [Fintype α] [DecidableEq α] {P : Finset α → Prop}
    (joins : ∀ A B, P A → P B → ¬Disjoint A B → P (A ∪ B)) {A : Finset α} (hA : P A) :
    ∃ C, A ⊆ C ∧ P C ∧ ∀ B, P B → ¬Disjoint B C → B ⊆ C := by
  obtain ⟨C, sub, hC, maximal⟩ := Finite.exists_le_maximal hA
  exact ⟨C, sub, hC, fun B hB meet => subset_union_left.trans (maximal (joins B C hB hC meet) subset_union_right)⟩

end OptimalRounds.Sparse
