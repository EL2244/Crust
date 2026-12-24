import AESIndependence.Rounds.Mixes
import Shared.Algebra.Groups.Alternating

/-!
# The alternating group of a set of words

`supportedOn W K` is the group of the permutations that read and write only the words in `K`. It is a copy of the
symmetric group on the values of those words. Its commutator subgroup, `altOn W K`, is the paper's `Alt(K)`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open scoped commutatorElement

variable {Pos ι W : Type} [DecidableEq Pos] {K K' : Finset Pos} {g h : Perm (Pos → W)} {x y : Pos → W} {i : Pos}

variable (W) in
/-- The permutations that read and write only the words in `K`. -/
def supportedOn (K : Finset Pos) : Subgroup (Perm (Pos → W)) where
  carrier := {g | ∀ x y, g (K.piecewise x y) = K.piecewise (g x) y}
  one_mem' _ _ := rfl
  mul_mem' {g h} (hg : ∀ _ _, _) (hh : ∀ _ _, _) x y := by simp only [Perm.mul_apply, hg, hh]
  inv_mem' {g} (hg : ∀ _ _, _) x y := g.injective (by simp [hg])

variable (W) in
/-- The even permutations of the joint value of the words in `K`. -/
def altOn (K : Finset Pos) : Subgroup (Perm (Pos → W)) := ⁅supportedOn W K, supportedOn W K⁆

theorem writes_only (hg : g ∈ supportedOn W K) (x : Pos → W) (hi : i ∉ K) : g x i = x i := by
  simpa [piecewise_same, hi] using congrFun (hg x x) i

theorem reads_only (hg : g ∈ supportedOn W K) (agree : ∀ i ∈ K, x i = y i) (hi : i ∈ K) : g x i = g y i := by
  have : K.piecewise x y = y := (K.piecewise_congr agree fun _ _ => rfl).trans (K.piecewise_same y)
  rw [← this, hg x y, piecewise_eq_of_mem _ _ _ hi]

theorem mem_supportedOn (writes : ∀ x, ∀ i ∉ K, g x i = x i)
    (reads : ∀ x y, (∀ i ∈ K, x i = y i) → ∀ i ∈ K, g x i = g y i) : g ∈ supportedOn W K := fun x y => by
  ext i
  by_cases hi : i ∈ K
  · simpa [hi] using reads (K.piecewise x y) x (fun j hj => by simp [hj]) i hi
  · simp [hi, writes]

theorem addKey_mem_supportedOn [AddCommGroup W] {u : Pos → W} : addKey u ∈ supportedOn W K ↔ ∀ i ∉ K, u i = 0 :=
  ⟨fun h i hi => by simpa using writes_only h 0 hi,
    fun h => mem_supportedOn (fun x i hi => by simp [h i hi]) fun x y agree i hi => by simp [agree i hi]⟩

theorem supportedOn_mono (sub : K ⊆ K') : supportedOn W K ≤ supportedOn W K' := fun g hg => by
  refine mem_supportedOn (fun x i hi => writes_only hg x fun h => hi (sub h)) fun x y agree i hi' => ?_
  by_cases hi : i ∈ K
  · exact reads_only hg (fun j hj => agree j (sub hj)) hi
  · rw [writes_only hg x hi, writes_only hg y hi, agree i hi']

theorem altOn_mono (sub : K ⊆ K') : altOn W K ≤ altOn W K' :=
  Subgroup.commutator_mono (supportedOn_mono sub) (supportedOn_mono sub)

theorem altOn_le : altOn W K ≤ supportedOn W K := Subgroup.commutator_le_self _

/-- Permutations of disjoint sets of words commute. -/
theorem commute_of_disjoint (apart : Disjoint K K') (hg : g ∈ supportedOn W K) (hh : h ∈ supportedOn W K') :
    Commute g h := by
  ext x i
  change g (h x) i = h (g x) i
  by_cases hi : i ∈ K
  · rw [writes_only hh (g x) (disjoint_left.1 apart hi)]
    exact reads_only hg (fun j hj => writes_only hh x (disjoint_left.1 apart hj)) hi
  by_cases hi' : i ∈ K'
  · rw [writes_only hg _ hi]
    exact (reads_only hh (fun j hj => writes_only hg x (disjoint_right.1 apart hj)) hi').symm
  · rw [writes_only hg _ hi, writes_only hh _ hi', writes_only hh _ hi', writes_only hg _ hi]

/-! ## A permutation of some words, as a permutation of the state -/

section
omit [DecidableEq Pos]
variable (e : ι ↪ Pos)

@[simp] theorem extend_comp_self (x : Pos → W) : extend e (x ∘ e) x = x := by
  ext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    exact e.injective.extend_apply _ _ j
  · exact extend_apply' _ _ _ hi

@[simp] theorem extend_extend (z z' : ι → W) (x : Pos → W) : extend e z (extend e z' x) = extend e z x := by
  ext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    simp only [e.injective.extend_apply]
  · simp only [extend_apply' _ _ _ hi]

/-- Apply a permutation to the words at the positions `e j`. -/
def onWords : Perm (ι → W) →* Perm (Pos → W) where
  toFun g :=
    { toFun x := extend e (g (x ∘ e)) x
      invFun x := extend e (g.symm (x ∘ e)) x
      left_inv x := by simp [extend_comp e.injective]
      right_inv x := by simp [extend_comp e.injective] }
  map_one' := Equiv.ext fun x => by simp
  map_mul' g h := Equiv.ext fun x => by simp [extend_comp e.injective]

@[simp] theorem onWords_inside (g : Perm (ι → W)) (x : Pos → W) (j : ι) : onWords e g x (e j) = g (x ∘ e) j :=
  e.injective.extend_apply _ _ j

theorem onWords_outside (g : Perm (ι → W)) (x : Pos → W) (hi : ¬∃ j, e j = i) : onWords e g x i = x i :=
  extend_apply' _ _ _ hi

theorem onWords_eq {g' : Perm (ι → W)} (inside : ∀ x j, g x (e j) = g' (x ∘ e) j)
    (outside : ∀ x i, (¬∃ j, e j = i) → g x i = x i) : onWords e g' = g := by
  ext x i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [inside, onWords_inside]
  · rw [outside x i hi, onWords_outside e g' x hi]

end

variable [DecidableEq ι] [Fintype ι] [Fintype W] [Nonempty W]

theorem map_supportedOn (e : ι ↪ Pos) (I : Finset ι) : (supportedOn W I).map (onWords e) = supportedOn W (I.map e) := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, hg, rfl⟩
    refine mem_supportedOn (fun x i hi => ?_) fun x y agree i hi => ?_
    · by_cases inside : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := inside
        rw [onWords_inside, writes_only hg _ (by simpa using hi), comp_apply]
      · exact onWords_outside e g x inside
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      simpa using reads_only (x := x ∘ e) (y := y ∘ e) hg (fun j hj => agree _ (mem_map_of_mem e hj)) hj
  · obtain ⟨x₀⟩ : Nonempty (Pos → W) := inferInstance
    let g' (z : ι → W) : ι → W := g (extend e z x₀) ∘ e
    have restrict (x : Pos → W) : g' (x ∘ e) = g x ∘ e := funext fun j =>
      reads_only (supportedOn_mono (map_subset_map.2 (subset_univ I)) hg) (by simp [e.injective.extend_apply])
        (mem_map_of_mem e (mem_univ j))
    have onto : Surjective g' := fun z => ⟨g.symm (extend e z x₀) ∘ e, by simp [restrict, extend_comp e.injective]⟩
    refine ⟨.ofBijective g' ⟨Finite.injective_iff_surjective.2 onto, onto⟩, mem_supportedOn ?_ ?_, onWords_eq e ?_ ?_⟩
    · exact fun z j hj => (writes_only hg _ (by simpa using hj)).trans (e.injective.extend_apply _ _ j)
    · exact fun z z' agree j hj => reads_only (x := extend e z x₀) (y := extend e z' x₀) hg
        (forall_mem_map.2 (by simpa only [e.injective.extend_apply] using agree)) (mem_map_of_mem e hj)
    · exact fun x j => (congrFun (restrict x) j).symm
    · exact fun x i hi => writes_only hg x fun h => hi ((mem_map.1 h).imp fun _ => And.right)

theorem map_altOn (e : ι ↪ Pos) (I : Finset ι) : (altOn W I).map (onWords e) = altOn W (I.map e) := by
  rw [altOn, Subgroup.map_commutator, map_supportedOn, altOn]

omit [Fintype W] [Nonempty W] in
@[simp] theorem supportedOn_univ : supportedOn W (univ : Finset ι) = ⊤ := top_unique fun g _ x y => by simp

/-- The commutators of a symmetric group generate the alternating group, even on fewer than five points. -/
theorem commutator_perm (α : Type) [Fintype α] [DecidableEq α] : commutator (Perm α) = alternatingGroup α := by
  refine alternatingGroup.commutator_perm_le.antisymm
    (Perm.alternatingGroup_le_of_threeCycle_mem fun p q r hpq hpr hqr => ?_)
  have : Perm.threeCycle p q r = ⁅Equiv.swap p q, Equiv.swap p r⁆ := by
    ext x
    simp only [Perm.threeCycle, commutatorElement_def, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  exact this ▸ Subgroup.commutator_mem_commutator trivial trivial

omit [Nonempty W] in
theorem altOn_univ [DecidableEq W] : altOn W (univ : Finset ι) = alternatingGroup (ι → W) := by
  rw [altOn, supportedOn_univ, ← commutator_def, commutator_perm]

theorem card_supportedOn_le (K : Finset Pos) : Nat.card (supportedOn W K) ≤ (Fintype.card W ^ #K).factorial := by
  classical
  have range : supportedOn W K = (onWords (Embedding.subtype (· ∈ K))).range := by
    rw [MonoidHom.range_eq_map, ← supportedOn_univ, map_supportedOn]
    exact congrArg _ (by ext; simp)
  rw [range]
  refine (Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)).trans ?_
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

/-- To study two sets of words, one may forget all the other words. -/
theorem exists_cover (K K' : Finset Pos) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι ↪ Pos)
    (I I' : Finset ι), I ∪ I' = univ ∧ K = I.map e ∧ K' = I'.map e :=
  ⟨(K ∪ K' : Finset Pos), inferInstance, inferInstance, Embedding.subtype _, K.subtype _, K'.subtype _,
    eq_univ_of_forall fun i => by simpa using mem_union.1 i.2, (subtype_map_of_mem fun _ => mem_union_left _).symm,
    (subtype_map_of_mem fun _ => mem_union_right _).symm⟩

end OptimalRounds.Sparse
