import TwoRelators.Topology.PresentationComplex.Paths

/-!
# Attaching a disc along a loop

The loop `x₀, …, xₘ = x₀` may repeat vertices and edges, so a cone over it would not be a disc. As in the paper, we put a
collar between the two. It has a new vertex `yᵢ` for each edge `xᵢ xᵢ₊₁`, and the cone over the ring `y₀, …, yₘ = y₀` has a
new vertex `z` as its centre.

The disc kills the loop and has no other effect on the fundamental group: a cocycle extends over it if and only if its
holonomy along the loop is trivial, and every extension of a coboundary is a coboundary.
-/

noncomputable section

namespace TwoRelators.Triangulation

/-- The centre of the disc, a number larger than every vertex of `K`. -/
def centre (K : FiniteComplex) : ℕ := (∑ s ∈ faceFinset K, ∑ v ∈ s, v) + 1

/-- The inner vertices of the collar. -/
def ring (K : FiniteComplex) (γ : List ℕ) (i : ℕ) : ℕ := centre K + 1 + i % γ.length

/-- The three triangles of the disc that belong to the `i`-th edge of the loop. Two are in the collar, one in the cone. -/
def sector (K : FiniteComplex) (γ : List ℕ) (i : ℕ) : Finset (Finset ℕ) :=
  {{ring K γ i, vertex γ i, vertex γ (i + 1)}, {ring K γ i, ring K γ (i + 1), vertex γ (i + 1)},
    {centre K, ring K γ i, ring K γ (i + 1)}}

/-- The complex `K` with a disc attached along `γ`. -/
def attachDisc (K : FiniteComplex) (γ : List ℕ) : FiniteComplex :=
  generatedBy (faceFinset K ∪ (Finset.range γ.length).biUnion (sector K γ))

variable {G : Type} [Group G] {K : FiniteComplex} {γ : List ℕ} {c : ℕ → ℕ → G} {s t : Finset ℕ} {v i : ℕ}

local notation "x" => vertex γ
local notation "y" => ring K γ
local notation "z" => centre K

/-! ## Its faces -/

theorem mem_attachDisc :
    s ∈ (attachDisc K γ).faces ↔ s ∈ K.faces ∨ s.Nonempty ∧ ∃ i < γ.length, ∃ t ∈ sector K γ i, s ⊆ t := by
  simp only [attachDisc, mem_generatedBy, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, mem_faceFinset]
  constructor
  · rintro ⟨ne, t, ht | ⟨i, hi, ht⟩, hs⟩
    exacts [.inl (K.isRelLowerSet_faces.mem_of_le ht hs ne), .inr ⟨ne, i, hi, t, ht, hs⟩]
  · rintro (hs | ⟨ne, i, hi, t, ht, hs⟩)
    exacts [⟨nonempty_of_mem_faces hs, s, .inl hs, subset_rfl⟩, ⟨ne, t, .inr ⟨i, hi, ht⟩, hs⟩]

theorem subset_attachDisc : K.faces ⊆ (attachDisc K γ).faces := fun _ h => mem_attachDisc.2 (.inl h)

variable (K) in
theorem sector_mem (hi : i < γ.length) : {y i, x i, x (i + 1)} ∈ (attachDisc K γ).faces ∧
    {y i, y (i + 1), x (i + 1)} ∈ (attachDisc K γ).faces ∧ {z, y i, y (i + 1)} ∈ (attachDisc K γ).faces := by
  refine ⟨?_, ?_, ?_⟩ <;> exact mem_attachDisc.2 (.inr ⟨by simp, i, hi, _, by simp [sector], subset_rfl⟩)

theorem card_le_of_mem_sector (h : t ∈ sector K γ i) : t.card ≤ 3 := by
  simp only [sector, Finset.mem_insert, Finset.mem_singleton] at h
  obtain rfl | rfl | rfl := h <;> exact Finset.card_le_three

theorem lt_centre (hs : s ∈ K.faces) (hv : v ∈ s) : v < z :=
  Nat.lt_succ_of_le <| (Finset.single_le_sum (f := fun v => v) (by simp) hv).trans <|
    Finset.single_le_sum (f := fun s : Finset ℕ => ∑ v ∈ s, v) (by simp) (mem_faceFinset.2 hs)

theorem ring_length : y γ.length = y 0 := by simp [ring]

/-- The numbers of the five vertices of a sector. -/
theorem sector_vertices (hγ : IsLoop K γ) (hi : i < γ.length) : x i ≠ x (i + 1) ∧ x i < z ∧ x (i + 1) < z ∧
    y i = z + 1 + i ∧ (y (i + 1) = z + 2 + i ∨ 2 ≤ i ∧ y (i + 1) = z + 1) := by
  obtain ⟨ne, edge⟩ := hγ.path i hi
  refine ⟨ne, lt_centre edge (by simp), lt_centre edge (by simp), by rw [ring, Nat.mod_eq_of_lt hi], ?_⟩
  obtain h | h := Nat.lt_or_eq_of_le (show i + 1 ≤ _ from hi)
  · exact .inl (by rw [ring, Nat.mod_eq_of_lt h]; omega)
  · exact .inr ⟨by have := hγ.long; omega, by simp [ring, h]⟩

theorem vertex_cases (hγ : IsLoop K γ) (h : {v} ∈ (attachDisc K γ).faces) :
    {v} ∈ K.faces ∨ v = z ∨ ∃ i < γ.length, y i = v := by
  obtain h | ⟨-, i, hi, t, ht, hv⟩ := mem_attachDisc.1 h
  · exact .inl h
  have old := vertex_mem_faces (v := v) (hγ.path i hi).2
  have new (j : ℕ) : ∃ i < γ.length, y i = y j := ⟨j % γ.length, Nat.mod_lt _ (by omega), by simp [ring]⟩
  simp only [sector, Finset.mem_insert, Finset.mem_singleton, Finset.singleton_subset_iff] at ht hv old
  obtain rfl | rfl | rfl := ht <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    obtain rfl | rfl | rfl := hv <;> simp [old, new]

/-- A labelling of the vertices can be prescribed separately on `K`, on the ring and at the centre. -/
theorem exists_labelling {α : Type} (K : FiniteComplex) (old new : ℕ → α) (middle : α) (h : new γ.length = new 0) :
    ∃ f : ℕ → α, (∀ s ∈ K.faces, ∀ v ∈ s, f v = old v) ∧ (∀ i ≤ γ.length, f (ring K γ i) = new i) ∧
      f (centre K) = middle := by
  refine ⟨fun v => if v < centre K then old v else if v = centre K then middle else new (v - (centre K + 1)),
    fun s hs v hv => ite_eq_left (lt_centre hs hv), fun i hi => ?_, by simp⟩
  refine (ite_eq_right (by unfold ring; omega)).trans ((ite_eq_right (by unfold ring; omega)).trans ?_)
  obtain hi | rfl := hi.lt_or_eq
  · simp [ring, Nat.mod_eq_of_lt hi]
  · simp [ring, h]

/-! ## Dimension, connectedness and Euler characteristic -/

theorem hasDimension_attachDisc (hγ : IsLoop K γ) (h : ∀ s ∈ K.faces, s.card ≤ 3) : (attachDisc K γ).HasDimension 2 := by
  have pos : 0 < γ.length := Nat.zero_lt_of_lt hγ.long
  refine ⟨fun s hs => ?_, _, (sector_mem K pos).1, ?_⟩
  · obtain hs | ⟨-, i, -, t, ht, hs⟩ := mem_attachDisc.1 hs
    exacts [h s hs, (Finset.card_le_card hs).trans (card_le_of_mem_sector ht)]
  · have := sector_vertices hγ pos
    exact Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩

theorem isConnectedTo_attachDisc (h : K.IsConnectedTo 0) (hγ : IsLoop K γ) : (attachDisc K γ).IsConnectedTo 0 := by
  have pos : 0 < γ.length := Nat.zero_lt_of_lt hγ.long
  have old {v : ℕ} (hv : {v} ∈ K.faces) : (attachDisc K γ).Reachable 0 v :=
    Relation.ReflTransGen.mono (fun _ _ h => subset_attachDisc h) _ _ (h.reach v hv)
  have new {i : ℕ} (hi : i < γ.length) : (attachDisc K γ).Reachable 0 (y i) :=
    .tail (old (v := x i) (vertex_mem_faces (hγ.path i hi).2 (by simp)))
      (edge_mem_faces (sector_mem K hi).1 (by simp) (by simp))
  refine ⟨subset_attachDisc h.base, fun v hv => ?_⟩
  obtain hv | rfl | ⟨i, hi, rfl⟩ := vertex_cases hγ hv
  · exact old hv
  · exact .tail (new pos) (edge_mem_faces (sector_mem K pos).2.2 (by simp) (by simp))
  · exact new hi

/-- Each vertex `yᵢ` brings four new edges, to `xᵢ`, `xᵢ₊₁`, `yᵢ₊₁` and `z`. -/
theorem card_edges_attachDisc (hγ : IsLoop K γ) :
    (facesOfCard K 2).card + γ.length * 4 ≤ (facesOfCard (attachDisc K γ) 2).card := by
  let edge (p : Fin γ.length × Fin 4) : Finset ℕ := {y p.1, ![x p.1, x (p.1 + 1), y (p.1 + 1), z] p.2}
  have distinct : Function.Injective edge := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    have := sector_vertices hγ hi
    have := sector_vertices hγ hj
    simp only [edge, ← Finset.coe_inj, Finset.coe_pair, Set.pair_eq_pair_iff] at h
    obtain ⟨first, second⟩ | h := h
    · obtain rfl : i = j := by omega
      fin_cases a <;> fin_cases b <;> simp at second ⊢ <;> omega
    · fin_cases a <;> fin_cases b <;> simp at h <;> omega
  have new (p) : edge p ∈ facesOfCard (attachDisc K γ) 2 \ facesOfCard K 2 := by
    obtain ⟨⟨i, hi⟩, a⟩ := p
    have := sector_vertices hγ hi
    simp only [Finset.mem_sdiff, mem_facesOfCard]
    refine ⟨⟨mem_attachDisc.2 (.inr ⟨Finset.insert_nonempty .., i, hi, ?_⟩), Finset.card_pair ?_⟩, fun h => ?_⟩
    · fin_cases a <;> simp [edge, sector, Finset.insert_subset_iff]
    · fin_cases a <;> simp <;> omega
    · have := lt_centre (v := y i) h.1 (Finset.mem_insert_self _ _)
      omega
  have count := Finset.card_le_card_of_injOn (s := Finset.univ) edge (fun p _ => new p) distinct.injOn
  have old : facesOfCard K 2 ⊆ facesOfCard (attachDisc K γ) 2 :=
    Finset.filter_subset_filter _ (Set.Finite.toFinset_mono subset_attachDisc)
  rw [← Finset.card_sdiff_add_card_eq_card old, add_comm]
  simpa using count

/-- A loop of length `m` brings `m + 1` vertices, `4m` edges and `3m` triangles. We need only one inequality. -/
theorem eulerCharacteristic_attachDisc (hγ : IsLoop K γ) :
    eulerCharacteristic (attachDisc K γ) ≤ eulerCharacteristic K + 1 := by
  have vertices : facesOfCard (attachDisc K γ) 1 ⊆
      facesOfCard K 1 ∪ (insert z ((Finset.range γ.length).image y)).image ({·}) := by
    intro s hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (mem_facesOfCard.1 hs).2
    simpa [or_left_comm] using vertex_cases hγ (mem_facesOfCard.1 hs).1
  have triangles : facesOfCard (attachDisc K γ) 3 ⊆ facesOfCard K 3 ∪ (Finset.range γ.length).biUnion (sector K γ) := by
    simp only [Finset.subset_iff, mem_facesOfCard, mem_attachDisc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    rintro s ⟨hs | ⟨-, i, hi, t, ht, hs⟩, three⟩
    · exact .inl ⟨hs, three⟩
    · exact .inr ⟨i, hi, Finset.eq_of_subset_of_card_le hs (three ▸ card_le_of_mem_sector ht) ▸ ht⟩
  have count {A B C : Finset (Finset ℕ)} {n : ℕ} (h : A ⊆ B ∪ C) (hC : C.card ≤ n) : A.card ≤ B.card + n :=
    (Finset.card_le_card h).trans ((Finset.card_union_le B C).trans (by omega))
  have hV := count vertices <|
    Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hE := card_edges_attachDisc hγ
  have hF := count triangles (Finset.card_biUnion_le_card_mul _ _ 3 fun _ _ => Finset.card_le_three)
  rw [Finset.card_range] at hV hF
  unfold eulerCharacteristic
  omega

/-! ## Cocycles -/

/-- **The disc kills the loop.** -/
theorem holonomy_eq_one (hγ : IsLoop K γ) (hc : (attachDisc K γ).IsCocycle c) : holonomy c γ = 1 := by
  -- Go from the centre out to `xᵢ`, and then on to the end of the loop. The result does not depend on `i`.
  have same (i : ℕ) (hi : i ≤ γ.length) :
      c z (y i) * c (y i) (x i) * holonomy c (γ.drop i) = c z (y 0) * c (y 0) (x 0) * holonomy c γ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨outer, inner, cone⟩ := sector_mem K hi
      rw [← ih (by omega), holonomy_drop c hi, ← hc _ _ _ cone, mul_assoc (c z _), hc _ _ _ inner, ← hc _ _ _ outer]
      simp only [mul_assoc]
  simpa [ring_length, hγ.start] using same γ.length le_rfl

/-- **The disc kills nothing else.** A cocycle with trivial holonomy along the loop extends over it. -/
theorem exists_extension (hγ : IsLoop K γ) (hc : K.IsCocycle c) (h : holonomy c γ = 1) :
    ∃ c', (attachDisc K γ).IsCocycle c' ∧ ∀ u v, {u, v} ∈ K.faces → c' u v = c u v := by
  -- On the collar we pull `c` back along the retraction `ρ`, which sends `yᵢ` to `xᵢ`. On the cone we take the coboundary
  -- of `b`, the holonomy from `xᵢ` to the end of the loop.
  obtain ⟨ρ, ρ_old, ρ_new, -⟩ := exists_labelling (γ := γ) K id x 0 (by simp [hγ.start])
  obtain ⟨b, -, b_new, -⟩ := exists_labelling (γ := γ) K 1 (fun i => holonomy c (γ.drop i)) 1 (by simp [h])
  let c' (u v : ℕ) : G := if u = z ∨ v = z then b u / b v else c (ρ u) (ρ v)
  have old {s} (hs : s ∈ K.faces) {u v} (hu : u ∈ s) (hv : v ∈ s) : c' u v = c u v := by
    simp [c', (lt_centre hs hu).ne, (lt_centre hs hv).ne, ρ_old s hs, hu, hv]
  refine ⟨c', fun u v w hs => ?_, fun u v hs => old hs (by simp) (by simp)⟩
  obtain hs | ⟨-, i, hi, t, ht, hs⟩ := mem_attachDisc.1 hs
  · rw [old hs, old hs, old hs, hc u v w hs] <;> simp
  obtain ⟨hu, hv, hw⟩ : u ∈ t ∧ v ∈ t ∧ w ∈ t := by simpa [Finset.insert_subset_iff] using hs
  have edge := (hγ.path i hi).2
  obtain collar | rfl : (∀ v ∈ t, v ≠ z ∧ ρ v ∈ ({x i, x (i + 1)} : Finset ℕ)) ∨ t = {z, y i, y (i + 1)} := by
    have := sector_vertices hγ hi
    have ne : x i ≠ z ∧ x (i + 1) ≠ z ∧ y i ≠ z ∧ y (i + 1) ≠ z := by omega
    simp only [sector, Finset.mem_insert, Finset.mem_singleton] at ht
    obtain rfl | rfl | rfl := ht <;> simp [ne, ρ_old _ edge, ρ_new i hi.le, ρ_new (i + 1) hi]
  · simpa [c', (collar u hu).1, (collar v hv).1, (collar w hw).1] using
      cocycle_mul hc edge (collar u hu).2 (collar v hv).2 (collar w hw).2
  · have cone : ∀ u ∈ ({z, y i, y (i + 1)} : Finset ℕ), ∀ v ∈ ({z, y i, y (i + 1)} : Finset ℕ), c' u v = b u / b v := by
      simp [c', ρ_new i hi.le, ρ_new (i + 1) hi, b_new i hi.le, b_new (i + 1) hi, holonomy_drop c hi,
        cocycle_self hc edge, cocycle_swap hc edge]
    rw [cone u hu v hv, cone v hv w hw, cone u hu w hw, div_mul_div_cancel]

/-- **The disc creates no new loops.** A cocycle that is a coboundary on `K` is a coboundary. -/
theorem isCoboundary_attachDisc (hγ : IsLoop K γ) (hc : (attachDisc K γ).IsCocycle c) (h : K.IsCoboundary c) :
    (attachDisc K γ).IsCoboundary c := by
  -- Carry the labels of the vertices inwards, from `xᵢ` to `yᵢ` and from `y₀` to the centre.
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, b_old, b_new, b_centre⟩ := exists_labelling (γ := γ) K a (fun i => a (x i) * (c (y i) (x i))⁻¹)
    (a (x 0) * (c (y 0) (x 0))⁻¹ * (c z (y 0))⁻¹) (by simp [ring_length, hγ.start])
  -- If two sides of a triangle fit these labels, so does the third.
  let Fits (u v : ℕ) : Prop := c u v = (b u)⁻¹ * b v
  have third {u v w} (h : {u, v, w} ∈ (attachDisc K γ).faces) (hvw : Fits v w) : Fits u w ↔ Fits u v := by
    simp only [Fits] at hvw ⊢
    rw [← hc u v w h, hvw, ← mul_assoc, mul_left_inj, mul_inv_eq_iff_eq_mul]
  have old {u v} (h : {u, v} ∈ K.faces) : Fits u v := by simp [Fits, ha u v h, b_old _ h]
  have left {i} (hi : i ≤ γ.length) : Fits (y i) (x i) := by
    have : b (x i) = a (x i) := by
      obtain hi | rfl := hi.lt_or_eq
      exacts [b_old _ (hγ.path i hi).2 _ (by simp), b_old _ (hγ.path 0 (Nat.zero_lt_of_lt hγ.long)).2 _ (by simp [hγ.start])]
    simp [Fits, b_new i hi, this]
  have right {i} (hi : i < γ.length) : Fits (y i) (x (i + 1)) :=
    (third (sector_mem K hi).1 (old (hγ.path i hi).2)).2 (left hi.le)
  have along {i} (hi : i < γ.length) : Fits (y i) (y (i + 1)) := (third (sector_mem K hi).2.1 (left hi)).1 (right hi)
  have spoke {i} (hi : i ≤ γ.length) : Fits z (y i) := by
    induction i with
    | zero => simp [Fits, b_new 0 hi, b_centre, mul_assoc]
    | succ i ih => exact (third (sector_mem K hi).2.2 (along hi)).2 (ih (by omega))
  refine ⟨b, fun u v hs => ?_⟩
  obtain hs | ⟨-, i, hi, t, ht, hs⟩ := mem_attachDisc.1 hs
  · exact old hs
  obtain ⟨hu, hv⟩ : u ∈ t ∧ v ∈ t := by simpa [Finset.insert_subset_iff] using hs
  have face : t ∈ (attachDisc K γ).faces := mem_attachDisc.2 (.inr ⟨⟨u, hu⟩, i, hi, t, ht, subset_rfl⟩)
  obtain ⟨p, hp, fits⟩ : ∃ p ∈ t, ∀ v ∈ t, Fits p v := by
    have self {p} (hp : p ∈ t) : Fits p p := by simp [Fits, cocycle_self hc face hp]
    simp only [sector, Finset.mem_insert, Finset.mem_singleton] at ht
    obtain rfl | rfl | rfl := ht <;> refine ⟨_, Finset.mem_insert_self _ _, ?_⟩ <;>
      simp [self, left hi.le, right hi, along hi, spoke hi.le, spoke hi]
  exact mul_left_cancel (a := c p u) (by rw [cocycle_mul hc face hp hu hv, fits u hu, fits v hv]; simp [mul_assoc])

end TwoRelators.Triangulation
