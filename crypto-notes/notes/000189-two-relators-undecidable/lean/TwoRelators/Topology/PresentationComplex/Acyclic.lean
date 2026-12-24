import TwoRelators.Topology.Chains
import TwoRelators.Topology.PresentationComplex.Paths

/-!
# A connected 2-complex with `H₁ = 0` and `χ ≤ 1` is acyclic

Join every vertex to the base point by a path, and fill the cycle that each edge makes with the paths to its ends. This
defines an operator `h` with `∂h + h∂ = 1` below dimension two. Then `∂ + h` maps the chains of even dimension onto those of
odd dimension. By the Euler characteristic the first group has no larger rank than the second, so the map is injective, and
there are no cycles of dimension two.
-/

noncomputable section

namespace TwoRelators.Triangulation

open Finsupp (single)

variable {K : FiniteComplex} {S T : Finset (Finset ℕ)} {s : Finset ℕ} {z : Chain} {u v w : ℕ}

/-! ## Groups of chains -/

/-- The chains that involve only the simplices in `S`. -/
abbrev chainsOn (S : Finset (Finset ℕ)) : Submodule ℤ Chain := Finsupp.supported ℤ ℤ S

theorem single_mem_chainsOn (h : s ∈ S) : single s 1 ∈ chainsOn S := Finsupp.single_mem_supported ℤ 1 h

/-- A map of the chains on `S` onto those on a set `T` that is no smaller is injective. -/
theorem eq_zero_of_onto (f : Chain →ₗ[ℤ] Chain) (card : S.card ≤ T.card) (onto : ∀ t ∈ T, ∃ c ∈ chainsOn S, f c = single t 1)
    (hz : z ∈ chainsOn S) (h : f z = 0) : z = 0 := by
  obtain ⟨e⟩ : Nonempty (chainsOn S ≃ₗ[ℤ] _) := ⟨Finsupp.supportedEquivFinsupp _⟩
  let g := Finsupp.lsubtypeDomain (T : Set (Finset ℕ)) ∘ₗ f ∘ₗ (chainsOn S).subtype ∘ₗ e.symm.toLinearMap
  have surjective : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.basisSingleOne.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc, hf⟩ := onto t t.2
    refine ⟨e ⟨c, hc⟩, Finsupp.ext fun t' => show f (e.symm (e ⟨c, hc⟩)) t' = _ from ?_⟩
    simp [hf, Finsupp.single_apply, Subtype.val_inj]
  have injective := (OrzechProperty.bijective_of_surjective_of_finrank_le g surjective (by simpa using card)).injective
  simpa using @injective (e ⟨z, hz⟩) 0 (by simp [g, h])

/-! ## Directed edges -/

/-- The edge from `u` to `v`, as a chain. It is zero if `u = v`. -/
def edgeChain (u v : ℕ) : Chain := if u < v then single {u, v} 1 else if v < u then -single {v, u} 1 else 0

theorem boundary_edgeChain (u v : ℕ) : boundary (edgeChain u v) = single {v} 1 - single {u} 1 := by
  obtain h | rfl | h := lt_trichotomy u v
  · simp [edgeChain, h, boundary_edge]
  · simp [edgeChain]
  · simp [edgeChain, h, h.asymm, boundary_edge]

theorem edgeChain_swap (u v : ℕ) : edgeChain v u = -edgeChain u v := by
  unfold edgeChain
  split_ifs <;> first | omega | simp

theorem edgeChain_mem (h : {u, v} ∈ K.faces) : edgeChain u v ∈ chainsOn (facesOfCard K 2) := by
  unfold edgeChain
  split_ifs with huv hvu
  · exact single_mem_chainsOn (by simp [h, huv.ne])
  · exact neg_mem (single_mem_chainsOn (by simp [Finset.pair_comm v u, h, hvu.ne']))
  · exact zero_mem _

/-- A closed path of three edges within a face is a boundary. -/
theorem triangle_mem (h : {u, v, w} ∈ K.faces) :
    edgeChain u v + edgeChain v w - edgeChain u w ∈ (chainsOn (facesOfCard K 3)).map boundary := by
  let P (u v w : ℕ) : Prop :=
    {u, v, w} ∈ K.faces → edgeChain u v + edgeChain v w - edgeChain u w ∈ (chainsOn (facesOfCard K 3)).map boundary
  have ordered {u v w} (huv : u ≤ v) (hvw : v ≤ w) : P u v w := fun h => by
    have self (u : ℕ) : edgeChain u u = 0 := by simp [edgeChain]
    obtain rfl | huv := huv.eq_or_lt
    · simp only [self, zero_add, sub_self, zero_mem]
    obtain rfl | hvw := hvw.eq_or_lt
    · simp only [self, add_zero, sub_self, zero_mem]
    refine ⟨single {u, v, w} 1, single_mem_chainsOn (by simp [h, huv.ne, hvw.ne, (huv.trans hvw).ne]), ?_⟩
    simp only [boundary_triangle huv hvw, edgeChain, huv, hvw, huv.trans hvw, ite_true]
    abel
  have left {u v w} (p : P v u w) : P u v w := fun h => by
    convert neg_mem (p (by rwa [Finset.insert_comm])) using 1
    rw [edgeChain_swap u v]; abel
  have right {u v w} (p : P u w v) : P u v w := fun h => by
    convert neg_mem (p (by rwa [Finset.pair_comm])) using 1
    rw [edgeChain_swap v w]; abel
  have half {u v w} (huv : u ≤ v) : P u v w :=
    (le_total v w).elim (ordered huv) fun hwv =>
      right ((le_total u w).elim (ordered · hwv) fun hwu => left (ordered hwu huv))
  exact (le_total u v).elim half (fun hvu => left (half hvu)) h

/-! ## The contraction -/

/-- Every cocycle with values in an abelian group is a coboundary. This says that `H₁ = 0`. -/
def HasTrivialH₁ (K : FiniteComplex) : Prop :=
  ∀ (G : Type) [CommGroup G] (c : ℕ → ℕ → G), K.IsCocycle c → K.IsCoboundary c

/-- There are paths from the base point to all vertices, and a filling of the cycle that each edge closes. -/
theorem exists_paths_and_fillings (connected : K.IsConnectedTo 0) (h₁ : HasTrivialH₁ K) : ∃ path : ℕ → Chain, path 0 = 0 ∧
    (∀ v, {v} ∈ K.faces → path v ∈ chainsOn (facesOfCard K 2) ∧ boundary (path v) = single {v} 1 - single {0} 1) ∧
    ∀ u v, {u, v} ∈ K.faces → ∃ fill ∈ chainsOn (facesOfCard K 3), boundary fill = edgeChain u v - (path v - path u) := by
  -- The cocycle to which we apply the hypothesis labels each edge by its own class modulo boundaries.
  let B := (chainsOn (facesOfCard K 3)).map boundary
  obtain ⟨π, kernel⟩ : ∃ π : Chain →ₗ[ℤ] Chain ⧸ B, ∀ c, π c = 0 ↔ c ∈ B :=
    ⟨B.mkQ, fun _ => Submodule.Quotient.mk_eq_zero B⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Chain ⧸ B, ∀ u v, {u, v} ∈ K.faces → π (edgeChain u v) = -b u + b v :=
    h₁ (Multiplicative (Chain ⧸ B)) (fun u v => .ofAdd (π (edgeChain u v))) fun u v w h =>
      show π _ + π _ = π _ by simpa [sub_eq_zero] using (kernel _).2 (triangle_mem h)
  have paths (v : ℕ) (hv : {v} ∈ K.faces) :
      ∃ p ∈ chainsOn (facesOfCard K 2), boundary p = single {v} 1 - single {0} 1 ∧ π p = b v - b 0 := by
    replace hv := connected.reach v hv
    induction hv with
    | refl => exact ⟨0, zero_mem _, by simp⟩
    | tail _ edge ih =>
      obtain ⟨p, mem, ends, value⟩ := ih
      refine ⟨_, add_mem mem (edgeChain_mem edge), ?_, ?_⟩
      · rw [map_add, ends, boundary_edgeChain]; abel
      · rw [map_add, value, hb _ _ edge]; abel
  choose! p mem ends value using paths
  refine ⟨fun v => p v - p 0, sub_self _, fun v hv => ?_, fun u v edge => (kernel _).1 ?_⟩
  · exact ⟨sub_mem (mem v hv) (mem 0 connected.base), by simp [ends v hv, ends 0 connected.base]⟩
  · simp only [map_sub, hb u v edge, value u (vertex_mem_faces edge (by simp)), value v (vertex_mem_faces edge (by simp))]
    abel

/-- An operator that raises the dimension by one, and is a contracting homotopy below dimension two. -/
structure IsPartialContraction (K : FiniteComplex) (h : Chain →ₗ[ℤ] Chain) : Prop where
  raises : ∀ s ∈ insert ∅ K.faces, h (single s 1) ∈ chainsOn (facesOfCard K (s.card + 1))
  homotopy : ∀ s ∈ insert ∅ K.faces, s.card ≤ 2 → boundary (h (single s 1)) + h (boundary (single s 1)) = single s 1
  base : h (h (single ∅ 1)) = 0

theorem exists_partialContraction (dim : ∀ s ∈ K.faces, s.card ≤ 3) (connected : K.IsConnectedTo 0) (h₁ : HasTrivialH₁ K) :
    ∃ h, IsPartialContraction K h := by
  obtain ⟨path, base, paths, fillings⟩ := exists_paths_and_fillings connected h₁
  choose! fill fillings using fillings
  let value : List ℕ → Chain
    | [] => single {0} 1
    | [v] => path v
    | [u, v] => fill u v
    | _ => 0
  obtain ⟨h, eq⟩ : ∃ h : Chain →ₗ[ℤ] Chain, ∀ s, h (single s 1) = value (s.sort (· ≤ ·)) :=
    ⟨Finsupp.linearCombination ℤ fun s : Finset ℕ => value (s.sort (· ≤ ·)), by simp⟩
  suffices ∀ s ∈ insert ∅ K.faces, h (single s 1) ∈ chainsOn (facesOfCard K (s.card + 1)) ∧
      (s.card ≤ 2 → boundary (h (single s 1)) + h (boundary (single s 1)) = single s 1) from
    ⟨h, fun s hs => (this s hs).1, fun s hs => (this s hs).2, by simp [eq, value, base]⟩
  rintro s (rfl | hs)
  · simp [eq, value, boundary_empty, boundary_vertex, single_mem_chainsOn, connected.base]
  obtain ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, hvw, rfl⟩ := face_cases hs (dim s hs)
  · simp [eq, value, boundary_vertex, paths v hs]
  · simp [eq, value, Finset.sort_insert, boundary_edge, fillings u v hs, edgeChain, huv, huv.le, huv.ne]
  · have huw := huv.trans hvw
    simp [eq, value, Finset.sort_insert, huv.le, huv.ne, hvw.le, hvw.ne, huw.le, huw.ne]

theorem boundary_mem {n : ℕ} (hs : s ∈ facesOfCard K (n + 2)) :
    boundary (single s 1) ∈ chainsOn (facesOfCard K (n + 1)) := by
  obtain ⟨face, card⟩ := mem_facesOfCard.1 hs
  rw [boundary_single]
  refine sum_mem fun v hv => Finsupp.single_mem_supported ℤ _ ?_
  have : (s.erase v).card = n + 1 := by simp [hv, card]
  exact mem_facesOfCard.2 ⟨K.isRelLowerSet_faces.mem_of_le face (s.erase_subset v) (Finset.card_pos.1 (by omega)), this⟩

variable {h : Chain →ₗ[ℤ] Chain}

theorem IsPartialContraction.map_mem (H : IsPartialContraction K h) {n : ℕ} (hz : z ∈ chainsOn (facesOfCard K n)) :
    h z ∈ chainsOn (facesOfCard K (n + 1)) :=
  map_mem_of_mem_supported h hz fun s hs => by obtain ⟨face, rfl⟩ := mem_facesOfCard.1 hs; exact H.raises s (.inr face)

/-- **There are no cycles of dimension two.** -/
theorem IsPartialContraction.two_cycle_eq_zero (H : IsPartialContraction K h) (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    (euler : eulerCharacteristic K ≤ 1) (hz : z ∈ chainsOn (facesOfCard K 3)) (cycle : boundary z = 0) : z = 0 := by
  have top {c : Chain} (hc : c ∈ chainsOn (facesOfCard K 3)) : h c = 0 :=
    Finsupp.ext fun s => Finsupp.notMem_support_iff.1 fun hs => by
      obtain ⟨face, card⟩ := mem_facesOfCard.1 (H.map_mem hc hs)
      have := dim s face
      omega
  let even := facesOfCard K 1 ∪ facesOfCard K 3
  have vertices : chainsOn (facesOfCard K 1) ≤ chainsOn even := Finsupp.supported_mono Finset.subset_union_left
  have triangles : chainsOn (facesOfCard K 3) ≤ chainsOn even := Finsupp.supported_mono Finset.subset_union_right
  refine eq_zero_of_onto (T := insert ∅ (facesOfCard K 2)) (boundary + h) ?_ (fun t ht => ?_) (triangles hz)
    (by simp [cycle, top hz])
  · rw [Finset.card_insert_of_notMem (by simp)]
    exact (Finset.card_union_le _ _).trans (by unfold eulerCharacteristic at euler; omega)
  obtain rfl | ht := Finset.mem_insert.1 ht
  · exact ⟨_, vertices (H.raises ∅ (.inl rfl)), by simpa [H.base, boundary_empty] using H.homotopy ∅ (.inl rfl)⟩
  · have fill := H.map_mem (single_mem_chainsOn ht)
    obtain ⟨face, card⟩ := mem_facesOfCard.1 ht
    exact ⟨_, add_mem (triangles fill) (vertices (boundary_mem ht)),
      by simpa [top fill] using H.homotopy t (.inr face) card.le⟩

/-- **A connected complex of dimension at most two with `H₁ = 0` and `χ ≤ 1` is acyclic.** -/
theorem isAcyclic_of_eulerCharacteristic (dim : ∀ s ∈ K.faces, s.card ≤ 3) (connected : K.IsConnectedTo 0)
    (h₁ : HasTrivialH₁ K) (euler : eulerCharacteristic K ≤ 1) : K.IsAcyclic := fun z hz cycle => by
  obtain ⟨h, H⟩ := exists_partialContraction dim connected h₁
  -- The difference between `z` and `∂hz` is a cycle of dimension two.
  have difference := map_mem_of_mem_supported (N := chainsOn (facesOfCard K 3)) (.id - (boundary ∘ₗ h + h ∘ₗ boundary)) hz
    fun s hs => by
      by_cases low : s.card ≤ 2
      · simp [H.homotopy s hs low]
      · have face : s ∈ K.faces := hs.resolve_left (by rintro rfl; simp at low)
        have triangle : s ∈ facesOfCard K 3 := mem_facesOfCard.2 ⟨face, (dim s face).antisymm (by omega)⟩
        exact sub_mem (single_mem_chainsOn triangle) <| add_mem
          (map_mem_of_mem_supported boundary (H.map_mem (single_mem_chainsOn triangle)) fun _ => boundary_mem)
          (H.map_mem (boundary_mem triangle))
  refine ⟨h z, map_mem_of_mem_supported h hz fun s hs _ ht => .inr (mem_facesOfCard.1 (H.raises s hs ht)).1, ?_⟩
  rw [eq_comm, ← sub_eq_zero]
  exact H.two_cycle_eq_zero dim euler (by simpa [cycle] using difference) (by simp [cycle])

/-- Conversely, an acyclic complex has `H₁ = 0`. -/
theorem hasTrivialH₁_of_isAcyclic (dim : ∀ s ∈ K.faces, s.card ≤ 3) (hK : K.IsAcyclic) : HasTrivialH₁ K := by
  intro G _ c hc
  -- The cocycle gives a value to each chain, and boundaries have the value zero.
  let value : Chain →ₗ[ℤ] Additive G := Finsupp.linearCombination ℤ fun s =>
    ∑ u ∈ s, ∑ v ∈ s, if u < v ∧ s.card = 2 then .ofMul (c u v) else 0
  have edge {u v : ℕ} (h : u < v) : value (single {u, v} 1) = .ofMul (c u v) := by
    simp [value, h, h.ne, h.asymm]
  have closed {z : Chain} (hz : z ∈ K.chains) : value (boundary z) = 0 := by
    refine map_mem_of_mem_supported (N := ⊥) (value ∘ₗ boundary) hz fun s hs => ?_
    obtain rfl | hs := hs
    · simp [boundary_empty]
    obtain ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, d, hab, hbd, rfl⟩ := face_cases hs (dim s hs)
    · simp [boundary_vertex, value]
    · simp [boundary_edge hab, value]
    · simp [boundary_triangle hab hbd, edge hab, edge hbd, edge (hab.trans hbd), ← hc a b d hs]
  -- Label each vertex by the value of a chain that leads to it.
  obtain ⟨base, base_mem, hbase⟩ := hK (single ∅ 1) (Finsupp.single_mem_supported ℤ 1 (.inl rfl)) (boundary_empty 1)
  choose! path mem ends using fun v (hv : {v} ∈ K.faces) => hK (single {v} 1 - base)
    (sub_mem (single_mem_chains hv) base_mem) (by simp [boundary_vertex, hbase])
  have sorted {u v : ℕ} (huv : u < v) (h : {u, v} ∈ K.faces) : Additive.ofMul (c u v) = -value (path u) + value (path v) := by
    have hu : {u} ∈ K.faces := vertex_mem_faces h (by simp)
    have hv : {v} ∈ K.faces := vertex_mem_faces h (by simp)
    obtain ⟨d, hd, e⟩ := hK _ (sub_mem (add_mem (mem u hu) (single_mem_chains h)) (mem v hv))
      (by simp [ends u hu, ends v hv, boundary_edge huv])
    have := closed hd
    rw [e, map_sub, map_add, edge huv, sub_eq_zero] at this
    simp [← this]
  refine ⟨fun v => (value (path v)).toMul, fun u v h => ?_⟩
  obtain huv | rfl | hvu := lt_trichotomy u v
  · exact sorted huv h
  · simpa using cocycle_self hc h (by simp)
  · have h' := Finset.pair_comm u v ▸ h
    rw [cocycle_swap hc h', Additive.ofMul.eq_symm_apply.2 (sorted hvu h')]
    simp [mul_comm]

end TwoRelators.Triangulation
