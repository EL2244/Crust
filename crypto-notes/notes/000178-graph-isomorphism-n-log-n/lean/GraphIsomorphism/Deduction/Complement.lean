import GraphIsomorphism.Deduction.Parts

/-!
# A complement to the alternating groups

Number the points of each part. The group `Q` of equation (7.1) permutes the parts and preserves all numbers except the
first two. Even permutations within the parts bring any element into `Q`, and `Q` is small, since it is determined by
its action on two points of each part.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset MulAction PermGroups Pointwise

variable {A X : Type} [Group A] [MulAction A X] {parts : Finset (Finset X)} {Δ U : Finset X} {z : X} {H : Subgroup A}
  {g : A}

theorem smul_list_eq_self {u : List X} : g • u = u ↔ ∀ z ∈ u, g • z = z := by
  simpa [smul_list_def] using List.map_inj_left (l := u) (f := (g • ·)) (g := id)

/-- The points of a part in order, without the first two. -/
def axis [Coded X] (Δ : Finset X) : List X := (sorted Δ).drop 2

theorem nodup_axis [Coded X] : (axis Δ).Nodup := List.Nodup.sublist (List.drop_sublist ..) (by simp [sorted])

theorem mem_of_mem_axis [Coded X] (h : z ∈ axis Δ) : z ∈ Δ := mem_sorted.1 (List.mem_of_mem_drop h)

@[simp] theorem length_axis [Coded X] : (axis Δ).length = #Δ - 2 := by simp [axis, sorted]

variable [DecidableEq X]

/-- The 3-cycles of `Δ` take any tuple that misses two of its points to any other. -/
theorem Induces.exists_smul_eq (h : Induces H Δ U) (sub : Δ ⊆ U) {u v : List X} (hu : u.Nodup) (hv : v.Nodup)
    (uΔ : ∀ z ∈ u, z ∈ Δ) (vΔ : ∀ z ∈ v, z ∈ Δ) (same : u.length = v.length) (short : v.length ≤ #Δ - 2) :
    ∃ g ∈ H, g • u = v ∧ (∀ z ∈ Δ, g • z ∈ Δ) ∧ ∀ z ∈ U, z ∉ Δ → g • z = z := by
  obtain rfl | ne := eq_or_ne v []
  · exact ⟨1, H.one_mem, by simpa using same, by simp, by simp⟩
  obtain ⟨σ, even, maps⟩ := alternatingGroup.exists_extending_pair (α := {p // p ∈ Δ}) (ι := Fin v.length)
    (x := fun i => ⟨u[i.1], uΔ _ (List.getElem_mem _)⟩) (y := fun i => ⟨v[i.1], vΔ _ (List.getElem_mem _)⟩)
    (by have := List.length_pos_iff.2 ne; rw [Fintype.card_fin, Fintype.card_coe]; omega)
    (fun _ _ eq => Fin.ext (hu.getElem_inj_iff.1 (congrArg Subtype.val eq)))
    fun _ _ eq => Fin.ext (hv.getElem_inj_iff.1 (congrArg Subtype.val eq))
  obtain ⟨g, hg, eq⟩ := h.even sub even
  have onΔ (z) (hz : z ∈ Δ) : g • z = σ ⟨z, hz⟩ := (eq z (sub hz)).trans (σ.ofSubtype_apply_of_mem hz)
  refine ⟨g, hg, List.ext_getElem ((List.length_map _).trans same) fun i _ hi => ?_, fun z hz => by simp [onΔ z hz],
    fun z hz out => (eq z hz).trans (σ.ofSubtype_apply_of_not_mem out)⟩
  exact (List.getElem_map _).trans ((onΔ _ _).trans (congrArg Subtype.val (maps ⟨i, hi⟩)))

variable [Coded X]

theorem card_sdiff_axis_le : #(Δ \ (axis Δ).toFinset) ≤ 2 := by
  rw [card_sdiff_of_subset fun z hz => mem_of_mem_axis (List.mem_toFinset.1 hz), List.toFinset_card_of_nodup nodup_axis,
    length_axis]
  omega

variable (A) in
/-- The group `Q`. -/
def complement (parts : Finset (Finset X)) : Subgroup A := stabilizer A (parts.image fun Δ => (Δ, axis Δ))

theorem mem_complement : g ∈ complement A parts ↔ ∀ Δ ∈ parts, g • Δ ∈ parts ∧ axis (g • Δ) = g • axis Δ := by
  have pair (Δ : Finset X) : g • (Δ, axis Δ) = (g • Δ, g • axis Δ) := rfl
  rw [complement, mem_stabilizer_finset', forall_mem_image]
  simp only [pair, mem_image, Prod.mk.injEq]
  grind

/-- Even permutations within the parts bring any element into `Q`. -/
theorem Alternates.exists_mul_mem_complement (h : Alternates H parts) (sep : Separate parts)
    (permutes : ∀ Δ ∈ parts, g • Δ ∈ parts) : ∃ n ∈ fixing H parts, g * n ∈ complement A parts := by
  have some (S : Finset (Finset X)) (sub : S ⊆ parts) :
      ∃ n ∈ fixing H parts, ∀ Δ ∈ S, n • axis Δ = g⁻¹ • axis (g • Δ) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert Δ S new ih =>
      obtain ⟨hΔ, sub⟩ := insert_subset_iff.1 sub
      obtain ⟨n, hn, done⟩ := ih sub
      obtain ⟨m, hm, eq, keeps, fixes⟩ := (h Δ hΔ).exists_smul_eq (subset_ground hΔ) (u := n • axis Δ)
        (v := g⁻¹ • axis (g • Δ)) (nodup_axis.map (MulAction.injective n)) (nodup_axis.map (MulAction.injective g⁻¹))
        (List.forall_mem_map.2 fun z hz => mem_stabilizer_finset'.1 ((mem_fixing.1 hn).2 Δ hΔ) (mem_of_mem_axis hz))
        (List.forall_mem_map.2 fun z hz => inv_smul_mem_iff.2 (mem_of_mem_axis hz)) (by simp [smul_list_def])
        (by simp [smul_list_def])
      have others (E) (hE : E ∈ parts) (ne : E ≠ Δ) (z) (hz : z ∈ E) : m • z = z :=
        fixes z (subset_ground hE hz) fun h => ne (sep.elim_finset hE hΔ z hz h)
      refine ⟨m * n, mul_mem (mem_fixing.2 ⟨hm, fun E hE => mem_stabilizer_finset'.2 fun z hz => ?_⟩) hn, ?_⟩
      · obtain rfl | ne := eq_or_ne E Δ
        exacts [keeps z hz, by rwa [others E hE ne z hz]]
      simp only [forall_mem_insert, mul_smul]
      refine ⟨eq, fun E hE => ?_⟩
      rw [done E hE]
      exact smul_list_eq_self.2 (List.forall_mem_map.2 fun z hz =>
        others E (sub hE) (fun h => new (h ▸ hE)) _ (inv_smul_mem_iff.2 (mem_of_mem_axis hz)))
  obtain ⟨n, hn, done⟩ := some parts Subset.rfl
  refine ⟨n, hn, mem_complement.2 fun Δ hΔ => ?_⟩
  simpa [mul_smul, (mem_fixing.1 hn).2 Δ hΔ, done Δ hΔ] using permutes Δ hΔ

theorem smul_eq_of_mem_axis (hg : g ∈ complement A parts) (hΔ : Δ ∈ parts) (stays : g • Δ = Δ) (hz : z ∈ axis Δ) :
    g • z = z := smul_list_eq_self.1 (by rw [← (mem_complement.1 hg Δ hΔ).2, stays]) z hz

theorem smul_mem_sdiff_axis (hg : g ∈ complement A parts) (hΔ : Δ ∈ parts) (hz : z ∈ Δ \ (axis Δ).toFinset) :
    g • z ∈ g • Δ \ (axis (g • Δ)).toFinset := by
  simpa [(mem_complement.1 hg Δ hΔ).2, smul_list_def] using hz

/-- On a part that it leaves in place, an element of `Q` can only exchange two points. -/
theorem smul_smul_of_mem_complement (hg : g ∈ complement A parts) (hΔ : Δ ∈ parts) (stays : g • Δ = Δ) (hz : z ∈ Δ) :
    g • g • z = z := by
  by_contra ne
  have moved : g • z ≠ z := fun h => ne (by rw [h, h])
  have first : z ∈ Δ \ (axis Δ).toFinset :=
    mem_sdiff.2 ⟨hz, fun h => moved (smul_eq_of_mem_axis hg hΔ stays (List.mem_toFinset.1 h))⟩
  have next {z} (h : z ∈ Δ \ (axis Δ).toFinset) : g • z ∈ Δ \ (axis Δ).toFinset := by
    simpa only [stays] using smul_mem_sdiff_axis hg hΔ h
  exact card_sdiff_axis_le.not_gt
    (two_lt_card.2 ⟨_, next (next first), _, next first, _, first, (MulAction.injective g).ne moved, ne, moved⟩)

/-- With `s` parts, a subgroup of `Q` induces at most `(2 s)!` permutations. -/
theorem card_induced_le_of_le_complement (sep : Separate parts) (le : H ≤ complement A parts)
    (outside : ∀ g ∈ H, ∀ z ∈ U, z ∉ ground parts → g • z = z) : Nat.card (induced H U) ≤ (2 * #parts).factorial := by
  refine (card_induced_le_factorial (S := parts.biUnion fun Δ => Δ \ (axis Δ).toFinset) (fun g hg z hz => ?_)
    fun g hg z hz => ?_).trans (Nat.factorial_le
      ((card_biUnion_le_card_mul _ _ 2 fun _ _ => card_sdiff_axis_le).trans_eq (mul_comm ..)))
  · obtain ⟨Δ, hΔ, hz⟩ := mem_biUnion.1 hz
    exact mem_biUnion.2 ⟨_, (mem_complement.1 (le hg) Δ hΔ).1, smul_mem_sdiff_axis (le hg) hΔ hz⟩
  obtain ⟨hg, fixes⟩ := mem_fixing.1 hg
  by_contra moved
  obtain ⟨Δ, hΔ, hz⟩ := mem_ground.1 (not_not.1 (mt (outside g hg z hz) moved))
  have first (w) (hw : w ∈ Δ) (off : w ∉ (axis Δ).toFinset) := fixes w (mem_biUnion.2 ⟨Δ, hΔ, mem_sdiff.2 ⟨hw, off⟩⟩)
  obtain ⟨w, hw, off⟩ := exists_mem_notMem_of_card_lt_card (s := (axis Δ).toFinset) (t := Δ)
    ((List.toFinset_card_le _).trans_lt (by have := card_pos.2 ⟨z, hz⟩; rw [length_axis]; omega))
  have stays := sep.smul_eq hΔ (mem_complement.1 (le hg) Δ hΔ).1 hw (by rwa [first w hw off])
  exact moved (first z hz fun h => moved (smul_eq_of_mem_axis (le hg) hΔ stays (List.mem_toFinset.1 h)))

end GraphIsomorphism.Deduction
