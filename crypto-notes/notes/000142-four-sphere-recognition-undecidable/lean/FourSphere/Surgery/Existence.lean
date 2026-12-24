import FourSphere.Surgery.Defs
import FourSphere.Tubes.Collar
import FourSphere.Semilinear.Extension

/-!
# Surgery can be done

We glue in the new tubes by bending them out of the ambient space, into some new coordinates.
-/
noncomputable section

namespace FourSphere

open Set

variable {ι E : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] {p q : ℕ}

/-- The part of a tube between the radii 1 and 2, where the old and the new tube overlap. -/
def overlap : Set (R p × R q) := {a | ‖a.1‖ = 1 ∧ ‖a.2‖ ∈ Icc (1 : ℝ) 2}

/-- The overlap is a product of two spheres and an interval. This map exchanges the two spheres. -/
def exchange (a : R p × R q) : R q × R p := (collarBase a.2, collar a.1 ‖a.2‖)

section
variable {a : R p × R q}

theorem norm_exchange (ha : a ∈ overlap) : ‖(exchange a).2‖ = ‖a.2‖ := norm_collar ha.1 ha.2

theorem exchange_mem (ha : a ∈ overlap) : exchange a ∈ overlap := ⟨norm_collarBase ha.2, (norm_exchange ha).symm ▸ ha.2⟩

theorem exchange_exchange (ha : a ∈ overlap) : exchange (exchange a) = a := by
  rw [exchange, norm_exchange ha]
  exact Prod.ext (collarBase_collar ha.1 ha.2) (collar_collarBase ha.2)

theorem continuous_exchange : Continuous (exchange (p := p) (q := q)) := by unfold exchange; fun_prop

theorem isSemilinearMap_exchange : IsSemilinearMap (exchange (p := p) (q := q)) := by
  semilinear

theorem overlap_subset : (overlap : Set (R p × R q)) ⊆ tube 3 := fun _ ha => ⟨ha.1, ha.2.2.trans_lt (by norm_num)⟩

theorem isCompact_overlap : IsCompact (overlap : Set (R p × R q)) := by
  rw [show (overlap : Set (R p × R q)) = closedTube 2 ∩ {a | 1 ≤ ‖a.2‖} by
    ext; simp only [overlap, closedTube, mem_ofPred_eq, mem_inter_iff, mem_Icc]; tauto]
  exact isCompact_closedTube.inter_right (isClosed_le continuous_const (by fun_prop))

end

/-- A space with room for the result of a surgery in `E`. -/
abbrev Roomier (E : Type) (p q : ℕ) : Type := E × (R q × R p) × ℝ × ℝ

variable {N C : Set E} {S : ι → R p × R q → E}

/-- Embeddings `T i` of the whole model space, which follow `S i` on the overlap, and rise above `E` in different directions
inside it. -/
theorem FramedAt.exists_handles (h : FramedAt N S 3) : ∃ T : ι → R q × R p → Roomier E p q, ∀ i,
    IsSemilinearMap (T i) ∧ Continuous (T i) ∧ (∃ g, Continuous g ∧ ∀ b, g (T i b) = b) ∧
    (∀ b ∈ overlap, T i b = (S i (exchange b), 0)) ∧
    ∀ b, ‖b.2‖ < 1 → 0 < (T i b).2.2.1 ∧ ∀ j b', T i b = T j b' → i = j := by
  have semilinear_overlap : IsSemilinear (overlap : Set (R p × R q)) := by semilinear
  have there (i) := (h.emb i).isSemilinear.exists_extension semilinear_overlap isCompact_overlap
    ((h.emb i).continuousOn.mono overlap_subset)
  have back (i) : ∃ G, IsSemilinearMap G ∧ Continuous G ∧ ∀ a ∈ overlap, G (S i a) = a := by
    obtain ⟨g, hg, left⟩ := (h.emb i).exists_inverse (by semilinear)
    obtain ⟨G, hG, cG, eq⟩ := hg.isSemilinear.exists_extension (A := S i '' overlap) (by semilinear)
      (isCompact_overlap.image_of_continuousOn ((h.emb i).continuousOn.mono overlap_subset))
      (hg.continuousOn.mono (image_mono overlap_subset))
    exact ⟨G, hG, cG, fun a ha => (eq ⟨a, ha, rfl⟩).trans (left a (overlap_subset ha))⟩
  choose F hF cF eqF using there
  choose G hG cG eqG using back
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := isSemilinearMap_exchange (p := p) (q := q); have := isSemilinearMap_exchange (p := q) (q := p)
  have := continuous_exchange (p := p) (q := q); have := continuous_exchange (p := q) (q := p)
  refine ⟨fun i b => (F i (exchange b), b - exchange (G i (F i (exchange b))), max 0 (1 - ‖b.2‖),
    ((e i : ℕ) : ℝ) * max 0 (1 - ‖b.2‖)), fun i => ?_⟩
  have := hF i; have := hG i; have := cF i; have := cG i
  refine ⟨by semilinear, by fun_prop, ⟨fun w => w.2.1 + exchange (G i w.1), by fun_prop, by simp⟩, fun b hb => ?_,
    fun b hb => ?_⟩
  · simp only [eqF i (exchange_mem hb), eqG i _ (exchange_mem hb), exchange_exchange hb,
      max_eq_left (sub_nonpos.2 hb.2.1), sub_self, mul_zero]
    rfl
  · have pos : 0 < max 0 (1 - ‖b.2‖) := lt_max_of_lt_right (sub_pos.2 hb)
    refine ⟨pos, fun j b' eq => ?_⟩
    simp only [Prod.mk.injEq] at eq
    obtain ⟨-, -, height, direction⟩ := eq
    rw [← height] at direction
    exact e.injective (Fin.ext (Nat.cast_injective (mul_right_cancel₀ pos.ne' direction)))

theorem FramedAt.exists_gluing (h : FramedAt N S 3) (hN : IsSemilinear N) : ∃ (P : Set (Roomier E p q)) (T : _) (φ : _),
    Gluing N S P T φ ∧ ∀ i, ∀ b ∈ overlap, T i b = φ (S i (exchange b)) := by
  obtain ⟨T, hT⟩ := h.exists_handles
  choose semilinear cont inverse follows rises using hT
  have h₂ := h.mono two_pos (by norm_num)
  let φ (z : E) : Roomier E p q := (z, 0)
  let P := φ '' exterior N S ∪ region T (tube 1)
  have cases {p q} {b : R p × R q} (hb : b ∈ tube 2) : ‖b.2‖ < 1 ∨ b ∈ overlap ∧ exchange b ∈ tube 2 :=
    (lt_or_ge _ _).imp_right fun ge =>
      have mem : b ∈ overlap := ⟨hb.1, ge, hb.2.le⟩
      ⟨mem, (exchange_mem mem).1, (norm_exchange mem).trans_lt hb.2⟩
  have disjoint (i j) (a) (ha : a ∈ tube 2) (b) (hb : b ∈ tube 2) (e : T i a = T j b) : i = j := by
    rcases cases ha with ha | ⟨ha, ha'⟩
    · exact (rises i a ha).2 j b e
    rcases cases hb with hb | ⟨hb, hb'⟩
    · exact ((rises j b hb).2 i a e.symm).symm
    rw [follows i a ha, follows j b hb] at e
    exact h₂.disjoint i j _ ha' _ hb' (congrArg Prod.fst e)
  have isOpen (i) : IsOpenIn (T i '' tube 2) P := by
    obtain ⟨V, hV, eq⟩ := (h₂.emb i).isOpenIn_image
    have others : IsCompact (⋃ j : {j // j ≠ i}, T j '' closedTube 1) :=
      isCompact_iUnion fun j => isCompact_closedTube.image (cont j)
    refine ⟨(Prod.fst ⁻¹' V ∪ {w | 0 < w.2.2.1}) \ _,
      ((hV.preimage continuous_fst).union (isOpen_lt continuous_const (by fun_prop))).sdiff others.isClosed,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      have apart : T i b ∉ ⋃ j : {j // j ≠ i}, T j '' closedTube 1 := fun mem =>
        let ⟨j, a, ha, e⟩ := mem_iUnion.1 mem
        j.2 (disjoint j i a (closedTube_subset_tube one_lt_two ha) b hb e)
      rcases cases hb with lt | ⟨mem, mem'⟩
      · exact ⟨⟨.inr (rises i b lt).1, apart⟩, .inr (mem_region i ⟨hb.1, lt⟩)⟩
      · refine ⟨⟨.inl ?_, apart⟩, .inl ?_⟩ <;> rw [follows i b mem]
        exacts [(eq.subset ⟨_, mem', rfl⟩).1, ⟨_, (h₂.mem_exterior_iff mem').2 (exchange_mem mem).2.1, rfl⟩]
    · rintro _ ⟨⟨near, apart⟩, ⟨z, hz, rfl⟩ | ⟨j, b, hb, rfl⟩⟩
      · obtain ⟨a, ha, rfl⟩ := (Set.ext_iff.1 eq z).2 ⟨near.resolve_right (lt_irrefl (0 : ℝ)), hz.1⟩
        obtain ⟨mem, mem'⟩ := (cases ha).resolve_left (not_lt.2 ((h₂.mem_exterior_iff ha).1 hz))
        exact ⟨_, mem', by rw [follows i _ (exchange_mem mem), exchange_exchange mem]⟩
      · obtain rfl : j = i := by_contra fun ne => apart (mem_iUnion.2 ⟨⟨j, ne⟩, b, tube_subset_closedTube hb, rfl⟩)
        exact ⟨b, tube_mono one_le_two hb, rfl⟩
  refine ⟨P, T, φ, ⟨h₂, ⟨two_pos, fun i => ⟨?_, semilinear i⟩, disjoint⟩, ?_, fun i x y hx hy => ?_⟩, follows⟩
  · obtain ⟨g, cg, left⟩ := inverse i
    exact .of_inverse (cont i).continuousOn cg.continuousOn (mapsTo_image _ _) (by rintro _ ⟨b, hb, rfl⟩; rwa [left])
      (fun b _ => left b) (by rintro _ ⟨b, -, rfl⟩; rw [left]) (isOpen i)
  · have : exterior P T = φ '' exterior N S := Subset.antisymm (fun w hw => hw.1.resolve_right hw.2) <| by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨.inl ⟨z, hz, rfl⟩, fun ⟨i, b, hb, e⟩ => (rises i b hb.2).1.ne' (congrArg (·.2.2.1) e)⟩
    rw [this]
    exact .of_inverse (g := Prod.fst) (h₂.isSemilinear_iff.1 hN) (by semilinear)
      (by unfold φ; fun_prop) continuous_fst.continuousOn (mapsTo_image _ _)
      (by rintro _ ⟨z, hz, rfl⟩; exact hz) (fun _ _ => rfl) (by rintro _ ⟨z, -, rfl⟩; rfl)
  · rw [follows i (y, x) ⟨hy, hx.ge, hx.trans_le one_le_two⟩]
    simp only [exchange, hx, collarBase_eq hx, collar_one hy, φ]

/-- **Existence.** Surgery can be done so that it stays clear of any closed set that misses the spheres. -/
theorem IsFramed.exists_surgery (h : IsFramed N S) (hN : IsSemilinear N) (closed : IsClosed C) (sub : C ⊆ N \ core S) :
    ∃ (P : Set (Roomier E p q)) (φ : _), Surgery N S P C φ := by
  obtain ⟨S₁, same, framed⟩ :=
    (h.restrict (.diff closed) fun z hz => ⟨h.core_subset hz, fun mem => (sub mem).2 hz⟩).exists_framedAt
  obtain ⟨P, T, φ, glue, -⟩ := (framed.map (.inclusion (.diff closed))).exists_gluing hN
  refine ⟨P, φ, S₁, T, same, glue, fun z hz => ⟨(sub hz).1, ?_⟩⟩
  exact fun mem => (framed.embs.region_subset (closedTube_subset_tube (by norm_num)) mem).2 hz

end FourSphere
