import AESIndependence.Blocks.Flips

/-!
# Generating the linear and the affine group

The transvections generate the linear group. If `H` can add any linear function of block `j` to block `i`, and of block
`k` to block `j`, then commutators let it add those of `k` to `i`. So a strongly connected set of arcs gives all
transvections.
-/

noncomputable section
namespace AESIndependence
open Equiv Module Relation

variable {V X Y ι : Type} [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {H : Subgroup (Perm V)}

/-- `H` contains every map that adds a linear function of the part `e'` of the state to the part `e`. -/
def Feeds (H : Subgroup (Perm V)) (e e' : V →+ V) : Prop := ∀ A : V →+ V, ∃ g ∈ H, ∀ v, g v = v + e (A (e' v))

theorem feeds_of_le {x : Block V X} {y : Block V Y} (hxy : x.Disjoint y) (h : linearShears x y ≤ H) :
    Feeds H x.part y.part := fun A =>
  let L := x.proj.comp (A.comp y.incl)
  ⟨_, h (shear_mem (𝓕 := linearFunctions X y) ⟨L, fun _ => rfl⟩ (hxy.ignores L)), fun _ => rfl⟩

/-- The maps `e i` cut the state into disjoint parts, none of which is empty. -/
structure IsPartition [Fintype ι] (e : ι → V →+ V) : Prop where
  sum : ∀ v, ∑ i, e i v = v
  disjoint : ∀ i j, i ≠ j → ∀ v, e i (e j v) = 0
  nonempty : ∀ i, ∃ v, e i v ≠ 0

theorem IsPartition.idem [Fintype ι] {e : ι → V →+ V} (he : IsPartition e) (i : ι) (v : V) : e i (e i v) = e i v :=
  (Fintype.sum_eq_single i fun j h => he.disjoint j i h v).symm.trans (he.sum _)

theorem Block.exists_part_ne_zero [Nontrivial X] (x : Block V X) : ∃ v, x.part v ≠ 0 :=
  let ⟨a, ha⟩ := exists_ne (0 : X); ⟨x.incl a, by simpa using ha⟩

theorem addKey_mem_affineShears {x : Block V X} (y : Block V Y) (a : X) : addKey (x.incl a) ∈ affineShears x y :=
  ⟨fun _ => a, ⟨0, a, by simp⟩, fun _ _ => rfl, fun _ => rfl⟩

variable [Module (ZMod 2) V]

/-! ## All transvections in one direction -/

/-- `H` contains every transvection in the direction `u`. -/
def HasTransvections (H : Subgroup (Perm V)) (u : V) : Prop := ∀ φ : Dual (ZMod 2) V, φ u = 0 → Flips H u φ

/-- A transvection in the direction `w` turns the direction `u` into `u + w`. -/
theorem HasTransvections.add {u w : V} (hu : HasTransvections H u) (hw : HasTransvections H w) :
    HasTransvections H (u + w) := by
  obtain rfl | nonzero := eq_or_ne u 0
  · rwa [zero_add]
  obtain rfl | ne := eq_or_ne u w
  · rw [ZModModule.add_self]; exact fun _ _ => .zero_left
  obtain ⟨μ, μu, μw⟩ := Binary.exists_form nonzero ne
  obtain ⟨g, hg, e⟩ := hw μ μw
  have linear := transvection_linear e
  rw [show u + w = g u by rw [e, μu, one_smul]]
  exact fun φ h => .conj hg linear (hu (φ ∘ₗ (AddMonoidHom.mk' g linear).toZModLinearMap 2) h)

variable [Fintype V]

/-- The transvections generate the linear group. This is Dieudonné's theorem: over the bits there are no dilatations,
and no exceptional maps. -/
theorem linearGroup_le_of_transvections (all : ∀ u, HasTransvections H u) : linearGroup V ≤ H := fun g linear => by
  have generators : LinearEquiv.dilatransvections (ZMod 2) V ⊆ H.comap (MulAction.toPermHom (V ≃ₗ[ZMod 2] V) V) := by
    rintro d ⟨φ, u, hd⟩
    have value (v : V) : d v = v + φ v • u := LinearMap.congr_fun hd v
    have φu : φ u = 0 := (Binary.bit_cases (φ u)).elim id fun one => by
      rw [d.map_eq_zero_iff.1 (show d u = 0 by rw [value, one, one_smul, ZModModule.add_self]), map_zero]
    obtain ⟨τ, hτ, e⟩ := all u φ φu
    obtain rfl : τ = MulAction.toPerm d := Equiv.ext fun v => (e v).trans (value v).symm
    exact hτ
  let e : V ≃ₗ[ZMod 2] V := AddEquiv.toLinearEquiv ⟨g, linear⟩ (ZMod.map_smul _)
  have ordinary : ¬e.IsExceptional := fun ⟨_, ne, a, scalar⟩ => ne <| LinearEquiv.ext fun x => by
    rcases Binary.bit_cases a with rfl | rfl
    · obtain rfl : x = 0 := by simpa using scalar x
      simp
    · simpa using scalar x
  exact Subgroup.mul_subset (Subgroup.pow_subset (LinearEquiv.transvections_subset_dilatransvections.trans generators))
    generators (LinearEquiv.mem_transvections_pow_mul_dilatransvections_of_not_isExceptional ordinary)

/-! ## Strongly connected arcs -/

/-- **Lemma 8.8(a).** The groups that add linear functions along the arcs of a strongly connected digraph on the blocks
generate the linear group. -/
theorem linearGroup_le [Fintype ι] {e : ι → V →+ V} (he : IsPartition e)
    (connected : ∀ i j, TransGen (fun i j => Feeds H (e i) (e j)) i j) : linearGroup V ≤ H := by
  have arc {i j : ι} (h : Feeds H (e i) (e j)) (u : V) (φ : Dual (ZMod 2) V) : Flips H (e i u) fun v => φ (e j v) :=
    (h (.mk' (fun v => φ v • u) (by simp [add_smul]))).imp fun g hg =>
      ⟨hg.1, fun v => (hg.2 v).trans (congrArg _ (ZMod.map_smul _ _ _))⟩
  have path (i k : ι) (u : V) : ∀ φ : Dual (ZMod 2) V, φ (e k (e i u)) = 0 → Flips H (e i u) fun v => φ (e k v) := by
    induction connected i k with
    | single h => exact fun φ _ => arc h u φ
    | @tail j k _ last ih =>
      intro φ hφ
      obtain rfl | ne := eq_or_ne j i
      · exact arc last u φ
      obtain ⟨w, hw⟩ := he.nonempty j
      obtain ⟨μ, hμ⟩ := Projective.exists_dual_eq_one (ZMod 2) hw
      refine ((ih μ (by rw [he.disjoint j i ne, map_zero])).commutator (arc last w φ) (by simp [hφ])).congr fun v => ?_
      simp only [map_add, he.idem, hμ]
      rw [add_comm _ (1 : ZMod 2), Binary.add_cancel, mul_one]
  have block (i : ι) (u : V) : HasTransvections H (e i u) := fun φ hφ =>
    (Flips.sum .univ fun k => path i k u φ (by
      obtain rfl | ne := eq_or_ne k i
      · rwa [he.idem]
      · rw [he.disjoint k i ne, map_zero])).congr fun v => by rw [← map_sum, he.sum]
  refine linearGroup_le_of_transvections fun u => he.sum u ▸ ?_
  exact Finset.sum_induction _ (HasTransvections H) (fun _ _ => .add) (fun _ _ => .zero_left) fun i _ => block i u

omit [Fintype V] in
/-- The linear group and one key generate the affine group. -/
theorem affineGroup_le (linear : linearGroup V ≤ H) {u : V} (hu : u ≠ 0) (key : addKey u ∈ H) : affineGroup V ≤ H := by
  refine sup_le ?_ linear
  rintro _ ⟨w, rfl⟩
  obtain rfl | hw := eq_or_ne w 0
  · simp
  obtain ⟨g, hg, rfl⟩ := exists_linear_apply_eq hu hw
  have slide : addKey (g u) * g = g * addKey u := Equiv.ext fun v => (hg v u).symm
  exact (H.mul_mem_cancel_right (linear hg)).1 (slide ▸ mul_mem (linear hg) key)

end AESIndependence
