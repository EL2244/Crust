import FourSphere.Surgery.Double
import FourSphere.Homology.Euler
import FourSphere.Triangulation.Bridge

/-!
# What the surgeries keep

Surgery on a closed manifold gives a closed manifold. Surgery on a 2-sphere and surgery on a circle exchange the same two
pieces in opposite directions, so together they keep the Euler characteristic.
-/
namespace FourSphere

open Set

variable {ι E F H : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [NormedAddCommGroup H] [NormedSpace ℝ H] [Coords H]
  {n p q : ℕ} {N C : Set E} {P : Set F} {φ : E → F}

theorem DisjointEmbs.euler_region {f : ι → H → E} {A K : Set H} (h : DisjointEmbs f A N) (sub : K ⊆ A) (hK : IsSemilinear K)
    (compact : IsCompact K) : euler (region f K) = Nat.card ι * euler K := by
  classical
  have := Fintype.ofFinite ι
  have some (s : Finset ι) : euler (region (fun i : s => f i) K) = s.card * euler K := by
    induction s using Finset.induction_on with
    | empty => simpa [region] using euler_empty
    | insert i s new ih =>
      have others : DisjointEmbs (fun i : s => f i) A N :=
        ⟨fun i => h.emb i, fun i j a ha b hb e => Subtype.ext (h.disjoint i j a ha b hb e)⟩
      have cont := (h.emb i).continuousOn.mono sub
      have add := euler_union_add_inter (A := f i '' K) (by semilinear) (compact.image_of_continuousOn cont)
        (others.isSemilinear_region hK) (others.isCompact_region sub compact)
      have apart : f i '' K ∩ region (fun i : s => f i) K = ∅ := eq_empty_of_forall_notMem
        fun _ ⟨⟨a, ha, e⟩, j, b, hb, e'⟩ => new (h.disjoint i j a (sub ha) b (sub hb) (e.trans e'.symm) ▸ j.2)
      rw [apart, euler_empty, add_zero, ih,
        euler_image hK compact (h.emb i).isSemilinear cont ((h.emb i).injOn.mono sub)] at add
      rw [show region (fun j : (insert i s : Finset ι) => f j) K = f i '' K ∪ region (fun i : s => f i) K by
        ext; simp [region], add, Finset.card_insert_of_notMem new]
      push_cast; ring
  simpa [region] using some Finset.univ

section
variable {S : ι → R p × R q → E} {T : ι → R q × R p → F}

/-- The boundary of the tube of radius 1. -/
def rim : Set (R p × R q) := {a | ‖a.1‖ = 1 ∧ ‖a.2‖ = 1}

omit [Finite ι] in
theorem FramedAt.exterior_union (h : FramedAt N S 2) : exterior N S ∪ region S (closedTube 1) = N :=
  Subset.antisymm (union_subset (fun _ hz => hz.1) (h.embs.region_subset (closedTube_subset_tube one_lt_two))) fun z hz =>
    (em (z ∈ region S (tube 1))).symm.imp (And.intro hz) fun mem => region_mono tube_subset_closedTube mem

omit [Finite ι] in
theorem FramedAt.isCompact_exterior (h : FramedAt N S 2) (compact : IsCompact N) : IsCompact (exterior N S) :=
  compact.of_isClosed_subset ((h.embs.isOpenIn_region (isOpenIn_tube one_le_two)).isClosed_diff compact.isClosed)
    fun _ hz => hz.1

theorem FramedAt.euler_eq (h : FramedAt N S 2) (hX : IsSemilinear (exterior N S)) (compact : IsCompact N) :
    euler N + euler (region S rim) = euler (exterior N S) + Nat.card ι * euler (closedTube 1 : Set (R p × R q)) := by
  have small := closedTube_subset_tube (p := p) (q := q) one_lt_two
  have hK : IsSemilinear (closedTube 1 : Set (R p × R q)) := by semilinear
  have inter : exterior N S ∩ region S (closedTube 1) = region S rim := Subset.antisymm
    (by rintro _ ⟨mem, i, a, ha, rfl⟩; exact mem_region i ⟨ha.1, ha.2.antisymm ((h.mem_exterior_iff (small ha)).1 mem)⟩)
    (by rintro _ ⟨i, a, ha, rfl⟩; exact ⟨h.seam_mem i ha.1 ha.2, mem_region i ⟨ha.1, ha.2.le⟩⟩)
  simpa only [h.exterior_union, inter, h.embs.euler_region small hK isCompact_closedTube] using euler_union_add_inter hX
    (h.isCompact_exterior compact) (h.embs.isSemilinear_region hK) (h.embs.isCompact_region small isCompact_closedTube)

namespace Gluing

theorem isCompact (h : Gluing N S P T φ) (compact : IsCompact N) : IsCompact P := by
  rw [← h.target.exterior_union, ← h.equiv.image_eq]
  exact ((h.source.isCompact_exterior compact).image_of_continuousOn h.equiv.continuousOn).union
    (h.target.embs.isCompact_region (closedTube_subset_tube one_lt_two) isCompact_closedTube)

theorem euler_eq (h : Gluing N S P T φ) (compact : IsCompact N) :
    euler P + Nat.card ι * euler (closedTube 1 : Set (R p × R q)) =
      euler N + Nat.card ι * euler (closedTube 1 : Set (R q × R p)) := by
  have same {X} (sub : X ⊆ exterior N S) (hX) (cX) :=
    euler_image hX cX h.equiv.isSemilinear (h.equiv.continuousOn.mono sub) (h.equiv.injOn.mono sub)
  have exteriors := same Subset.rfl h.equiv.source (h.source.isCompact_exterior compact)
  have rims := same (X := region S rim) (by rintro _ ⟨i, a, ha, rfl⟩; exact h.source.seam_mem i ha.1 ha.2)
    (h.source.embs.isSemilinear_region (by semilinear))
    (h.source.embs.isCompact_region (fun a ha => ⟨ha.1, ha.2.trans_lt one_lt_two⟩)
      (by simpa [rim, Set.prod, SProd.sprod] using (isCompact_sphere (0 : R p) 1).prod (isCompact_sphere (0 : R q) 1)))
  have image : φ '' region S rim = region T rim := Subset.antisymm
    (by rintro _ ⟨_, ⟨i, a, ha, rfl⟩, rfl⟩; exact ⟨i, a.swap, ha.symm, (h.seam i _ _ ha.1 ha.2).symm⟩)
    (by rintro _ ⟨i, a, ha, rfl⟩; exact ⟨_, ⟨i, a.swap, ha.symm, rfl⟩, h.seam i _ _ ha.2 ha.1⟩)
  rw [h.equiv.image_eq] at exteriors
  rw [image] at rims
  linarith [h.source.euler_eq h.equiv.source compact, h.target.euler_eq h.equiv.target (h.isCompact compact)]

theorem isPLManifold (h : Gluing N S P T φ) (hN : IsPLManifold n N) (new : ι → IsPLManifold n (tube 2 : Set (R q × R p))) :
    IsPLManifold n P := by
  intro w hw
  by_cases mem : w ∈ region T (tube 2)
  · obtain ⟨i, a, ha, rfl⟩ := mem
    obtain ⟨χ, chart, rfl⟩ := new i a ha
    exact ⟨_, (h.target.emb i).isChart (by semilinear) chart, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h.equiv.image_eq.symm.subset ⟨hw, fun bad => mem (region_mono (tube_mono one_le_two) bad)⟩
  have small := closedTube_subset_tube (p := p) (q := q) one_lt_two
  have := h.source.isSemilinear_iff.2 h.equiv.source
  have hV : IsSemilinear (N \ region S (closedTube 1)) := by semilinear
  obtain ⟨χ, chart, rfl⟩ := (IsPLEmb.inclusion (.diff (h.source.embs.isCompact_region small isCompact_closedTube).isClosed))
    |>.isPLManifold hV hN z ⟨hz.1, by
      rintro ⟨i, a, ha, rfl⟩
      have one := ha.2.antisymm ((h.source.mem_exterior_iff (small ha)).1 hz)
      exact mem ⟨i, a.swap, ⟨one, ha.1.trans_lt one_lt_two⟩, (h.seam i _ _ ha.1 one).symm⟩⟩
  exact ⟨_, h.isPLEmb.isChart hV chart, rfl⟩

end Gluing

end

namespace DoubleSurgery

variable {S : ι → R 3 × R 2 → E} {T : ι → R 2 × R 3 → E} (h : DoubleSurgery N S T P C φ)
include h

theorem isCompact (compact : IsCompact N) : IsCompact P := by
  obtain ⟨-, _, _, _, ⟨_, _, -, first, -⟩, ⟨_, _, -, second, -⟩, -⟩ := h
  exact second.isCompact (first.isCompact compact)

theorem euler_eq (compact : IsCompact N) : euler P = euler N := by
  obtain ⟨-, _, _, _, ⟨_, _, -, first, -⟩, ⟨_, _, -, second, -⟩, -⟩ := h
  linarith [first.euler_eq compact, second.euler_eq (first.isCompact compact)]

theorem isPLManifold (hN : IsPLManifold n N) : IsPLManifold n P := by
  obtain ⟨framed, _, _, _, ⟨_, _, -, first, -⟩, ⟨_, _, -, second, -⟩, -⟩ := h
  obtain ⟨_, -, wide⟩ := framed.exists_framedAt
  -- both kinds of tube are manifolds, since both are open subsets of `N`
  exact second.isPLManifold
    (first.isPLManifold hN fun i => ((wide.mono two_pos (by norm_num)).emb i).isPLManifold (by semilinear) hN)
    fun i => (first.source.emb i).isPLManifold (by semilinear) hN

end DoubleSurgery

end FourSphere
