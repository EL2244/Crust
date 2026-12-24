import FourSphere.Homology.Chains
import FourSphere.Homology.Potentials
import FourSphere.Homology.Simplices

/-!
# Homology in dimensions 0 and 1

A connected complex with a perfect fundamental group has no reduced homology in these dimensions.
-/
namespace FourSphere.Homology

open Finset

variable {A N : Type} [CommRing A] [AddCommGroup N] {K : SimplicialComplex} {u v w : ℕ}

theorem coboundary_vertex (f : Finset ℕ → N) : coboundary f {v} = f ∅ :=
  (coboundary_insert (σ := ∅) f (by simp)).trans (sub_zero _)

theorem coboundary_edge (f : Finset ℕ → N) (h : u < v) : coboundary f {u, v} = f {v} - f {u} := by
  rw [coboundary_insert f (by simpa), coboundary_vertex]
  rfl

theorem coboundary_triangle (f : Finset ℕ → N) (h : u < v) (h' : v < w) :
    coboundary f {u, v, w} = f {v, w} - (f {u, w} - f {u, v}) := by
  rw [coboundary_insert f (by simp [h, h.trans h']), coboundary_edge _ h']

/-- The boundary of a vertex is the empty face. -/
theorem exists_boundary_eq_one (ne : K.space.Nonempty) : ∃ c : Finset ℕ → A, boundary K 0 c ∅ = 1 := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨v, hv⟩ := support_nonempty hx
  have vertex : {v} ∈ level K 1 := mem_level.2 ⟨K.down_closed _ (support_mem_faces hx) _ (singleton_subset_iff.2 hv), rfl⟩
  exact ⟨fun τ => if τ = {v} then 1 else 0, by simp [boundary_apply, vertex, incidence, coboundary_vertex]⟩

theorem acyclic_zero (connected : IsPathConnected K.space) : Acyclic K A 0 := by
  refine acyclic_of_cocycles fun N _ f cocycle => ?_
  have edge {σ u v} (hσ : σ ∈ K.faces) (hu : u ∈ σ) (hv : v ∈ σ) (lt : u < v) : f {v} = f {u} := by
    rw [← sub_eq_zero, ← coboundary_edge f lt]
    exact cocycle _ (mem_level.2 ⟨K.down_closed σ hσ _ (by simp [insert_subset_iff, *]), card_pair lt.ne⟩)
  choose! vertex mem using fun x (hx : x ∈ K.space) => support_nonempty hx
  obtain ⟨x, hx⟩ := connected.nonempty
  refine ⟨fun _ => f {vertex x}, fun τ hτ => ?_⟩
  obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_level.1 hτ).2
  have hv := barycentre_mem_simplex (singleton_nonempty v)
  have space := simplex_subset_space (mem_level.1 hτ).1 hv
  rw [coboundary_vertex, ← mem_singleton.1 (support_subset hv (mem _ space))]
  refine eq_of_isPreconnected (fun x => f {vertex x}) connected.isConnected.2 Set.Subset.rfl space hx fun a ha b hb le => ?_
  rcases lt_trichotomy (vertex a) (vertex b) with h | h | h
  · exact (edge (support_mem_faces hb) (le (mem a ha)) (mem b hb) h).symm
  · rw [h]
  · exact edge (support_mem_faces hb) (mem b hb) (le (mem a ha)) h

theorem acyclic_one (potentials : HasPotentials K.space) : Acyclic K A 1 := by
  refine acyclic_of_cocycles fun N _ f cocycle => ?_
  -- the cocycle on directed edges
  let d (u v : ℕ) : N := (if u < v then f {u, v} else 0) - if v < u then f {v, u} else 0
  have add {σ u v w} (hσ : σ ∈ K.faces) (hu : u ∈ σ) (hv : v ∈ σ) (hw : w ∈ σ) : d u w - d u v = d v w := by
    have sorted {u v w} (hu : u ∈ σ) (hv : v ∈ σ) (hw : w ∈ σ) (h : u < v) (h' : v < w) :
        f {v, w} = f {u, w} - f {u, v} := by
      rw [← sub_eq_zero, ← coboundary_triangle f h h']
      exact cocycle _ (mem_level.2 ⟨K.down_closed σ hσ _ (by simp [insert_subset_iff, hu, hv, hw]),
        card_eq_three.2 ⟨u, v, w, h.ne, (h.trans h').ne, h'.ne, rfl⟩⟩)
    obtain ⟨a, ha, least⟩ := σ.exists_min_image id ⟨u, hu⟩
    have from_least {u v} (hu : u ∈ σ) (hv : v ∈ σ) : d u v = d a v - d a u := by
      have key {u v} (hu : u ∈ σ) (hv : v ∈ σ) (h : u < v) : d u v = d a v - d a u := by
        rcases (show a ≤ u from least u hu).eq_or_lt with rfl | lt
        · simp [d]
        · simp [d, h, lt, lt.trans h, h.not_gt, lt.not_gt, (lt.trans h).not_gt, sorted ha hu hv lt h]
      rcases lt_trichotomy u v with h | rfl | h
      · exact key hu hv h
      · simp [d]
      · rw [← neg_sub, ← key hv hu h, neg_sub]
    rw [from_least hu hw, from_least hu hv, from_least hv hw, sub_sub_sub_cancel_right]
  choose! vertex mem using fun x (hx : x ∈ K.space) => support_nonempty hx
  obtain ⟨g, hg⟩ := potentials.glue (U := fun v => openStar {v}) (fun _ => isOpen_openStar)
    (fun x hx => ⟨vertex x, (mem_openStar hx).2 (singleton_subset_iff.2 (mem x hx))⟩) (fun v x => d v (vertex x))
    fun u v x hx hu hv => ⟨openStar (support x), isOpen_openStar, (mem_openStar hx).2 subset_rfl, fun y hy near => by
      rw [mem_openStar hx, singleton_subset_iff] at hu hv
      rw [mem_openStar hy] at near
      rw [add (support_mem_faces hy) (near hu) (near (mem x hx)) (mem y hy),
        add (support_mem_faces hy) (near hv) (near (mem x hx)) (mem y hy)]⟩
  refine ⟨g ∘ barycentre, fun τ hτ => ?_⟩
  obtain ⟨face, two⟩ := mem_level.1 hτ
  obtain ⟨u, v, lt, rfl⟩ : ∃ u v, u < v ∧ τ = {u, v} := by
    obtain ⟨u, v, ne, rfl⟩ := card_eq_two.1 two
    exact (lt_or_gt_of_ne ne).elim (⟨u, v, ·, rfl⟩) (⟨v, u, ·, pair_comm u v⟩)
  have middle := barycentre_mem_simplex (insert_nonempty u {v})
  -- Go from each end of the edge to its midpoint.
  have half {w} (hw : w ∈ ({u, v} : Finset ℕ)) :
      g (barycentre {u, v}) - g (barycentre {w}) = d w (vertex (barycentre {u, v})) := by
    have start := barycentre_mem_simplex (singleton_nonempty w)
    have inside := simplex_mono (singleton_subset_iff.2 hw) start
    rw [hg w ((joinedIn_barycentre (singleton_nonempty w) (singleton_subset_iff.2 hw)).mono fun _ h => ⟨h.1, _, face, h.2⟩),
      mem_singleton.1 (support_subset start (mem _ ⟨_, face, inside⟩)), show d w w = 0 from sub_self _, sub_zero]
  have hm := support_subset middle (mem _ ⟨_, face, middle⟩)
  rw [coboundary_edge _ lt, ← sub_sub_sub_cancel_left _ _ (g (barycentre {u, v})), Function.comp_apply,
    Function.comp_apply, half (by simp), half (by simp),
    ← add (u := u) (v := v) face (by simp) (by simp) hm, sub_sub_cancel]
  simp [d, lt, lt.not_gt]

end FourSphere.Homology
