import Shared.Algebra.Groups.FreeGroup
import TwoRelators.Definitions.Presentations
import TwoRelators.Topology.PresentationComplex.Paths

/-!
# The rose

The rose has one circle for each generator `g`, divided into three edges by the vertices `0`, `2g + 1` and `2g + 2`. Its
fundamental group is free: the holonomies of a cocycle around the circles can be prescribed at will, and they are all trivial
if and only if the cocycle is a coboundary.
-/

namespace TwoRelators.Triangulation

open FreeGroup (evalWord)

variable {G : Type} [Group G] {k g v : ℕ} {c : ℕ → ℕ → G} {s : Finset ℕ}

/-- The three edges of the circle for the generator `g`. -/
def petal (g : ℕ) : Finset (Finset ℕ) := {{0, 2 * g + 1}, {2 * g + 1, 2 * g + 2}, {2 * g + 2, 0}}

/-- The wedge of `k` circles. -/
def rose (k : ℕ) : FiniteComplex := generatedBy ((Finset.range k).biUnion petal)

/-! ## Its faces -/

theorem mem_rose : s ∈ (rose k).faces ↔
    s.Nonempty ∧ ∃ g < k, s ⊆ {0, 2 * g + 1} ∨ s ⊆ {2 * g + 1, 2 * g + 2} ∨ s ⊆ {2 * g + 2, 0} := by
  simp only [rose, mem_generatedBy, Finset.mem_biUnion, Finset.mem_range, petal, Finset.mem_insert, Finset.mem_singleton]
  aesop

theorem petal_mem (h : g < k) :
    {0, 2 * g + 1} ∈ (rose k).faces ∧ {2 * g + 1, 2 * g + 2} ∈ (rose k).faces ∧ {2 * g + 2, 0} ∈ (rose k).faces := by
  refine ⟨?_, ?_, ?_⟩ <;> exact mem_rose.2 ⟨by simp, g, h, by simp⟩

theorem card_le_of_mem_rose (h : s ∈ (rose k).faces) : s.card ≤ 2 := by
  obtain ⟨-, g, -, h | h | h⟩ := mem_rose.1 h <;> exact (Finset.card_le_card h).trans Finset.card_le_two

theorem isConnectedTo_rose (hk : 0 < k) : (rose k).IsConnectedTo 0 := by
  refine ⟨mem_rose.2 ⟨by simp, 0, hk, by simp⟩, fun v hv => ?_⟩
  obtain ⟨-, g, hg, h⟩ := mem_rose.1 hv
  obtain ⟨first, second, -⟩ := petal_mem hg
  obtain rfl | rfl | rfl : v = 0 ∨ v = 2 * g + 1 ∨ v = 2 * g + 2 := by simp at h; omega
  exacts [.refl, .single first, .tail (.single first) second]

/-- The rose has `2k + 1` vertices and `3k` edges. -/
theorem eulerCharacteristic_rose (k : ℕ) : eulerCharacteristic (rose k) ≤ 1 - k := by
  have vertices : facesOfCard (rose k) 1 ⊆ (Finset.range (2 * k + 1)).image ({·}) := fun s hs => by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (mem_facesOfCard.1 hs).2
    obtain ⟨-, g, hg, h⟩ := mem_rose.1 (mem_facesOfCard.1 hs).1
    simp at h ⊢
    omega
  let edge (p : Fin k × Fin 3) : Finset ℕ := ![{0, 2 * p.1.1 + 1}, {2 * p.1.1 + 1, 2 * p.1.1 + 2}, {2 * p.1.1 + 2, 0}] p.2
  have edges := Finset.card_le_card_of_injOn (s := Finset.univ) (t := facesOfCard (rose k) 2) edge
    (by rintro ⟨g, a⟩ -; fin_cases a <;> simp [edge, petal_mem g.2])
    (by
      rintro ⟨g, a⟩ - ⟨g', b⟩ - h
      rw [← Finset.coe_inj] at h
      fin_cases a <;> fin_cases b <;> simp [edge, Set.pair_eq_pair_iff] at h ⊢ <;> omega)
  have triangles : facesOfCard (rose k) 3 = ∅ :=
    Finset.filter_eq_empty_iff.2 fun s hs => by have := card_le_of_mem_rose (mem_faceFinset.1 hs); omega
  have := (Finset.card_le_card vertices).trans Finset.card_image_le
  simp [eulerCharacteristic, triangles] at this edges ⊢
  omega

/-! ## Its cocycles -/

/-- The holonomy around the circle for the generator `g`. -/
def around (c : ℕ → ℕ → G) (g : Fin k) : G := c 0 (2 * g + 1) * c (2 * g + 1) (2 * g + 2) * c (2 * g + 2) 0

/-- To prescribe the holonomy around a circle, write it on the middle edge. -/
theorem exists_cocycle_rose (x : Fin k → G) : ∃ c, (rose k).IsCocycle c ∧ around c = x := by
  let label (u v : ℕ) : G := if h : u % 2 = 1 ∧ v = u + 1 ∧ u / 2 < k then x ⟨u / 2, h.2.2⟩ else 1
  refine ⟨fun u v => label u v * (label v u)⁻¹, fun u v w h => ?_, funext fun g => ?_⟩
  · obtain rfl | rfl | rfl : u = v ∨ v = w ∨ u = w := by
      obtain ⟨-, g, -, h⟩ := mem_rose.1 h
      simp [Finset.insert_subset_iff] at h
      omega
    all_goals simp [mul_assoc]
  · simp [around, label, show (2 * g.val + 1) / 2 = g by omega]

theorem isCoboundary_rose_iff (hc : (rose k).IsCocycle c) : (rose k).IsCoboundary c ↔ ∀ g : Fin k, around c g = 1 := by
  refine ⟨fun ⟨b, hb⟩ g => by simp [around, hb, petal_mem g.2, mul_assoc], fun h => ?_⟩
  -- Every vertex is a neighbour of the base point, and takes the label of the edge that leads to it.
  refine ⟨c 0, fun u v hs => eq_inv_mul_iff_mul_eq.2 ?_⟩
  obtain ⟨-, g, hg, hs⟩ := mem_rose.1 hs
  obtain ⟨first, second, third⟩ := petal_mem hg
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
  obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ := hs
  · exact cocycle_mul hc first (by simp) hu hv
  · have via : ∀ u ∈ ({2 * g + 1, 2 * g + 2} : Finset ℕ), c 0 u = c 0 (2 * g + 1) * c (2 * g + 1) u := by
      simp [cocycle_self hc second, cocycle_swap hc third, eq_inv_of_mul_eq_one_left (h ⟨g, hg⟩)]
    rw [via u hu, via v hv, mul_assoc, cocycle_mul hc second (by simp) hu hv]
  · exact cocycle_mul hc third (by simp) hu hv

/-! ## Words as loops -/

/-- The path that goes around one circle for each letter of a word. -/
def wordPath (w : Word k) : List ℕ :=
  w.flatMap fun l => bif l.2 then [0, 2 * l.1.val + 1, 2 * l.1.val + 2] else [0, 2 * l.1.val + 2, 2 * l.1.val + 1]

theorem wordPath_start (w : Word k) : vertex (wordPath w) 0 = 0 := by obtain _ | ⟨⟨g, _ | _⟩, w⟩ := w <;> rfl

theorem wordPath_cons (l : Fin k × Bool) (w : Word k) : wordPath (l :: w) =
    (bif l.2 then [0, 2 * l.1.val + 1, 2 * l.1.val + 2] else [0, 2 * l.1.val + 2, 2 * l.1.val + 1]) ++ wordPath w := rfl

theorem isPath_wordPath : ∀ w : Word k, IsPath (rose k) (wordPath w)
  | [] => isPath_nil
  | (g, ε) :: w => by
    have back {u v : ℕ} (h : {u, v} ∈ (rose k).faces) : {v, u} ∈ (rose k).faces := Finset.pair_comm u v ▸ h
    obtain ⟨first, second, third⟩ := petal_mem g.2
    cases ε <;>
      simp [wordPath_cons, wordPath_start, isPath_wordPath w, first, second, third, back first, back second, back third]

theorem holonomy_wordPath (hc : (rose k).IsCocycle c) : ∀ w : Word k, holonomy c (wordPath w) = evalWord (around c) w
  | [] => rfl
  | (g, ε) :: w => by
    obtain ⟨first, second, third⟩ := petal_mem g.2
    cases ε <;> simp [wordPath_cons, wordPath_start, holonomy_wordPath hc w, around, mul_assoc, cocycle_swap hc first,
      cocycle_swap hc second, cocycle_swap hc third]

/-- The loop along which the disc of a relator is attached. For the empty relator it goes back and forth along one edge. -/
def relatorLoop (r : Word k) : List ℕ := if r = [] then [0, 1, 0, 1] else wordPath r

theorem isLoop_relatorLoop (hk : 0 < k) : ∀ r : Word k, IsLoop (rose k) (relatorLoop r)
  | [] => ⟨by simpa [relatorLoop, Finset.pair_comm 1 0] using (petal_mem hk).1, rfl, by simp [relatorLoop]⟩
  | (g, ε) :: r => by
    rw [relatorLoop, ite_eq_right (List.cons_ne_nil _ _)]
    exact ⟨isPath_wordPath _, wordPath_start _, by cases ε <;> simp [wordPath_cons]⟩

theorem holonomy_relatorLoop (hk : 0 < k) (hc : (rose k).IsCocycle c) :
    ∀ r : Word k, holonomy c (relatorLoop r) = evalWord (around c) r
  | [] => by simp [relatorLoop, show c 1 0 = (c 0 1)⁻¹ from cocycle_swap hc (petal_mem hk).1]
  | l :: r => by rw [relatorLoop, ite_eq_right (List.cons_ne_nil l r), holonomy_wordPath hc]

end TwoRelators.Triangulation
