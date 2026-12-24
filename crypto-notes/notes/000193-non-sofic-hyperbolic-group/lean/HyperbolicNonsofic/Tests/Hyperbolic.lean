import HyperbolicNonsofic.Hyperbolicity
import HyperbolicNonsofic.Statements

/-!
# Tests of the definition of hyperbolicity

It agrees with the definition by slim triangles, does not depend on the generators, and holds for free groups of finite
rank but not for `ℤ²`. The main theorems do not use this file.
-/

namespace HyperbolicNonsofic

open SimpleGraph

theorem hyperbolic_iff_slim_triangles : HyperbolicIffSlimTriangles := by
  intro V G connected
  have vertices {x y v} (p : G.Walk x y) : v ∈ Set.range p.getVert ↔ v ∈ p.support := by
    rw [p.range_getVert_eq_range_support_getElem, Set.range_list_get, Set.mem_ofPred_eq]
  have reverse {x y} {p : G.Walk x y} (hp : p.length = G.dist x y) : p.reverse.length = G.dist y x := by
    rw [Walk.length_reverse, hp, G.dist_comm]
  refine ⟨fun hyperbolic => ?_, fun ⟨δ, slim⟩ => ?_⟩
  · obtain ⟨δ, slim⟩ := hyperbolic.slim
    refine ⟨δ, fun x y z a b c ha hb hc => ?_⟩
    simpa only [Set.mem_union, vertices, Walk.support_reverse, List.mem_reverse, List.mem_append, or_comm] using
      slim (isGraphGeodesic_getVert ha) (isGraphGeodesic_getVert (reverse hc)) (isGraphGeodesic_getVert (reverse hb))
  · choose p hp using connected.exists_walk_length_eq_dist
    refine isHyperbolic_of_slim connected (fun x y => isGraphGeodesic_getVert (hp x y)) (δ := δ) fun x y z => ?_
    simpa only [Set.mem_union, vertices, Walk.support_reverse, List.mem_reverse, List.mem_append, or_comm] using
      slim x y z _ _ _ (hp x y) (reverse (hp z y)) (reverse (hp x z))

theorem hyperbolic_for_all_generators : HyperbolicForAllGenerators := fun _ _ => WordHyperbolic.isHyperbolic

/-! ## Free groups -/

/-- A tree is hyperbolic. Here each vertex has an address, which is a list, and the edges add or remove its head. -/
theorem isHyperbolic_of_addresses {V α : Type} {G : SimpleGraph V} (connected : G.Connected) {o : V}
    {address : V → List α} {parent : V → V} (injective : address.Injective) (root : address o = [])
    (tail : ∀ v, address (parent v) = (address v).tail) (step : ∀ v, G.dist v (parent v) ≤ 1)
    (edges : ∀ u v, G.Adj u v → ∃ a, address v = a :: address u ∨ address u = a :: address v) : IsHyperbolic G := by
  have length_le {u v} (p : G.Walk u v) : (address v).length ≤ (address u).length + p.length := by
    induction p with
    | nil => exact le_rfl
    | cons adj _ ih => obtain ⟨a, e | e⟩ := edges _ _ adj <;> simp [e] at ih ⊢ <;> omega
  have depth (v) : G.dist o v = (address v).length := by
    obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist o v
    refine le_antisymm ?_ (by simpa [root, hp] using length_le p)
    clear hp p
    induction e : address v generalizing v with
    | nil => simp [injective (e.trans root.symm)]
    | cons a l ih =>
      exact connected.dist_triangle.trans
        (add_le_add (ih (parent v) (by simp [tail, e])) (G.dist_comm.trans_le (step v)))
  have not_level {u v} (adj : G.Adj u v) : G.dist o u ≠ G.dist o v := by
    obtain ⟨a, e | e⟩ := edges u v adj <;> simp [depth, e]
  refine isHyperbolic_of_contraction connected o parent 0 step (by simp [depth, tail]) (fun u v adj lower => ?_)
    (fun _ _ adj level => (not_level adj level).elim) fun _ _ _ adj _ level => (not_level adj level).elim
  obtain ⟨a, e | e⟩ := edges u v adj
  · simp [show parent v = u from injective (by simp [tail, e])]
  · simp only [depth, e, List.length_cons] at lower
    omega

open FreeGroup in
/-- The Cayley graph of a free group is a tree, in which the address of `g` is the reduced word of `g⁻¹`. -/
theorem wordHyperbolic_freeGroup (α : Type) [Fintype α] : WordHyperbolic (FreeGroup α) := by
  classical
  have generates : Subgroup.closure (Finset.univ.image (of (α := α)) : Set (FreeGroup α)) = ⊤ := by simp
  refine ⟨_, generates, isHyperbolic_of_addresses (mulCayley_connected_iff.2 generates) (o := 1)
    (address := fun g => g⁻¹.toWord) (parent := fun g => (mk g⁻¹.toWord.tail)⁻¹)
    (toWord_injective.comp inv_injective) (by simp) ?tail ?step ?edges⟩
  case tail =>
    intro g
    rw [inv_inv, toWord_mk]
    exact IsReduced.reduce_eq (List.IsChain.tail isReduced_toWord)
  case step =>
    intro g
    nth_rw 1 [← inv_inv g, ← mk_toWord (x := g⁻¹)]
    generalize g⁻¹.toWord = w
    match w with
    | [] => simp
    | (x, true) :: w =>
      rw [show mk ((x, true) :: w) = of x * mk w from rfl]
      exact mulCayley_dist_le_one (Finset.mem_image.2 ⟨x, Finset.mem_univ x, by simp only [List.tail_cons]; group⟩)
    | (x, false) :: w =>
      rw [show mk ((x, false) :: w) = (of x)⁻¹ * mk w from rfl, SimpleGraph.dist_comm]
      exact mulCayley_dist_le_one (Finset.mem_image.2 ⟨x, Finset.mem_univ x, by simp only [List.tail_cons]; group⟩)
  case edges =>
    have edge {g h : FreeGroup α} (mem : g⁻¹ * h ∈ Finset.univ.image of) :
        ∃ a, h⁻¹.toWord = a :: g⁻¹.toWord ∨ g⁻¹.toWord = a :: h⁻¹.toWord := by
      obtain ⟨x, -, e⟩ := Finset.mem_image.1 mem
      rw [eq_mul_inv_of_mul_eq e.symm, toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord]
      obtain _ | ⟨a, w⟩ := h⁻¹.toWord
      · exact ⟨_, .inr rfl⟩
      · dsimp only
        split_ifs
        exacts [⟨_, .inl rfl⟩, ⟨_, .inr rfl⟩]
    exact fun g h adj => ((mulCayley_adj ..).1 adj).2.elim edge fun mem => (edge mem).imp fun _ => Or.symm

/-! ## The plane -/

open Multiplicative in
/-- The corners of a large square violate the four-point condition: its diagonals are twice as long as its sides. -/
theorem not_wordHyperbolic_plane : ¬ WordHyperbolic (Multiplicative (ℤ × ℤ)) := by
  classical
  intro hyperbolic
  let s : Multiplicative (ℤ × ℤ) := ofAdd (1, 0)
  let t : Multiplicative (ℤ × ℤ) := ofAdd (0, 1)
  have generates : Subgroup.closure (({s, t} : Finset _) : Set (Multiplicative (ℤ × ℤ))) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun g => ?_
    rw [show g = s ^ g.toAdd.1 * t ^ g.toAdd.2 from toAdd.injective (by simp [s, t])]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) (zpow_mem (Subgroup.subset_closure (by simp)) _)
  obtain ⟨connected, δ, four⟩ : IsHyperbolic (mulCayley {s, t}) := by simpa using hyperbolic.isHyperbolic _ generates
  have side (g) {u} (hu : u ∈ ({s, t} : Set _)) (n : ℕ) : (mulCayley {s, t}).dist g (g * u ^ n) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact connected.dist_triangle.trans (add_le_add ih (mulCayley_dist_le_one (by rwa [inv_mul_cancel_left])))
  have taxicab (g h) :
      (g.toAdd.1 - h.toAdd.1).natAbs + (g.toAdd.2 - h.toAdd.2).natAbs ≤ (mulCayley {s, t}).dist g h := by
    obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist g h
    rw [← hp]
    clear hp
    induction p with
    | nil => simp
    | cons adj _ ih =>
      have := ((mulCayley_adj ..).1 adj).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd,
        s, t, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this
      rw [Walk.length_cons]
      omega
  have square := four 1 (s ^ (δ + 1) * t ^ (δ + 1)) (s ^ (δ + 1)) (t ^ (δ + 1))
  have diagonal := taxicab 1 (s ^ (δ + 1) * t ^ (δ + 1))
  have diagonal' := taxicab (s ^ (δ + 1)) (t ^ (δ + 1))
  have bottom := side 1 (u := s) (by simp) (δ + 1)
  have left := side 1 (u := t) (by simp) (δ + 1)
  have top := side (t ^ (δ + 1)) (u := s) (by simp) (δ + 1)
  have right := side (s ^ (δ + 1)) (u := t) (by simp) (δ + 1)
  have coordinates (n : ℕ) : (s ^ n).toAdd = (↑n, 0) ∧ (t ^ n).toAdd = (0, ↑n) := by simp [s, t]
  rw [one_mul] at bottom left
  rw [SimpleGraph.dist_comm] at top right
  rw [mul_comm] at top
  simp only [toAdd_mul, toAdd_one, coordinates, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    at diagonal diagonal'
  omega

theorem hyperbolic_examples : HyperbolicExamples := ⟨fun _ => wordHyperbolic_freeGroup _, not_wordHyperbolic_plane⟩

end HyperbolicNonsofic
