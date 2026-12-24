import GraphIsomorphism.Halving.LargeFirst
import GraphIsomorphism.Halving.ThinCosets

/-!
# Five guesses halve the thickness (Theorem 12.1)

To answer a query, try all the images of five points. For each choice, find a coset of half the thickness that contains
the isomorphisms (`thin_coset`), and search it by Proposition 12.3 (`search`). These guesses multiply the price, but
only by `m ^ 5`.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise

section
variable {V C : Type}

theorem exists_take_ofFn (v : V) {n : ℕ} {u : List V} (le : u.length ≤ n) :
    ∃ t : Fin n → V, (List.ofFn t).take u.length = u :=
  ⟨fun i => u.getD i v, List.ext_getElem (by simpa using le) fun i _ h => by simp [h]⟩

/-- A configuration as a string on 7-tuples: the letter lists the colors of the initial segments. -/
def segments (χ : List V → C) (t : Fin 7 → V) : List C := (List.range 8).map fun l => χ ((List.ofFn t).take l)

theorem mem_configIsos_iff (v : V) {χ χ' : List V → C} {g : Perm V} :
    g ∈ configIsos 7 χ χ' ↔ ∀ t : Fin 7 → V, segments χ' (g • t) = segments χ t := by
  have map (t : Fin 7 → V) (l) : (List.ofFn (g • t)).take l = ((List.ofFn t).take l).map g := by
    rw [List.map_take, List.map_ofFn]
    rfl
  simp only [segments, List.map_inj_left, List.mem_range, map]
  refine ⟨fun h t l lt => h _ ((List.length_take_le ..).trans (by omega)), fun h u le => ?_⟩
  obtain ⟨t, eq⟩ := exists_take_ofFn v le
  exact eq ▸ h t u.length (by omega)

/-- One of the three cases applies to the coloring `c` and the point `v`. -/
def Splits [Fintype V] [DecidableEq V] [DecidableEq C] (h : ℕ) (c : V → V → C) (v : V) : Prop :=
  SmallClasses h c v ∨ ∃ z, Cliques h c (c v z) ∨ Coordinates h c (around c (c v z) v)

end

namespace Halving

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V C : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (C a)] {κ : ℕ} {t big small : α → ℕ} (S : Halving O e V κ t big small)

include S

omit [∀ a, DecidableEq (V a)] in
theorem four_le (a : α) : 4 ≤ (Fintype.card (V a) + 1) / 2 := by have := (S.sizes a).le; omega

/-- In Case 3, the thin coset is found by Proposition 12.3. The queries come from the rows, however many columns there
are. -/
theorem coordinates [∀ a, DecidableEq (C a)] {c c' : ∀ a, V a → V a → C a} {v v' : ∀ a, V a} {k : ∀ a, C a}
    (hc : PTime e c) (hc' : PTime e c') (hv : PTime e v) (hv' : PTime e v') (hk : PTime e k)
    (coords : ∀ a, Coordinates ((Fintype.card (V a) + 1) / 2) (c a) (around (c a) (k a) (v a))) :
    Finds O e (fun a => allowance (exponent κ + 236) 6 (Fintype.card (V a)) (big a) (small a))
      fun a => ThinCover ((Fintype.card (V a) + 1) / 2) (c a) (c' a) (v a) (v' a) := by
  have hV := S.points
  let D (a) := around (c a) (k a) (v a)
  have hD : PTime e D := by polytime
  let rows (a) := {g : Perm (V a) | g • D a = around (c' a) (k a) (v' a)}
  have hg : PTime e fun a => pick (rows a) := (PTime.mapsOnto hV hD (by polytime)).pick
  have hG : PTime e fun a => MulAction.stabilizer (Perm (V a)) (D a) := .of_coeSubgroup (.mapsOnto hV hD hD)
  have hI : PTime e fun a => matrixInstance (c a) (c' a) (D a) (pick (rows a)) := by polytime
  refine ⟨_, (S.large_first hV .self hI hD (fun a => ?_) (fun a => ?_)
    fun a => thickness_induced_le (S.four_le a) (coords a).1).map (g := fun a M => pick (rows a) • M)
      (hg.weaken.smulCoset .var),
    fun a => (coords a).thinCover (S.four_le a) fun g h => pick_mem (C := rows a) ⟨g, h⟩⟩
  · exact (Fintype.card_prod ..).trans_le ((pow_two _).ge.trans (Nat.pow_le_pow_right (S.sizes a).pos (by omega)))
  · exact youngType_rows (invariant_stabilizer _) fun p hp q hq => MulAction.mem_stabilizer_finset'.2 fun z hz => by
      rwa [Perm.smul_def, swap_apply_of_ne_of_ne (fun eq : z = p => hp (eq ▸ hz)) fun eq : z = q => hq (eq ▸ hz)]

/-- Once the guesses are made, a coset of half the thickness can be found. -/
theorem thin_coset [∀ a, DecidableEq (C a)] {c c' : ∀ a, V a → V a → C a} {v v' : ∀ a, V a} (hc : PTime e c)
    (hc' : PTime e c') (hv : PTime e v) (hv' : PTime e v')
    (splits : ∀ a, Splits ((Fintype.card (V a) + 1) / 2) (c a) (v a)) :
    Finds O e (fun a => allowance (exponent κ + 236) 6 (Fintype.card (V a)) (big a) (small a))
      fun a => ThinCover ((Fintype.card (V a) + 1) / 2) (c a) (c' a) (v a) (v' a) := by
  have hV := S.points
  have four := S.four_le
  -- Find the dominant color `k`, if there is one.
  obtain ⟨z, hz, cases⟩ := PDec.exists_ptime (p := fun a z => SmallClasses ((Fintype.card (V a) + 1) / 2) (c a) (v a) ∨
      Cliques ((Fintype.card (V a) + 1) / 2) (c a) (c a (v a) z) ∨
      Coordinates ((Fintype.card (V a) + 1) / 2) (c a) (around (c a) (c a (v a) z) (v a))) hV (by polytime)
    fun a => (splits a).elim (fun h => ⟨v a, .inl h⟩) (.imp fun _ => .inr)
  obtain ⟨k, hk, eq⟩ : ∃ k, PTime e k ∧ ∀ a, c a (v a) (z a) = k a :=
    ⟨fun a => c a (v a) (z a), by polytime, fun _ => rfl⟩
  simp only [eq] at cases
  -- Case 1: match the colors over `v`.
  refine .branch (fun a => SmallClasses ((Fintype.card (V a) + 1) / 2) (c a) (v a)) (by polytime)
    (Computes.finds (PTime.computes ?_) fun p => p.2.thinCover (four _)) ?_
  · polytime
  -- Case 2: map cliques to cliques.
  refine .branch (fun p => Cliques ((Fintype.card (V p.1) + 1) / 2) (c p.1) (k p.1)) (by polytime)
    (Computes.finds (PTime.computes ?_) fun p => p.2.thinCover (four _)) ?_
  · exact .mapsParts (by polytime) (by polytime) (by polytime) (fun _ => cliquesOf_cover) fun _ => cliquesOf_disjoint
  -- Case 3: use the neighbors of `v` as coordinates.
  exact ((S.restrict fun a => ¬SmallClasses ((Fintype.card (V a) + 1) / 2) (c a) (v a)).restrict
    fun p => ¬Cliques ((Fintype.card (V p.1) + 1) / 2) (c p.1) (k p.1)).coordinates hc.restrict.restrict
    hc'.restrict.restrict hv.restrict.restrict hv'.restrict.restrict hk.restrict.restrict
    fun p => ((cases _).resolve_left p.1.2).resolve_left p.2

variable {χ χ' : ∀ a, List (V a) → C a} (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2)
  (hχ' : PTime (ext e fun a => List (V a)) fun p => χ' p.1 p.2)

include hχ hχ'

/-- Searching a thin coset for the isomorphisms of the two configurations. -/
theorem search {M : ∀ a, Set (Perm (V a))} (hM : PTime e M)
    (thin : ∀ a, thickness (groupOf (M a)) ≤ (Fintype.card (V a) + 1) / 2) :
    Finds O e (fun a => allowance (exponent κ + 236) 6 (Fintype.card (V a)) (big a) (small a))
      fun a (D : Set (Perm (V a))) => D ⊆ configIsos 7 (χ a) (χ' a) ∧
        ∀ g ∈ configIsos 7 (χ a) (χ' a), g ∈ M a → g ∈ D := by
  have hV := S.points
  have act : PAct e V fun a => Fin 7 → V a := .pi (.const _) .self
  have hU : Listed e fun a => Fin 7 → V a := .piConst _ hV
  refine ⟨_, (S.large_first (I := fun a => ⟨groupOf (M a), .univ, fun p => segments (χ a) p.1,
      fun p => segments (χ' a) (pick (M a) • p.1)⟩) hU act (by polytime) (.univ hV) (fun a => by simp [pow_succ _ 7])
    (fun _ => youngType_univ invariant_univ) fun a => (isSection_induced ..).thickness_le.trans (thin a)).map
    (g := fun a D => pick (M a) • D) (by polytime), fun a => ?_⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (S.sizes a).pos
  refine ⟨fun g hg => (mem_configIsos_iff v).2 fun t => ?_, fun g hg mem =>
    mem_smul_iff.2 ⟨inv_mul_mem_groupOf (pick_mem ⟨g, mem⟩) mem, fun p _ => ?_⟩⟩
  · simpa [mul_smul] using (mem_smul_iff.1 hg).2 (t, v) (Finset.mem_univ _)
  · simpa [mul_smul] using (mem_configIsos_iff v).1 hg p.1

omit S hχ' in
/-- The five points whose images are to be guessed are found by trying all choices. -/
theorem exists_five_points [∀ a, DecidableEq (C a)] (hV : Listed e V) (query : ∀ a, IsQuery (χ a)) :
    ∃ (u : ∀ a, List (V a)) (v : ∀ a, V a), PTime e u ∧ PTime e v ∧
      (∀ a, (u a).length ≤ 4) ∧ ∀ a, Splits ((Fintype.card (V a) + 1) / 2) (fun p q => χ a (q :: p :: u a)) (v a) := by
  obtain ⟨s, hs, splits⟩ := PDec.exists_ptime (p := fun a (s : Fin 5 × V a × (Fin 4 → V a)) =>
      Splits ((Fintype.card (V a) + 1) / 2) (fun p q => χ a (q :: p :: (List.ofFn s.2.2).take s.1)) s.2.1)
    ((Listed.const _).prod (hV.prod (.piConst _ hV))) (by polytime) fun a => by
      obtain ⟨u, short, regular⟩ := (query a).exists_regular
      obtain ⟨v, hv, -⟩ := regular.differ (χ a [])
      obtain ⟨w, eq⟩ := exists_take_ofFn v short
      refine ⟨(⟨u.length, by omega⟩, v, w), ?_⟩
      dsimp only
      rw [eq]
      exact regular.three_cases (by omega) hv
  exact ⟨fun a => (List.ofFn (s a).2.2).take (s a).1, fun a => (s a).2.1, by polytime, by polytime,
    fun a => (List.length_take_le ..).trans (Nat.le_of_lt_succ (s a).1.2), splits⟩

/-- The isomorphisms that map `u` to `u'` and `v` to `v'`. -/
theorem one_guess [∀ a, DecidableEq (C a)] {u u' : ∀ a, List (V a)} {v v' : ∀ a, V a} (hu : PTime e u)
    (hu' : PTime e u') (hv : PTime e v) (hv' : PTime e v') (short : ∀ a, (u a).length ≤ 4)
    (splits : ∀ a, Splits ((Fintype.card (V a) + 1) / 2) (fun p q => χ a (q :: p :: u a)) (v a)) :
    Finds O e (fun a => 2 * allowance (exponent κ + 236) 6 (Fintype.card (V a)) (big a) (small a))
      fun a (D : Set (Perm (V a))) => D ⊆ configIsos 7 (χ a) (χ' a) ∧
        ∀ g ∈ configIsos 7 (χ a) (χ' a), g (v a) = v' a ∧ u' a = (u a).map g → g ∈ D := by
  have hV := S.points
  simp only [Nat.two_mul]
  let Cover (a) := ThinCover ((Fintype.card (V a) + 1) / 2) (fun p q => χ a (q :: p :: u a))
    (fun p q => χ' a (q :: p :: u' a)) (v a) (v' a)
  refine Finds.bind (P := Cover) (S.thin_coset (by polytime) (by polytime) hv hv' splits) ?_
  refine ((S.given Cover).search (χ := fun p => χ p.1.1) (χ' := fun p => χ' p.1.1) (M := fun p => p.1.2) (by polytime)
    (by polytime) (by polytime) fun p => p.2.thin).imp
    fun p D h => ⟨h.1, fun g hg guess => h.2 g hg (p.2.contains g guess.1 fun x y => ?_)⟩
  exact (congrArg (fun l => χ' _ (g y :: g x :: l)) guess.2).trans
    (hg (y :: x :: u _) (Nat.add_le_add_right ((short _).trans (Nat.le_succ 4)) 2))

/-- **Theorem 12.1.** A query on `m` points is answered with `m ^ 12` queries on half as many points and `m ^ O(log m)`
queries on `t` points. -/
theorem five_guesses (query : ∀ a, IsQuery (χ a)) :
    Computes O e (fun a => allowance (exponent κ + 242) 12 (Fintype.card (V a)) (big a) (small a))
      fun a => configIsos 7 (χ a) (χ' a) := by
  classical
  have hV := S.points
  have guesses : Listed e fun a => V a × (Fin 4 → V a) := hV.prod (.piConst _ hV)
  obtain ⟨u, v, hu, hv, short, splits⟩ := exists_five_points hχ hV query
  -- Try all their images.
  refine (Computes.of_pieces (c := fun a => 2 * allowance (exponent κ + 236) 6 (Fintype.card (V a)) (big a) (small a))
    (fun a (i : V a × (Fin 4 → V a)) g => g (v a) = i.1 ∧ (List.ofFn i.2).take (u a).length = (u a).map g) hV
    (.univ guesses) (fun _ => isCoset_configIsos ..) (fun a g _ => ?_) ?_).mono fun a => ?_
  · obtain ⟨w, eq⟩ := exists_take_ofFn (v a) (u := (u a).map g) (by simpa using short a)
    exact ⟨(g (v a), w), Finset.mem_univ _, rfl, by rwa [List.length_map] at eq⟩
  · exact one_guess (S.given fun a (i : V a × (Fin 4 → V a)) => i ∈ Finset.univ) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (fun p => short p.1.1) fun p => splits p.1.1
  · rw [← Nat.mul_assoc]
    refine mul_allowance_le 6 ((Nat.mul_le_mul_left _ (le_trans (by omega) (S.sizes a).le)).trans_eq ?_)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

end Halving

end GraphIsomorphism
