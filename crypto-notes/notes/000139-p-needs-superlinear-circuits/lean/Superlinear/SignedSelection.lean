import Superlinear.Selection.Expander

/-! # Signed selections (Lemma 9.2)

It often happens, in both halves of the proof, that a few items on a long list need costly treatment. A signed sum can
gather them into a list of half the length at linear cost, by guessing a selection in the graph that is built here.

The graph has `2n` left vertices and `n` right vertices at each site, and it is the same at all sites. Every sparse set
has a unique neighbor in it, and so the signs of its selections add up to 1 (`Selection/Signs`). The graph consists of
two copies of one expander (`Selection/Expander`). The first acts within each site and the second within each diagonal,
and a sparse set that crowds the one is sparse for the other. `Selection/AtEachSite` counts the gates. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {V J R G : Type}

/-- The paper's constant d₀. A set is sparse if it has at most one element for every `sparsity` right vertices. (The
paper compares with the left vertices, which are twice as many.) -/
def sparsity : ℕ := 2 ^ 35

theorem sparsity_pos : 0 < sparsity := Nat.two_pow_pos _

/-- Every nonempty set of at most `m / sparsity` left vertices has a unique neighbor. -/
def Concentrates (edge : V → Fin 8 → R) (m : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → sparsity * A.card ≤ m → HasUniqueNeighbor edge A

/-- In such a graph, the signs of the selections for a sparse set add up to 1. -/
theorem Concentrates.sum_sign [Fintype V] {_ : Fintype (V → Word 8)} {edge : V → Fin 8 → R} {m : ℕ}
    (h : Concentrates edge m) (A : V → Prop) {_ : DecidablePred A} (sparse : sparsity * (univ.filter A).card ≤ m) :
    ∑ p, selectionSign edge A p = 1 := by
  simpa using sum_selectionSign (edge := edge) (univ.filter A) fun B hB nonempty =>
    h B nonempty ((Nat.mul_le_mul_left _ (card_le_card hB)).trans sparse)

/-- **Step 4 of Lemma 9.2.** Right vertices can be split until each has at most 64 edges. The edge `e` leads to `f e`
before the splitting and to `g e` after it. -/
theorem split_right_vertices {E : Type} [Fintype E] [Fintype R] (f : E → R) {n : ℕ}
    (room : 64 * Fintype.card R + Fintype.card E ≤ 64 * n) :
    ∃ g : E → Fin n, (∀ e e', g e = g e' → f e = f e') ∧ ∀ r, (univ.filter fun e => g e = r).card ≤ 64 := by
  classical
  -- The vertex `r` is split into `degree r / 64 + 1` parts, and there are at most `n` parts in all.
  let degree (r : R) := Fintype.card {e // f e = r}
  have within (r : R) : {e // f e = r} ↪ Fin (degree r / 64 + 1) × Fin 64 :=
    (Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_prod, Fintype.card_fin, degree]; omega)).some
  have number : (Σ r, Fin (degree r / 64 + 1)) ↪ Fin n := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    have total : ∑ r, degree r = Fintype.card E := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    have : ∑ r, 64 * (degree r / 64 + 1) ≤ ∑ r, (64 + degree r) := sum_le_sum fun r _ => by omega
    rw [← mul_sum, sum_add_distrib (g := degree), total, sum_const, card_univ, smul_eq_mul] at this
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  -- An edge is determined by its part and its rank within that part.
  let code (x : Σ r, {e // f e = r}) : Fin n × Fin 64 := (number ⟨x.1, (within x.1 x.2).1⟩, (within x.1 x.2).2)
  have injective : Function.Injective code := by
    rintro ⟨r, x⟩ ⟨r', x'⟩ same
    obtain ⟨rfl, part⟩ := Sigma.mk.inj (number.injective (congrArg Prod.fst same))
    exact congrArg _ ((within r).injective (Prod.ext (eq_of_heq part) (congrArg Prod.snd same :)))
  refine ⟨fun e => (code ⟨f e, e, rfl⟩).1, fun e e' same => (congrArg Sigma.fst (number.injective same) :),
    fun r => ?_⟩
  refine (card_le_card_of_injOn (t := univ) (fun e => (code ⟨f e, e, rfl⟩).2) (fun _ _ => mem_univ _) ?_).trans
    (by simp)
  intro e he e' he' same
  have := injective (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) same)
  exact (congrArg (fun x : Σ r, {e // f e = r} => x.2.1) this :)

variable [Fintype J] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## The same graph at all sites (Step 3) -/

/-- The lift of a base graph. At the site `a`, the edge `i` of the left vertex `j` leads to the right vertex
`target j i` of the site `a + offset j i`. -/
def lift (target : J → Fin 8 → R) (offset : J → Fin 8 → G) (v : J × G) (i : Fin 8) : R × G :=
  (target v.1 i, v.2 + offset v.1 i)

/-- The elements of `A` on the *line* through `v`. A line consists of the vertices whose edges lead to one site, if they
have the offsets `slope`. For the slope 0 it consists of the vertices of one site, which the paper calls a row. -/
def onLine (slope : J → G) (A : Finset (J × G)) (v : J × G) : Finset (J × G) :=
  A.filter fun u => u.2 + slope u.1 = v.2 + slope v.1

/-- Within a line, a copy of the base graph with these offsets is just the base graph. So a unique neighbor of the line
is a unique neighbor of all of `A`, as far as this copy is concerned. -/
theorem unique_neighbor_of_line [DecidableEq J] {base : J → Fin 4 → R} {slope : J → G} {A : Finset (J × G)} {v : J × G}
    (h : HasUniqueNeighbor base ((onLine slope A v).image Prod.fst)) :
    HasUniqueNeighbor (fun (u : J × G) i => (base u.1 i, u.2 + slope u.1)) A := by
  obtain ⟨_, member, i, unique⟩ := h
  obtain ⟨u, hu, rfl⟩ := mem_image.1 member
  obtain ⟨inA, line⟩ := mem_filter.1 hu
  refine ⟨u, inA, i, fun u' hu' i' same => ?_⟩
  obtain ⟨vertex, site⟩ := Prod.mk.inj same
  have first := unique u'.1 (mem_image_of_mem _ (mem_filter.2 ⟨hu', site.trans line⟩)) _ vertex
  rw [first] at site
  exact Prod.ext first (add_right_cancel site)

/-- If a slope takes each value at most `q` times, its lines have at most `q` vertices at each site. -/
theorem card_onLine_le {q : ℕ} (spread : J ↪ G × Fin q) (A : Finset (J × G)) (v : J × G) :
    (onLine (fun j => (spread j).1) A v).card ≤ (A.image Prod.snd).card * q := by
  refine (card_le_card_of_injOn (t := A.image Prod.snd ×ˢ univ) (fun u => (u.2, (spread u.1).2))
    (fun u hu => mem_product.2 ⟨mem_image_of_mem _ (mem_filter.1 hu).1, mem_univ _⟩) ?_).trans (by simp)
  intro u hu u' hu' same
  obtain ⟨site, rank⟩ := Prod.mk.inj same
  have line := (mem_filter.1 hu).2.trans (mem_filter.1 hu').2.symm
  rw [site] at line
  exact Prod.ext (spread.injective (Prod.ext (add_left_cancel line) rank)) site

/-- A sparse set meets some site, or some diagonal, in at least one and at most `m / 4096` vertices. The diagonals are
the lines of a slope that is spread evenly over the sites. The constant is `2 ^ 29 = 32 * 4096²`. -/
theorem exists_sparse_line {m q : ℕ} (spread : J ↪ G × Fin q) (even : q * Fintype.card G ≤ 32 * m) {A : Finset (J × G)}
    (nonempty : A.Nonempty) (sparse : 2 ^ 29 * A.card ≤ m * Fintype.card G) :
    ∃ diagonal : Bool, ∃ v ∈ A, 4096 * (onLine (fun j => if diagonal then (spread j).1 else 0) A v).card ≤ m := by
  by_cases h : ∃ v ∈ A, 4096 * (A.filter fun u => u.2 = v.2).card ≤ m
  · obtain ⟨v, hv, few⟩ := h
    exact ⟨false, v, hv, by simpa [onLine] using few⟩
  -- Otherwise the set crowds every site that it meets. So it meets few sites, and any diagonal will do.
  have crowded : (A.image Prod.snd).card * (m + 1) ≤ 4096 * A.card := by
    rw [card_eq_sum_card_image Prod.snd A, mul_sum, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    exact Nat.lt_of_not_le fun few => h ⟨u, hu, few⟩
  have fewSites : 2 ^ 17 * (A.image Prod.snd).card ≤ Fintype.card G :=
    Nat.le_of_mul_le_mul_right (c := m + 1) (by linarith [Nat.zero_le (Fintype.card G)]) m.succ_pos
  obtain ⟨v, hv⟩ := nonempty
  refine ⟨true, v, hv, ?_⟩
  simp only [ite_true]
  linarith [card_onLine_le spread A v, Nat.mul_le_mul_left q fewSites]

/-- **Lemma 9.2.** Let there be at most `n / 4` sites, each with `2n` left vertices and `n` right vertices. There is a
base graph whose lift concentrates, with at most 64 edges at each right vertex. By `Concentrates.sum_sign`, the signs of
the selections for any sparse set then add up to 1. -/
theorem exists_concentrator (J G : Type) [Fintype J] [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hJ : Fintype.card J ≤ 2 * n) (large : 4 * Fintype.card G ≤ n) :
    ∃ (target : J → Fin 8 → Fin n) (offset : J → Fin 8 → G),
      (∀ r, (univ.filter fun e : J × Fin 8 => target e.1 e.2 = r).card ≤ 64) ∧
      Concentrates (lift target offset) (n * Fintype.card G) := by
  classical
  have sites : 0 < Fintype.card G := Fintype.card_pos
  -- An expander, and a slope that takes all values about equally often.
  obtain ⟨base, expands⟩ := exists_uniqueNeighbor_expander (J := J) (m := n / 4) (by omega) (by omega)
  obtain ⟨spread⟩ : Nonempty (J ↪ G × Fin (2 * n / Fintype.card G + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hJ.trans (Nat.lt_mul_div_succ _ sites).le)
  have even : (2 * n / Fintype.card G + 1) * Fintype.card G ≤ 32 * (n / 4) := by
    have rounded := Nat.div_mul_le_self (2 * n) (Fintype.card G)
    rw [Nat.add_mul]
    omega
  -- The eight edges form two copies of the expander, whose right vertices are then split.
  have copy : Fin 8 ≃ Bool × Fin 4 := Fintype.equivOfCardEq (by simp)
  let slope (diagonal : Bool) (j : J) : G := if diagonal then (spread j).1 else 0
  obtain ⟨target, finer, degree⟩ := split_right_vertices (n := n)
    (fun e : J × Fin 8 => ((copy e.2).1, base e.1 (copy e.2).2)) (by simp; omega)
  refine ⟨fun j i => target (j, i), fun j i => slope (copy i).1 j, degree, fun A nonempty sparse => ?_⟩
  -- A sparse set has a sparse line, and so a unique neighbor in one of the copies.
  replace sparse : 2 ^ 29 * A.card ≤ n / 4 * Fintype.card G := by
    have rounded := Nat.mul_le_mul_right (Fintype.card G) (by omega : n ≤ 8 * (n / 4))
    rw [Nat.mul_assoc] at rounded
    unfold sparsity at sparse
    omega
  obtain ⟨diagonal, v, hv, few⟩ := exists_sparse_line spread even nonempty sparse
  obtain ⟨u, hu, i, unique⟩ := unique_neighbor_of_line <| expands ((onLine (slope diagonal) A v).image Prod.fst)
    ⟨v.1, mem_image_of_mem _ (mem_filter.2 ⟨hv, rfl⟩)⟩ ((Nat.mul_le_mul_left _ card_image_le).trans few)
  -- The other copy has other right vertices, and splitting creates no collisions.
  refine ⟨u, hu, copy.symm (diagonal, i), fun u' hu' i' same => ?_⟩
  obtain ⟨vertex, site⟩ := Prod.mk.inj same
  obtain ⟨sameCopy, vertex⟩ := Prod.mk.inj (finer _ _ vertex)
  simp only [Equiv.apply_symm_apply] at sameCopy vertex site
  rw [sameCopy] at site
  exact unique u' hu' (copy i').2 (Prod.ext vertex site)

/-- **Lemma 9.2** for a single site, as Part III uses it. -/
theorem exists_plain_concentrator (V : Type) [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ 2 * n) (large : 4 ≤ n) :
    ∃ edge : V → Fin 8 → Fin n,
      (∀ r, (univ.filter fun e : V × Fin 8 => edge e.1 e.2 = r).card ≤ 64) ∧ Concentrates edge n := by
  classical
  obtain ⟨edge, offset, degree, h⟩ := exists_concentrator V Unit hV (by simpa using large)
  refine ⟨edge, degree, fun A nonempty sparse => ?_⟩
  obtain ⟨_, hv, i, unique⟩ := h (A.image fun v => (v, ())) (nonempty.image _)
    ((Nat.mul_le_mul_left _ card_image_le).trans (by simpa using sparse))
  obtain ⟨v, hv', rfl⟩ := mem_image.1 hv
  exact ⟨v, hv', i, fun u hu j same => congrArg Prod.fst (unique (u, ()) (mem_image_of_mem _ hu) j (Prod.ext same rfl))⟩

end Superlinear
