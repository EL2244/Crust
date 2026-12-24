import MappingClasses.Closed.Realization.FillIn
import MappingClasses.Examples.Ends
import MappingClasses.Groups.DehnNielsenBaer
import MappingClasses.Groups.Marking
import MappingClasses.Periodic.Identity

/-!
# Surfaces and the maps between them

Two classical theorems hold in our model, which shows that it has neither too few maps nor too many. The lifts are the
isomorphisms of fundamental groups that respect the punctures, and surfaces are classified by their genus and their
number of punctures. The deck group is the fundamental group that it should be.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation
open scoped commutatorElement

namespace Sanity

variable {T T' : Triangulation}

/-- **Dehn, Nielsen and Baer.** An isomorphism of fundamental groups comes from a lift, and then from only one, if and
only if it takes counterclockwise loops around punctures to such loops. -/
theorem dehn_nielsen_baer (h : T.deck ≃* T'.deck) :
    (∃! φ, IsLift T T' φ ∧ ∀ γ : T.deck, φ * γ.1 * φ⁻¹ = (h γ).1) ↔
      ∀ (γ : T.deck) p, T.IsLoop p γ.1 → ∃ p', T'.IsLoop p' (h γ).1 := by
  refine ⟨fun ⟨φ, ⟨hφ, conj⟩, _⟩ γ p loop => ⟨φ p, conj γ ▸ loop.conj hφ⟩, fun loops => ?_⟩
  obtain ⟨φ, hφ, conj⟩ := exists_isLift_of_mulEquiv h fun γ p eq =>
    (loops γ p (eq ▸ T.isLoop_loop p)).imp fun _ loop => loop.loop_eq.symm
  exact ⟨φ, ⟨hφ, conj⟩, fun ψ hψ => T.eq_of_conj_eq fun γ mem => (hψ.2 ⟨γ, mem⟩).trans (conj _).symm⟩

/-- **The classification of surfaces.** Two surfaces are homeomorphic if and only if they have the same Euler
characteristic `-size / 6` and the same number of punctures. This is Lemma 7.3 for the identity. -/
theorem classification_of_surfaces : (∃ φ, IsLift T T' φ) ↔ T.size = T'.size ∧ T.vertices = T'.vertices := by
  refine ⟨fun ⟨φ, hφ⟩ => ⟨hφ.size_eq, hφ.vertices_eq⟩, fun ⟨size, vertices⟩ => ?_⟩
  have finite (T : Triangulation) : (Set.range T.puncture).Finite :=
    (Set.finite_lt_nat T.size).subset (Set.range_subset_iff.2 T.puncture_lt)
  obtain ⟨ω, hω⟩ := (finite T).exists_bijOn_of_encard_eq (t := Set.range T'.puncture) <| by
    simp only [← (finite _).cast_ncard_eq, ncard_range_puncture, vertices]
  exact (exists_isLift_of_size_eq size hω).imp fun _ => And.left

/-! ## A surface of every genus -/

/-- The word `b a b⁻¹ a⁻¹` around the handle `i`. -/
private def handle {ι : Type} (i : ι) : List ((ι ⊕ ι) × Bool) :=
  [(.inr i, true), (.inl i, true), (.inr i, false), (.inl i, false)]

private theorem isBoundaryWord_handles {ι : Type} [Nonempty ι] {l : List ι} (nodup : l.Nodup) (all : ∀ i, i ∈ l) :
    IsBoundaryWord (l.flatMap handle) := by
  obtain _ | ⟨i, l⟩ := l
  · nomatch all (Classical.arbitrary ι)
  refine ⟨List.pairwise_flatMap.2 ⟨by simp [handle], nodup.imp (by simp +contextual [handle, -Prod.forall])⟩, ?_,
    by simp [handle], fun P chain => ?_⟩
  · rintro ⟨j | j, _ | _⟩ <;> exact List.mem_flatMap.2 ⟨j, all j, by simp [handle]⟩
  suffices same : ∀ j ∈ i :: l, ∀ a ∈ handle j, P a ↔ P (.inr i, true) by
    have const : ∀ a, P a ↔ P (.inr i, true) := by rintro ⟨j | j, _ | _⟩ <;> exact same j (all j) _ (by simp [handle])
    exact fun a b => (const b).2 ∘ (const a).1
  clear nodup all
  induction l generalizing i with
  | nil => simp_all [handle, -Prod.forall]
  | cons j l ih =>
    have rest := ih j (chain.suffix ⟨handle i, rfl⟩)
    have here := chain.prefix (l₁ := handle i ++ [(.inr j, true)]) ⟨_, rfl⟩
    clear ih chain
    refine List.forall_mem_cons.2 ⟨?_, fun k hk a ha => (rest k hk a ha).trans ?_⟩ <;> clear rest <;>
      simp_all [handle, -Prod.forall]

/-- Every positive genus has a triangulation with one vertex, and its deck group is the familiar fundamental group. It
is free on `a₁, b₁, …, a_g, b_g`, and the loop around the vertex is the product of the commutators `[aᵢ, bᵢ]`. -/
theorem fundamental_group {g : ℕ} (pos : 0 < g) : ∃ (T : Triangulation) (e : FreeGroup (Fin g ⊕ Fin g) ≃* T.deck),
    T.vertices = 1 ∧ T.genus = g ∧
      T.IsLoop ⊤ ((List.finRange g).map fun i => ⁅e (.of (.inl i)), e (.of (.inr i))⁆).prod.1 := by
  have : Nonempty (Fin g) := ⟨⟨0, pos⟩⟩
  have M := (isBoundaryWord_handles (List.nodup_reverse.2 (List.nodup_finRange g)) (by simp)).marking
  have size : M.T.size + 6 = 3 * (g * 4) := by simpa [handle] using M.size_eq
  have word (l : List (Fin g)) : (l.map fun i => ⁅M.iso (.of (.inl i)), M.iso (.of (.inr i))⁆).prod =
      M.iso (.mk (l.reverse.flatMap handle))⁻¹ := by
    induction l with
    | nil => exact (map_one M.iso).symm
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.flatMap_append, ← FreeGroup.mul_mk, mul_inv_rev]
      simp only [commutatorElement_def, ← map_inv, ← map_mul]
      rfl
  refine ⟨M.T, M.iso, M.vertices_eq, by rw [genus, M.vertices_eq]; omega, ?_⟩
  rw [word, map_inv, Subgroup.coe_inv, M.iso_boundary, inv_inv]
  exact M.T.isLoop_loop ⊤

/-! ## A surface of every genus and number of punctures -/

/-- **Euler's formula.** The subtraction and the divisions in the definition of the genus are exact. -/
theorem euler_formula (T : Triangulation) : T.size + 12 = 6 * (2 * T.genus + T.vertices) := by
  obtain ⟨σ, S, cusp, h⟩ := Orbifold.exists_isStandard T
  have := h.euler_formula
  have := six_dvd_size T
  rw [h.genus_eq_genus, h.vertices_eq_length]
  omega

/-- Every deck group has the presentation `∏ xⱼ ∏ [aᵢ, bᵢ] = 1`, with a pair `aᵢ, bᵢ` for each handle and a loop `xⱼ`
around each puncture. -/
theorem standard_presentation (T : Triangulation) :
    ∃ σ S cusp, Orbifold.IsStandard T σ S cusp ∧ σ.genus = T.genus ∧ σ.holes.length = T.vertices :=
  let ⟨σ, S, cusp, h⟩ := Orbifold.exists_isStandard T
  ⟨σ, S, cusp, h, h.genus_eq_genus.symm, h.vertices_eq_length.symm⟩

/-- Every punctured surface of negative Euler characteristic has a triangulation. -/
theorem exists_triangulation {g n : ℕ} (punctured : 0 < n) (negative : 2 < 2 * g + n) :
    ∃ T : Triangulation, T.genus = g ∧ T.vertices = n := by
  obtain ⟨T, S, cusp, h, -⟩ := Orbifold.Shape.exists_triangulation ⟨g, List.range n, List.nodup_range⟩
    (by simpa using punctured.ne') (by simpa using negative)
  exact ⟨T, h.genus_eq_genus, by simpa using h.vertices_eq_length⟩

/-! ## The two triangulations of the pair of pants -/

/-- The surface glued from the triangles `(0 1 2)` and `(3 4 5)`, with the side `0` on the side `3`. -/
abbrev twoTriangles (rev : Perm (Fin 6)) (h : rev 0 = 3 ∧ ∀ e, rev (rev e) = e ∧ rev e ≠ e := by decide) :
    Triangulation where
  size := 6
  rev := rev
  next := c[0, 1, 2] * c[3, 4, 5]
  size_pos := by decide
  rev_rev e := (h.2 e).1
  rev_ne e := (h.2 e).2
  next_next_next := by decide
  next_ne := by decide
  connected := by
    have around : ∀ e e' : Fin 6, e.val / 3 = e'.val / 3 →
        ∃ k < 3, e' = (c[0, 1, 2] * c[3, 4, 5] : Perm (Fin 6))^[k] e := by decide
    generalize (c[0, 1, 2] * c[3, 4, 5] : Perm (Fin 6)) = next at around
    have inside (e e' : Fin 6) (same : e.val / 3 = e'.val / 3) :
        Relation.ReflTransGen (fun a b => b = rev a ∨ b = next a) e e' := by
      obtain ⟨k, -, eq⟩ := around e e' same
      exact eq ▸ Function.Iterate.rec _ .refl (fun _ path => path.tail (.inr rfl)) k
    intro e e'
    obtain same | ⟨he, he'⟩ | ⟨he, he'⟩ :
      e.val / 3 = e'.val / 3 ∨ e.val / 3 = 0 ∧ 1 = e'.val / 3 ∨ e.val / 3 = 1 ∧ 0 = e'.val / 3 := by omega
    · exact inside e e' same
    · exact ((inside e 0 he).tail (.inl h.1.symm)).trans (inside 3 e' he')
    · exact ((inside e 3 he).tail (.inl (h.1 ▸ (h.2 0).1.symm))).trans (inside 0 e' he')

/-- Two triangles that are sewn together along their boundaries. -/
abbrev pillow : Triangulation := twoTriangles (swap 0 3 * swap 1 5 * swap 2 4)

/-- Two triangles, each folded into a cone. -/
abbrev cones : Triangulation := twoTriangles (swap 0 3 * swap 1 2 * swap 4 5)

/-- Both are the sphere with three punctures. -/
theorem pair_of_pants : pillow.genus = 0 ∧ pillow.vertices = 3 ∧ ∃ φ, IsLift pillow cones φ := by
  have sewn : pillow.vertices = 3 := (Perm.numCycles_eq_card_parts _).trans (by decide +kernel)
  have folded : cones.vertices = 3 := (Perm.numCycles_eq_card_parts _).trans (by decide +kernel)
  exact ⟨by rw [genus, sewn]; rfl, sewn, classification_of_surfaces.2 ⟨rfl, sewn.trans folded.symm⟩⟩

/-- The pair of pants has no curves. -/
theorem not_isCurve_pillow (γ : Perm Cusp) : ¬ pillow.IsCurve γ := by
  obtain ⟨_, _, ⟨p, rfl⟩, ⟨q, rfl⟩, ne⟩ := (Set.one_lt_ncard_iff (s := Set.range pillow.puncture)
    ((Set.finite_lt_nat _).subset (Set.range_subset_iff.2 pillow.puncture_lt))).1
    (by rw [ncard_range_puncture, pair_of_pants.2.1]; decide)
  exact not_isCurve_of_size_le le_rfl ne

open Orbifold Branched in
/-- But it has a figure eight, a closed path that is neither peripheral nor a power. So this path crosses itself. -/
theorem exists_figure_eight : ∃ γ ∈ pillow.deck, (∀ x, γ x ≠ x) ∧ (∀ δ ∈ pillow.deck, ∀ n : ℕ, δ ^ n = γ → n = 1) ∧
    ∃ δ ∈ pillow.deck, Crosses γ (δ * γ * δ⁻¹) := by
  obtain ⟨⟨g, holes, nodup⟩, S, cusp, h, -, three⟩ := standard_presentation pillow
  obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.1 (three.trans pair_of_pants.2.1)
  obtain ⟨ij, ik, jk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [and_assoc] using nodup
  let v (l : ℕ) : ℤ × ℤ := if l = i then (1, 0) else if l = j then (0, 1) else (-1, -1)
  obtain ⟨f, values⟩ := h.exists_hom_of_relator (H := Multiplicative (ℤ × ℤ))
    (Y := fun | .x l => .ofAdd (v l) | _ => 1)
    (by simp [Shape.relator_eq_prod, v, ij.symm, ik.symm, jk.symm, ← ofAdd_add])
  have value : (f (S (.x i) * (S (.x j))⁻¹)).toAdd = (1, -1) := by
    simp [values (.x i) (by simp), values (.x j) (by simp), v, ij.symm]
  generalize S (.x i) * (S (.x j))⁻¹ = γ at value
  have free (x) : γ.1 x ≠ x := fun fixed => by
    obtain ⟨m, rfl⟩ := exists_eq_zpow_around fixed
    obtain ⟨l, hl, η, rfl⟩ := h.exists_hole x
    rw [around_apply, ← h.hole_eq_around hl, map_zpow, map_mul, map_mul, map_inv, mul_inv_cancel_comm,
      values (.x l) hl] at value
    simp only [v, toAdd_zpow, toAdd_ofAdd] at value
    split_ifs at value <;> simp at value <;> omega
  have primitive (δ) (hδ : δ ∈ pillow.deck) (n : ℕ) (eq : δ ^ n = γ.1) : n = 1 := by
    rw [← show (⟨δ, hδ⟩ : pillow.deck) ^ n = γ from Subtype.ext eq, map_pow, toAdd_pow] at value
    have := congrArg Prod.fst value
    simp only [Prod.smul_fst, nsmul_eq_mul] at this
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg n) this
  refine ⟨γ.1, γ.2, free, primitive, ?_⟩
  by_contra! simple
  exact not_isCurve_pillow γ.1 ⟨γ.2, free, primitive, simple⟩

end Sanity

end MappingClasses
