import Choiceless.Systems
import Choiceless.Colors.Properties
/-! The systems modulo 2 as colored graphs, for Theorem 1.3(a). -/
namespace Choiceless
open Finset
noncomputable section

variable {m : ℕ}

namespace IncidenceGraph
variable (c : C₀ 2 m)

/-- The color classes are the sets `A_e`, and then for each vertex the two halves of `A_v`, by right-hand side. -/
def color : Unknown 2 m ⊕ Equation 2 m → ℕ
  | .inl u => Fintype.equivFin (Edge m) u.1
  | .inr q => Fintype.card (Edge m) + 2 * Fintype.equivFin (Vertex m) q.1 + ((system c).rhs q).val

/-- Each equation is joined to its unknowns. -/
def Incident : Unknown 2 m ⊕ Equation 2 m → Unknown 2 m ⊕ Equation 2 m → Prop
  | .inl u, .inr q | .inr q, .inl u => (system c).coeff q u ≠ 0
  | .inl _, .inl _ | .inr _, .inr _ => False

theorem unknown_lt_equation (u : Unknown 2 m) (q : Equation 2 m) : color c (.inl u) < color c (.inr q) := by
  rw [color, color]; omega

theorem color_unknown_inj {u u' : Unknown 2 m} (h : color c (.inl u) = color c (.inl u')) : u.1 = u'.1 :=
  (Fintype.equivFin _).injective (Fin.ext h)

theorem color_equation_inj {q q' : Equation 2 m} (h : color c (.inr q) = color c (.inr q')) :
    q.1 = q'.1 ∧ (system c).rhs q = (system c).rhs q' := by
  have := ((system c).rhs q).val_lt
  have := ((system c).rhs q').val_lt
  rw [color, color] at h
  exact ⟨(Fintype.equivFin _).injective (Fin.ext (by omega)), ZMod.val_injective 2 (by omega)⟩

/-- At each vertex, the half with right-hand side 0 comes first. -/
theorem color_lt_iff {v : Vertex m} (x y : Local 2 {v}) :
    color c (.inr ⟨v, x⟩) < color c (.inr ⟨v, y⟩) ↔ (system c).rhs ⟨v, x⟩ = 0 ∧ (system c).rhs ⟨v, y⟩ = 1 :=
  Nat.add_lt_add_iff_left.trans ((by decide : ∀ a b : ZMod 2, a.val < b.val ↔ a = 0 ∧ b = 1) _ _)

variable [NeZero m]

/-- Flipping an edge at `v` exchanges the two halves of `A_v`. -/
theorem exists_flip (v : Vertex m) : ∃ g : H 2 m, ∀ x, (system c).rhs ⟨v, g • x⟩ ≠ (system c).rhs ⟨v, x⟩ := by
  obtain ⟨e, -, mem⟩ := exists_edge_at v 0
  refine ⟨T (Pi.single e 1), fun x => ?_⟩
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  rw [T_smul_restrict, rhs_restrict, rhs_restrict, map_add]
  simpa [boundary₁_apply (Pi.single e 1), Pi.single_apply] using (Edge.boundary_ne_zero_iff (p := 2)).2 mem

theorem card_half (v : Vertex m) (b : ZMod 2) : {x : Local 2 {v} | (system c).rhs ⟨v, x⟩ = b}.ncard ≤ 2 ^ 17 := by
  obtain ⟨g, flips⟩ := exists_flip c v
  set half := {x : Local 2 {v} | (system c).rhs ⟨v, x⟩ = b}
  have other : half.ncard ≤ halfᶜ.ncard :=
    Set.ncard_le_ncard_of_injOn (g • ·) (fun x hx hgx => flips x (Eq.trans hgx (Eq.symm hx)))
      (MulAction.injective g).injOn
  have both := Set.ncard_add_ncard_compl half
  rw [Nat.card_eq_fintype_card] at both
  have := card_local_vertex (p := 2) v
  omega

end IncidenceGraph

open IncidenceGraph

/-- The colored incidence graphs of the systems form a grid family. -/
def incidenceGraphs (m : ℕ) [NeZero m] : GridFamily 2 m coloredGraph (Unknown 2 m ⊕ Equation 2 m) where
  rel c
    | .inr .le, x => color c (x 0) ≤ color c (x 1)
    | .inl .adj, x => Incident c (x 0) (x 1)
  equivariance g c
    | .inr .le, x => by
      have same : ∀ y, color (c + ∂₁ g.φ) (g • y) = color c y
        | .inl u => rfl
        | .inr q => by rw [Sum.smul_inr, color, rhs_smul]; rfl
      simp only [same]
    | .inl .adj, x => by
      have same (y y') : Incident (c + ∂₁ g.φ) (g • y) (g • y') ↔ Incident c y y' := by
        cases y <;> cases y' <;> first | exact iff_of_false id id | exact (coeff_smul g c _ _ _).congr_left.not
      exact same _ _
  locality c c' v agree
    | .inr .le, x, away => by
      have same : ∀ y, v ∉ cell y → color c y = color c' y
        | .inl u, _ => rfl
        | .inr q, h => by simp only [color, agree q.1 fun eq => h (mem_singleton.2 eq.symm)]
      simp only [same _ (away _)]
    | .inl .adj, x, _ => Iff.rfl

namespace IncidenceGraph
variable [NeZero m] (c : C₀ 2 m)

local notation "𝔄" => GridFamily.member (incidenceGraphs m) c

theorem le_iff (x y) : (𝔄).Le x y ↔ color c x ≤ color c y := Iff.rfl
theorem adj_iff (x y) : (𝔄).Adj x y ↔ Incident c x y := Iff.rfl

theorem isGraph : (𝔄).IsGraph := ⟨⟨by rintro (_ | _) (_ | _) h <;> exact h⟩, ⟨by rintro (_ | _) h <;> exact h⟩⟩

theorem isColored : (𝔄).IsColored (2 ^ 17) where
  total _ _ := Nat.le_total _ _
  trans _ _ _ := Nat.le_trans
  small
    | .inl ⟨e, x⟩ => by
      have sub : (𝔄).colorClass (.inl ⟨e, x⟩) ⊆ Set.range fun y => .inl ⟨e, y⟩ := by
        rintro (⟨e', y⟩ | q) ⟨le, ge⟩
        · obtain rfl : e = e' := color_unknown_inj c (u := ⟨e, x⟩) (u' := ⟨e', y⟩) (Nat.le_antisymm le ge)
          exact ⟨y, rfl⟩
        · exact (Nat.not_le.2 (unknown_lt_equation c _ q) ge).elim
      refine (Set.ncard_le_ncard sub).trans ((Finite.card_range_le _).trans ?_)
      rw [Nat.card_eq_fintype_card]
      exact (card_local_edge e).trans (by norm_num)
    | .inr ⟨v, x⟩ => by
      have sub : (𝔄).colorClass (.inr ⟨v, x⟩) ⊆
          (fun y => .inr ⟨v, y⟩) '' {y | (system c).rhs ⟨v, y⟩ = (system c).rhs ⟨v, x⟩} := by
        rintro (u | ⟨v', y⟩) ⟨le, ge⟩
        · exact (Nat.not_le.2 (unknown_lt_equation c u ⟨v, x⟩) le).elim
        · obtain ⟨rfl : v = v', same⟩ := color_equation_inj c (q := ⟨v, x⟩) (q' := ⟨v', y⟩) (Nat.le_antisymm le ge)
          exact ⟨y, same.symm, rfl⟩
      exact (Set.ncard_le_ncard sub).trans (le_trans Set.ncard_image_le (card_half c v _))

/-! ## The graph describes its system -/

theorem adj_restrict (v r z) (u : Unknown 2 m) :
    (𝔄).Adj (.inr ⟨v, restrict _ r z⟩) (.inl u) ↔ v ∈ u.1.vertices ∧ u.2 = restrict _ r z :=
  coeff_ne_zero_iff c v r z u

theorem not_isEquation (u : Unknown 2 m) : ¬(𝔄).IsEquation (.inl u)
  | ⟨.inl _, adj, _⟩ => adj
  | ⟨.inr q, _, later⟩ => later (unknown_lt_equation c u q).le

theorem isEquation : ∀ q : Equation 2 m, (𝔄).IsEquation (.inr q) := by
  rintro ⟨v, x⟩
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  obtain ⟨e, -, mem⟩ := exists_edge_at v 0
  exact ⟨.inl ⟨e, restrict _ r z⟩, (adj_restrict ..).2 ⟨mem, rfl⟩,
    (le_iff ..).not.2 (Nat.not_le.2 (unknown_lt_equation ..))⟩

/-- A vertex is determined by its edges. -/
theorem eq_of_edges {v v' : Vertex m} (h : ∀ e : Edge m, v ∈ e.vertices → v' ∈ e.vertices) : v = v' := by
  funext i
  obtain ⟨e, dir, mem⟩ := exists_edge_at v (i + 1)
  have across : i ≠ e.dir := by rw [dir]; omega
  have constant : ∀ u ∈ e.vertices, u i = e.tail i := by simp [Edge.vertices, Edge.head, shift, across]
  rw [constant v mem, constant v' (h e mem)]

theorem isOdd_iff : ∀ q : Equation 2 m, (𝔄).IsOdd (.inr q) ↔ (system c).rhs q ≠ 0 := by
  rintro ⟨v, x⟩
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  constructor
  -- An earlier equation with the same edges lies at the same vertex, and so in the first half.
  · rintro ⟨u | ⟨v', x'⟩, equation, earlier, edges⟩
    · exact (not_isEquation c u equation).elim
    obtain ⟨r', z', rfl⟩ := restrict_surjective x'
    obtain rfl : v = v' := eq_of_edges fun e mem => by
      obtain ⟨u | q, adj, le, ge⟩ := edges (.inl ⟨e, restrict _ r z⟩) ((adj_restrict ..).2 ⟨mem, rfl⟩)
      · obtain rfl : e = u.1 := color_unknown_inj c (u := ⟨e, restrict _ r z⟩) (Nat.le_antisymm le ge)
        exact ((adj_restrict ..).1 adj).1
      · exact False.elim adj
    rw [le_iff, Nat.not_le, color_lt_iff] at earlier
    exact ne_of_eq_of_ne earlier.2 one_ne_zero
  -- Conversely, flipping an edge gives such an equation.
  · intro odd
    obtain ⟨g, flips⟩ := exists_flip c v
    obtain ⟨r', z', flipped⟩ := restrict_surjective (g • restrict {v} r z)
    refine ⟨.inr ⟨v, restrict _ r' z'⟩, isEquation c _, ?_, ?_⟩
    · rw [le_iff, Nat.not_le, color_lt_iff, flipped]
      exact (by decide : ∀ a b : ZMod 2, a ≠ b → b ≠ 0 → a = 0 ∧ b = 1) _ _ (flips _) odd
    · rintro (u | q) adj
      · exact ⟨.inl ⟨u.1, restrict _ r' z'⟩, (adj_restrict ..).2 ⟨((adj_restrict ..).1 adj).1, rfl⟩,
          Nat.le_refl _, Nat.le_refl _⟩
      · exact False.elim adj

theorem mem_solvableGraphs : 𝔄 ∈ solvableGraphs ↔ (system c).Solvable := by
  classical
  have bit {P : Prop} {a : ZMod 2} (h : P ↔ a ≠ 0) : (if P then 1 else 0) = a :=
    (if_congr h rfl rfl).trans ((by decide : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0) = a) a)
  have row (X : Unknown 2 m ⊕ Equation 2 m → ZMod 2) (q) :
      ∑ y, (if (𝔄).Adj (.inr q) y then 1 else 0) * X y = ∑ u, (system c).coeff q u * X (.inl u) := by
    have zero : ∑ q', (if (𝔄).Adj (.inr q) (.inr q') then 1 else 0) * X (.inr q') = 0 :=
      sum_eq_zero fun q' _ => by rw [ite_eq_right (show ¬(𝔄).Adj (.inr q) (.inr q') from id), zero_mul]
    rw [Fintype.sum_sum_type, zero, add_zero]
    exact sum_congr rfl fun u _ => congrArg (· * _) (bit (adj_iff c (.inr q) (.inl u)))
  rw [LinearSystem.solvable_def]
  constructor
  · rintro ⟨X, solves⟩
    exact ⟨fun u => X (.inl u), fun q => (row X q).symm.trans ((solves _ (isEquation c q)).trans (bit (isOdd_iff c q)))⟩
  · rintro ⟨X, solves⟩
    refine ⟨Sum.elim X 0, ?_⟩
    rintro (u | q) equation
    exacts [(not_isEquation c u equation).elim, (row _ q).trans ((solves q).trans (bit (isOdd_iff c q)).symm)]

end IncidenceGraph
end
end Choiceless
