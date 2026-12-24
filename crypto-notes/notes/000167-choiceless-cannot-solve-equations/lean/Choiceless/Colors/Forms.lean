import Choiceless.Systems
import Choiceless.Colors.Properties
/-! The systems as colored structures on their unknowns, for Theorem 1.3(b). -/
namespace Choiceless
open Finset
noncomputable section

/-- A linear form with at most `n` terms can be written with exactly `n`. -/
theorem exists_padded_form {κ F : Type} [Nonempty κ] [CommRing F] (a : κ → F) (n : ℕ) (s : Finset κ) (h : s.card ≤ n) :
    ∃ (γ : Fin n → F) (x : Fin n → κ), ∀ X : κ → F, ∑ i, γ i * X (x i) = ∑ u ∈ s, a u * X u := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨0, fun _ => Classical.arbitrary κ, by simp⟩
  | insert u s new ih =>
    rw [card_insert_of_notMem new] at h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨γ, x, same⟩ := ih n (by omega)
    exact ⟨Fin.cons (a u) γ, Fin.cons u x, fun X => by simp [Fin.sum_univ_succ, sum_insert new, same]⟩

variable {p m : ℕ} [NeZero p]

namespace Forms
variable (c : C₀ p m)

/-- The left-hand side of the equation `q` is `∑ γᵢ X(xᵢ)`. -/
def HasLhs (q : Equation p m) (γ : Fin 6 → ZMod p) (x : Fin 6 → Unknown p m) : Prop :=
  ∀ X : Unknown p m → ZMod p, ∑ i, γ i * X (x i) = ∑ u, (system c).coeff q u * X u

theorem exists_hasLhs [NeZero m] (q : Equation p m) : ∃ γ x, HasLhs c q γ x := by
  have : Nonempty (Unknown p m) := ⟨⟨(exists_edge_at q.1 0).choose, 0⟩⟩
  obtain ⟨γ, x, same⟩ := exists_padded_form ((system c).coeff q) 6 (univ.filter fun u => (system c).coeff q u ≠ 0)
    (by rw [← Set.ncard_coe_finset, coe_filter_univ]; exact six_unknowns c q)
  exact ⟨γ, x, fun X => (same X).trans (sum_filter_of_ne fun _ _ => left_ne_zero_of_mul)⟩

variable {c} in
/-- An equation has an unknown at each edge of its vertex. -/
theorem HasLhs.exists_at [Fact (1 < p)] {q γ x} (h : HasLhs c q γ x) {e : Edge m} (mem : q.1 ∈ e.vertices) :
    ∃ i, (x i).1 = e := by
  obtain ⟨v, y⟩ := q
  obtain ⟨r, z, rfl⟩ := restrict_surjective y
  refine by_contra fun none => (Edge.boundary_ne_zero_iff (p := p)).2 mem ?_
  have test := h fun u => if u.1 = e then 1 else 0
  rw [lhs_restrict] at test
  simpa [not_exists.1 none, boundary₁_apply] using test.symm

theorem hasLhs_smul (c' : C₀ p m) (g : H p m) (q γ x) :
    HasLhs c' (g • q) γ (fun i => g • x i) ↔ HasLhs c q γ x := by
  have reindex (X : Unknown p m → ZMod p) :
      ∑ u, (system c').coeff (g • q) u * X u = ∑ u : Unknown p m, (system c).coeff q u * X (g • u) :=
    (Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun u => by rw [coeff_smul g c]).symm
  refine ⟨fun h X => ?_, fun h X => (h fun u => X (g • u)).trans (reindex X).symm⟩
  simpa only [inv_smul_smul] using (h fun u => X (g⁻¹ • u)).trans (reindex _)

theorem exists_listing (p : ℕ) [NeZero p] (e : Edge m) : ∃ t : Fin (p ^ 5) → Local p e.vertices, t.Surjective := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((card_local_edge (p := p) e).trans (Fintype.card_fin _).ge)
  exact ⟨_, Function.invFun_surjective f.injective⟩

/-- A fixed tuple that lists the unknowns at the edge `e`, with repetitions if there are fewer than `p ^ 5`. -/
def listing (e : Edge m) (i : Fin (p ^ 5)) : Unknown p m := ⟨e, (exists_listing p e).choose i⟩

theorem exists_listing_eq (u : Unknown p m) : ∃ i, listing u.1 i = u :=
  ((exists_listing p u.1).choose_spec u.2).imp fun _ h => by rw [listing, h]

end Forms

open Forms

/-- The universe is the set of unknowns, and the color classes are the sets `A_e`. The equations are given by relations
of arity 6. The last relation has all images under `H` of the tuples that list the color classes. -/
def formStructures (p m : ℕ) [NeZero p] [Fact (1 < p)] [NeZero m] : GridFamily p m (forms p) (Unknown p m) where
  rel c
    | .le, x => Fintype.equivFin (Edge m) (x 0).1 ≤ Fintype.equivFin (Edge m) (x 1).1
    | .equation (γ, b), x => ∃ q, HasLhs c q γ x ∧ (system c).rhs q = b
    | .listing, x => ∃ (e : Edge m) (g : H p m), ∀ i, x i = g • listing e i
  equivariance g c
    | .le, x => Iff.rfl
    | .equation (γ, b), x =>
      (MulAction.surjective g).exists.trans <| exists_congr fun q => and_congr (hasLhs_smul ..) (by rw [rhs_smul])
    | .listing, x => exists_congr fun e => (mul_left_surjective g).exists.trans <| by
      simp only [mul_smul, smul_left_cancel_iff]
  locality c c' v agree
    | .le, _, _ | .listing, _, _ => Iff.rfl
    | .equation (γ, b), x, away => exists_congr fun q => and_congr_right fun lhs : HasLhs c q γ x => by
      have elsewhere : q.1 ≠ v := by
        rintro rfl
        obtain ⟨e, -, mem⟩ := exists_edge_at q.1 0
        obtain ⟨i, rfl⟩ := lhs.exists_at mem
        exact away i mem
      simp only [agree q.1 elsewhere]

namespace Forms
variable [Fact (1 < p)] [NeZero m] (c : C₀ p m)

local notation "𝔄" => GridFamily.member (formStructures p m) c

theorem mem_solvableForms : 𝔄 ∈ solvableForms p ↔ (system c).Solvable := by
  rw [LinearSystem.solvable_def]
  refine exists_congr fun X => ⟨fun solves q => ?_, ?_⟩
  · obtain ⟨γ, x, lhs⟩ := exists_hasLhs c q
    exact (lhs X).symm.trans (solves γ _ x ⟨q, lhs, rfl⟩)
  · rintro solves γ _ x ⟨q, lhs, rfl⟩
    exact (lhs X).trans (solves q)

theorem mem_colorClass {x y : Unknown p m} : y ∈ (𝔄).colorClass x ↔ x.1 = y.1 :=
  le_antisymm_iff.symm.trans (Fintype.equivFin (Edge m)).injective.eq_iff

theorem isColored : (𝔄).IsColored (p ^ 5) where
  total _ _ := Nat.le_total _ _
  trans _ _ _ := Nat.le_trans
  small x := by
    have sub : (𝔄).colorClass x ⊆ Set.range (listing x.1) := fun y hy => (mem_colorClass c).1 hy ▸ exists_listing_eq y
    exact (Set.ncard_le_ncard sub).trans ((Finite.card_range_le _).trans_eq (Nat.card_fin _))

/-! ## The automorphisms of a color class -/

variable (x : Unknown p m)

/-- No equation has all its unknowns in one color class, since a vertex has edges in different directions. -/
theorem no_equation_in_class (γ b) (y : Fin 6 → Unknown p m) (inside : ∀ i, y i ∈ (𝔄).colorClass x) :
    ¬(𝔄).HasEquation γ b y := by
  rintro ⟨q, lhs, -⟩
  have direction (d : Fin 3) : x.1.dir = d := by
    obtain ⟨e, rfl, mem⟩ := exists_edge_at q.1 d
    obtain ⟨i, rfl⟩ := lhs.exists_at mem
    rw [(mem_colorClass c).1 (inside i)]
  exact absurd ((direction 0).symm.trans (direction 1)) (by decide)

/-- Therefore the whole group `H` acts on the class by automorphisms. -/
def toAut : H p m →* ((𝔄).induce ((𝔄).colorClass x)).Aut where
  toFun g := Iso.ofEquiv ((MulAction.toPerm g).subtypePerm fun _ => Iff.rfl) @fun
    | _, .le, _ => Iff.rfl
    | _, .listing, y => (formStructures p m).equivariance g c .listing fun i => y i
    | _, .equation (γ, b), y => iff_of_false (no_equation_in_class c x γ b (fun i => g • (y i).1) fun i => (y i).2)
        (no_equation_in_class c x γ b _ fun i => (y i).2)
  map_one' := DFunLike.ext _ _ fun y => Subtype.ext (one_smul (H p m) y.1)
  map_mul' g h := DFunLike.ext _ _ fun y => Subtype.ext (mul_smul g h y.1)

/-- There are no other automorphisms, since the tuple that lists the class must go to one of its images under `H`. -/
theorem toAut_surjective : Function.Surjective (toAut c x) := by
  intro σ
  let t (i : Fin (p ^ 5)) : ((𝔄).induce ((𝔄).colorClass x)).Elem := ⟨listing x.1 i, (mem_colorClass c).2 rfl⟩
  obtain ⟨e, g, image⟩ : ∃ (e : Edge m) (g : H p m), ∀ i, (σ (t i)).1 = g • listing e i :=
    (Iso.rel_iff σ .listing t).2 ⟨x.1, 1, fun i => (one_smul _ _).symm⟩
  obtain rfl : x.1 = e := by
    obtain ⟨i, -⟩ := exists_listing_eq x
    exact ((mem_colorClass c).1 (σ (t i)).2).trans (congrArg Sigma.fst (image i))
  refine ⟨g, DFunLike.ext _ _ fun y => Subtype.ext ?_⟩
  obtain ⟨i, listed⟩ := exists_listing_eq y.1
  rw [← (mem_colorClass c).1 y.2] at listed
  obtain rfl : t i = y := Subtype.ext listed
  exact (image i).symm

/-- The boundary of a face at its edge acts nontrivially on the class. -/
theorem exists_face_acts : ∃ f : Face m, toAut c x (T (f.boundary p)) ≠ 1 := by
  obtain ⟨f, -, occurs⟩ := x.1.exists_face p
  refine ⟨f, fun trivial => occurs ((GridAtoms.translation_fixes _ x).1 ?_ x.1 (Subset.refl _))⟩
  exact congrArg (fun σ => (σ ⟨x, (mem_colorClass c).2 rfl⟩).1) trivial

end Forms
end
end Choiceless
