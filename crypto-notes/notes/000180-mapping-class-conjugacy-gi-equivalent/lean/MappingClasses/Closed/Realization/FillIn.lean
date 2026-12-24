import MappingClasses.Closed.Realization.Kneser
import MappingClasses.Closed.Realization.Mirror
import MappingClasses.Closed.Periodic.Branched.Filling
import MappingClasses.Closed.Pushing.Defs

/-!
# The theorem of Dehn and Nielsen for closed surfaces

Suppose that two surfaces have the same fundamental group once all their punctures are filled in, and that the second
has just one puncture. Then the isomorphism is induced by a *filling*, a map that fills in all punctures of the first
surface but one, possibly after a reflection. For the genera agree, so standard generators give some filling, and
Kneser's theorem corrects it by a map of the second surface. That map cannot have degree zero, and so is an
automorphism.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched Orbifold.Shape
open scoped commutatorElement

namespace Orbifold

variable {G H : Type} [Group G] [Group H] {S T : Triangulation} {σ τ : Shape} {A : Letter → S.deck}
  {B : Letter → T.deck} {c d : ℕ → Cusp} {P : S.deck →* G} {η : T.deck →* G} {j k : ℕ} {ε : ℤ}

/-- `P` fills in all punctures, so that `G` is the fundamental group of the closed surface. -/
structure FillsIn (P : S.deck →* G) : Prop where
  surjective : Function.Surjective P
  map_around : ∀ p, P (around S p) = 1
  ker_le : P.ker ≤ Subgroup.closure (Set.range (around S))

theorem IsStandard.hole_eq_around (h : IsStandard S σ A c) (hj : j ∈ σ.holes) : A (.x j) = around S (c j) :=
  Subtype.ext (h.loop j hj)

theorem IsStandard.exists_hole (h : IsStandard S σ A c) (p : Cusp) : ∃ j ∈ σ.holes, ∃ γ : S.deck, γ.1 (c j) = p :=
  let ⟨j, hj, same⟩ := (h.existsUnique p).exists
  let ⟨γ, hγ, eq⟩ := puncture_eq_iff.1 same
  ⟨j, hj, ⟨γ, hγ⟩, eq⟩

namespace FillsIn

theorem map_hole (hP : FillsIn P) (h : IsStandard S σ A c) (hj : j ∈ σ.holes) : P (A (.x j)) = 1 :=
  h.hole_eq_around hj ▸ hP.map_around _

/-- The standard generators present the closed surface, with holes of order one. -/
theorem presents (hP : FillsIn P) (h : IsStandard S σ A c) : σ.Presents fun l => P (A l) :=
  h.map hP.surjective fun χ orders => show P.ker ≤ χ.ker from
    hP.ker_le.trans <| (Subgroup.closure_le _).2 <| Set.range_subset_iff.2 fun p => by
      obtain ⟨j, hj, γ, rfl⟩ := h.exists_hole p
      simpa [around_apply, ← h.hole_eq_around hj, hP.map_hole h hj] using orders j hj 1

/-- The fundamental group determines the genus. -/
theorem genus_eq (hP : FillsIn P) (hη : FillsIn η) : S.genus = T.genus := by
  have count {S : Triangulation} {P : S.deck →* G} (hP : FillsIn P) :
      Nat.card (G →* Multiplicative (ZMod 2)) = 2 ^ (2 * S.genus) := by
    obtain ⟨σ, A, c, h⟩ := exists_isStandard S
    exact ((hP.presents h).change_holes (σ' := ⟨S.genus, [], .nil⟩) (l := []) (x := 1) id h.genus_eq_genus
      (by simp) .slnil (fun _ hj _ => hP.map_hole h hj) nofun nofun).card_hom nofun
  have := Nat.pow_right_injective le_rfl ((count hP).symm.trans (count hη))
  omega

/-- The group of a closed surface is not a retract of the deck group. For the deck group has a quotient in which the
loop around the puncture is central and not trivial, and there the commutators do not depend on how the handles are
lifted. -/
theorem no_section (hη : FillsIn η) (h : IsStandard T τ B d) (one : τ.holes = [k]) (pos : 0 < τ.genus)
    (s : G →* T.deck) : ¬ ∀ x, η (s x) = x := fun back => by
  obtain ⟨g, _, nodup⟩ := τ
  subst one
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  -- The quotient is the dihedral group of order `8`.
  obtain ⟨a, b, z, relator, ha, hb, ne⟩ :
      ∃ a b z : DihedralGroup 4, z * ⁅a, b⁆ = 1 ∧ z * a = a * z ∧ z * b = b * z ∧ z ≠ 1 :=
    ⟨.r 1, .sr 0, .r 2, by decide⟩
  obtain ⟨f, values⟩ := h.exists_hom_of_relator (Y := fun | .a 0 => a | .b 0 => b | .x _ => z | _ => 1)
    (by simpa [Shape.relator, List.range_succ_eq_map, Function.comp_def] using relator)
  have hole : f (B (.x k)) = z := values (.x k) (.head _)
  have central (γ) : Commute z (f γ) := h.mem (K := (Subgroup.centralizer {z}).comap f) (fun l hl _ eq => by
    rw [values l hl, eq]
    obtain (_ | _) | (_ | _) | _ := l <;> simp [ha, hb]) γ z rfl
  have le : η.ker ≤ (Subgroup.zpowers z).comap f :=
    hη.ker_le.trans <| (Subgroup.closure_le _).2 <| Set.range_subset_iff.2 fun p => by
      obtain ⟨j, hj, γ, rfl⟩ := h.exists_hole p
      obtain rfl := List.mem_singleton.1 hj
      exact ⟨1, by simp [around_apply, ← h.hole_eq_around hj, hole, ← (central γ).eq]⟩
  have left (γ δ) : ⁅f (s (η γ)), f δ⁆ = ⁅f γ, f δ⁆ := by
    obtain ⟨n, eq⟩ := le (η.eq_iff.1 (back (η γ)))
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq] at eq
    rw [← eq, commutatorElement_def, mul_assoc (f γ), ((central δ).zpow_left n).eq]
    group
  have handles : commutators (g + 1) (fun l => f (s (η (B l)))) = commutators (g + 1) fun l => f (B l) :=
    congrArg List.prod (List.map_congr_left fun i _ => (left ..).trans
      (inv_injective (by simpa using left (B (.b i)) (B (.a i)))))
  have relators : f (s (η (Shape.relator ⟨g + 1, [k], nodup⟩ B))) = f (Shape.relator ⟨g + 1, [k], nodup⟩ B) := by
    simp [h.relator]
  simp only [map_relator] at relators
  rw [relator_eq_mul, relator_eq_mul, handles] at relators
  simp [hη.map_hole h (.head _), hole, ne] at relators

end FillsIn

/-- Standard generators show how to fill in all punctures but one. -/
theorem IsStandard.exists_keeps (hA : IsStandard S σ A c) (hB : IsStandard T τ B d) (one : τ.holes = [k])
    (genus : σ.genus = τ.genus) (hj : j ∈ σ.holes) : ∃ m : S.deck →* T.deck, Keeps m (c j) ∧
      ∀ l ∈ σ.letters, m (A l) = withHoles B (fun i => if i = j then B (.x k) else 1) l := by
  have presents := hB.change_holes (σ' := σ) (l := [k]) (x := fun i => if i = j then B (.x k) else 1) (fun _ => j) genus
    (one ▸ .refl _) (by simpa) (by simp +contextual [one]) (by simp +contextual) (by simp)
  obtain ⟨m, values⟩ := hA.exists_hom_of_relator presents.relator
  have holes {i} (hi : i ∈ σ.holes) : m (around S (c i)) = if i = j then B (.x k) else 1 :=
    hA.hole_eq_around hi ▸ values (.x i) hi
  have hk : k ∈ τ.holes := one ▸ .head _
  refine ⟨m, ⟨presents.mem (K := m.range) fun l hl => ⟨_, values l hl⟩, le_antisymm ?_ ((Subgroup.closure_le _).2 ?_),
    d k, by rw [holes hj, ite_eq_left rfl, hB.hole_eq_around hk]⟩, values⟩
  · have : (Subgroup.closure (around S '' {y | S.puncture y ≠ S.puncture (c j)})).Normal :=
      Subgroup.closure_normal fun _ ⟨y, other, eq⟩ γ => Subgroup.subset_closure
        ⟨γ.1 y, (puncture_deck_apply γ.2 y).trans_ne other, eq ▸ around_apply γ y⟩
    refine hA.ker_le_of_pow_mem presents values _ fun i hi => ?_
    by_cases same : i = j
    · simp [withHoles, same, hB.orderOf_hole hk]
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (hA.hole_eq_around hi ▸
        Set.mem_image_of_mem _ fun eq => same ((hA.existsUnique _).unique ⟨hi, eq⟩ ⟨hj, rfl⟩))) _
  · rintro _ ⟨y, other, rfl⟩
    obtain ⟨i, hi, γ, rfl⟩ := hA.exists_hole y
    have ne : i ≠ j := fun same => other (same ▸ puncture_deck_apply γ.2 _)
    simp [around_apply, holes hi, ne]

/-- The theorem of Dehn, Nielsen and Baer: an endomorphism that takes peripheral loops to peripheral loops is induced by
a class. -/
theorem exists_induced (χ : T.deck →* T.deck) (loops : ∀ x, ∃ y, χ (around T x) = around T y) :
    ∃ (Φ : Perm Cusp) (hΦ : IsLift T T Φ), ∀ γ, hΦ.deckEquiv γ = χ γ := by
  classical
  obtain ⟨h, eq⟩ : ∃ h : Perm Cusp → Perm Cusp, ∀ γ hγ, h γ = (χ ⟨γ, hγ⟩).1 :=
    ⟨fun γ => if hγ : γ ∈ T.deck then (χ ⟨γ, hγ⟩).1 else 1, fun _ hγ => dite_eq_left hγ⟩
  have peripheral : IsPeripheralHom T T h :=
    ⟨fun γ hγ => eq γ hγ ▸ (χ _).2,
      fun γ hγ δ hδ => by rw [eq γ hγ, eq δ hδ, eq _ (mul_mem hγ hδ), ← Subgroup.coe_mul, ← map_mul]; rfl,
      fun x => (loops x).imp fun _ loop => (eq _ (T.loop_mem x)).trans (congrArg Subtype.val loop)⟩
  obtain ⟨Φ, hΦ, conj⟩ := peripheral.exists_isLift le_rfl
  exact ⟨Φ, hΦ, fun γ => Subtype.ext ((conj _ γ.2).trans (eq _ γ.2))⟩

/-- A map of degree `±1` is invertible, since its square is. -/
private theorem bijective_of_loops {θ : T.deck →* T.deck} (sign : ε = 1 ∨ ε = -1)
    (loops : ∀ p, ∃ p', θ (around T p) = around T p' ^ ε) : Function.Bijective θ := by
  choose image loops using loops
  obtain ⟨φ, hφ, same⟩ := exists_induced (θ.comp θ) fun p =>
    ⟨image (image p), by obtain rfl | rfl := sign <;> simp [loops]⟩
  have square : θ ∘ θ = hφ.deckEquiv := funext fun γ => (same γ).symm
  exact ⟨.of_comp (square ▸ hφ.deckEquiv.injective), .of_comp (square ▸ hφ.deckEquiv.surjective)⟩

/-- The isomorphism is a filling, followed by a map `θ` that keeps or reverses the loop around the puncture. -/
theorem FillsIn.exists_automorphism [T.IsClosed] (hP : FillsIn P) (hη : FillsIn η) (v : Cusp) :
    ∃ (m : S.deck →* T.deck) (θ : T.deck →* T.deck) (ε : ℤ), Keeps m v ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ p, ∃ p', θ (around T p) = around T p' ^ ε) ∧ ∀ γ, η (θ (m γ)) = P γ := by
  obtain ⟨σ, A, c, hA⟩ := exists_isStandard S
  obtain ⟨τ, B, d, hB⟩ := exists_isStandard T
  obtain ⟨k, one⟩ := List.length_eq_one_iff.1 (hB.vertices_eq_length.symm.trans IsClosed.vertices_eq)
  have hk : k ∈ τ.holes := one ▸ .head _
  have genus : σ.genus = τ.genus := by rw [← hA.genus_eq_genus, ← hB.genus_eq_genus, hP.genus_eq hη]
  obtain ⟨j, hj, under⟩ := (hA.existsUnique v).exists
  obtain ⟨m, keeps, fills⟩ := hA.exists_keeps hB one genus hj
  -- The handles of the first surface describe a map from the second one to itself.
  have presents := (hP.presents hA).change_holes (σ' := τ) (l := []) (x := 1) id genus.symm (by simp) (by simp)
    (fun _ hj _ => hP.map_hole hA hj) (fun _ _ _ => rfl) nofun
  have hyperbolic : τ.IsHyperbolic fun l => η (B l) := by
    have : (2 : ℚ) ≤ τ.genus := mod_cast IsClosed.two_le_genus.trans hB.genus_eq_genus.le
    simp only [Shape.IsHyperbolic, one, List.map_singleton, List.sum_singleton, hη.map_hole hB hk, orderOf_one]
    push_cast
    linarith
  obtain ⟨Y, ε, lies, relator, degree, hole⟩ := hB.kneser (η := η) (τ := id)
    ⟨hη.presents hB, fun j hj => by simp [hη.map_hole hB hj]⟩
    hyperbolic presents.relator (by simp) fun _ _ => ⟨0, by simp [withHoles]⟩
  obtain ⟨δ, hole⟩ := isConj_iff.1 (hole k hk)
  obtain ⟨θ, values⟩ := hB.exists_hom_of_relator relator
  refine ⟨m, θ, ε, keeps.congr under, degree.resolve_left fun zero => ?_, fun p => ?_,
    hA.hom_ext (f := η.comp (θ.comp m)) fun l hl => (congrArg (η <| θ ·) (fills l hl)).trans ?_⟩
  · -- A map of degree zero would lift the group of the closed surface to the deck group.
    obtain ⟨s, values⟩ := presents.exists_hom Y relator (by simp [one, ← hole, zero])
    exact hη.no_section hB one (hB.genus_eq_genus ▸ Nat.zero_lt_of_lt IsClosed.two_le_genus) s
      (presents.hom_ext (f := η.comp s) (f' := .id G) fun l hl => (congrArg η (values l hl)).trans (lies l hl))
  · obtain ⟨i, hi, γ, rfl⟩ := hB.exists_hole p
    obtain rfl := List.mem_singleton.1 (one ▸ hi)
    refine ⟨(θ γ * δ).1 (d i), ?_⟩
    rw [around_apply, around_apply, ← hB.hole_eq_around hi, conj_zpow, map_mul, map_mul, values (.x i) hi, ← hole]
    simp [mul_assoc]
  have handle {l} (hl : l ∈ τ.letters) := (congrArg η (values l hl)).trans (lies l hl)
  obtain i | i | i := l
  · exact handle (l := .a i) (genus.symm.trans_gt hl)
  · exact handle (l := .b i) (genus.symm.trans_gt hl)
  · rw [hP.map_hole hA hl, withHoles]
    split
    exacts [handle (l := .x k) hk, by simp]

/-- **Dehn and Nielsen.** With the right orientation on the first surface, the isomorphism is induced by a filling. -/
theorem FillsIn.exists_keeps [T.IsClosed] (hP : FillsIn P) (hη : FillsIn η) (v : Cusp) : ∃ ε, (ε = 1 ∨ ε = -1) ∧
    ∀ {r S'} (h : IsSignedLift r ε S' S), ∃ m : S'.deck →* T.deck, Keeps m (r⁻¹ v) ∧ ∀ γ, η (m γ) = P (h.equiv γ) := by
  obtain ⟨m, θ, ε, keeps, sign, loops, agrees⟩ := hP.exists_automorphism hη v
  have bijective := bijective_of_loops sign loops
  have square : ε * ε = 1 := by obtain rfl | rfl := sign <;> rfl
  refine ⟨ε, sign, fun {r S'} h => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  rw [show r⁻¹ (r v) = v by simp]
  refine ⟨θ.comp (m.comp h.equiv.toMonoidHom), ⟨bijective.2.comp (keeps.surjective.comp h.equiv.surjective),
    le_antisymm (fun γ one => ?_) ((Subgroup.closure_le _).2 ?_), ?_⟩, fun _ => agrees _⟩
  · have le : m.ker ≤
        (Subgroup.closure (around S' '' {y | S'.puncture y ≠ S'.puncture v})).map h.equiv.toMonoidHom := by
      rw [keeps.ker, Subgroup.closure_le, Set.image_subset_iff]
      exact r.surjective.forall.2 fun y other => ⟨around S' y ^ ε,
        zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (mt h.puncture_eq_iff.2 other))) ε,
        by simp [h.equiv_around, ← zpow_mul, square]⟩
    obtain ⟨δ, mem, eq⟩ := le (bijective.1 (one.trans θ.map_one.symm))
    exact h.equiv.injective eq ▸ mem
  · rintro _ ⟨y, other, rfl⟩
    simp [h.equiv_around, keeps.eq_one (γ := around S (r y)) (mt h.puncture_eq_iff.1 other) (S.loop_apply_self _)]
  · obtain ⟨p, eq⟩ := keeps.loop
    exact (loops p).imp fun p' image => by simp [h.equiv_around, eq, image, ← zpow_mul, square]

end Orbifold

end MappingClasses
