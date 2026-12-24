import AESIndependence.Blocks.Flips
import Shared.Algebra.Groups.Alternating

/-!
# One non-linear step generates every even permutation

Let `H` contain the affine group, and flip some bit by a function that is not affine. Derivatives lower the degree of
that function to two, and a commutator then gives a Toffoli gate. Toffoli gates multiply functions by affine ones, until
the function is the indicator of a plane. Two planes that meet in one point give a 3-cycle.
-/

noncomputable section
namespace AESIndependence
open Equiv Module
open scoped commutatorElement

variable {V X K : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup X] [Field K]
  {H : Subgroup (Perm V)} {u w : V}

/-- `H` contains every Toffoli gate whose target is the direction `u`. -/
def HasToffoli (H : Subgroup (Perm V)) (u : V) : Prop :=
  ∀ φ ψ : Dual (ZMod 2) V, φ u = 0 → ψ u = 0 → Flips H u fun v => φ v * ψ v

section
variable (affine : affineGroup V ≤ H)
include affine

private theorem flips_affine {φ : Dual (ZMod 2) V} (h : φ u = 0) (c : ZMod 2) : Flips H u fun v => φ v + c :=
  (flips_affineGroup h c).mono affine

/-- One control of a Toffoli gate can be replaced by any other form. -/
private theorem replace_control {φ ψ : Dual (ZMod 2) V} (gate : Flips H u fun v => φ v * ψ v) (φw : φ w = 1)
    (ψw : ψ w = 0) (φu : φ u = 0) {μ : Dual (ZMod 2) V} (μu : μ u = 0) : Flips H u fun v => ψ v * μ v := by
  have step {μ : Dual (ZMod 2) V} (μu : μ u = 0) (μw : μ w = 0) : Flips H u fun v => ψ v * μ v :=
    (gate.commutator (flips_affine affine μw 0) (by simp [μu])).congr fun v => by
      simp only [map_add, φw, ψw]
      generalize φ v = a, ψ v = b, μ v = c
      revert a b c; decide
  rcases Binary.bit_cases (μ w) with μw | μw
  · exact step μu μw
  · exact ((step (μ := μ - φ) (by simp [μu, φu]) (by simp [μw, φw])).add gate).congr fun v => by
      rw [LinearMap.sub_apply]; ring

/-- One Toffoli gate gives all of them. -/
theorem hasToffoli_of_gate {φ ψ : Dual (ZMod 2) V} {z : V} (gate : Flips H u fun v => φ v * ψ v) (hu : u ≠ 0)
    (φu : φ u = 0) (ψu : ψ u = 0) (φw : φ w = 1) (ψw : ψ w = 0) (ψz : ψ z = 1) (u' : V) : HasToffoli H u' := by
  have first {μ : Dual (ZMod 2) V} (μu : μ u = 0) := replace_control affine gate φw ψw φu μu
  have same : HasToffoli H u := fun μ μ' μu μ'u => by
    rcases Binary.bit_cases (μ z) with μz | μz
    · exact replace_control affine (first μu) ψz μz ψu μ'u
    · exact ((replace_control affine (first (μ := μ - ψ) (by simp [μu, ψu])) ψz (by simp [μz, ψz]) ψu μ'u).add
        (first μ'u)).congr fun v => by rw [LinearMap.sub_apply]; ring
  obtain rfl | hu' := eq_or_ne u' 0
  · exact fun _ _ _ _ => .zero_left
  obtain ⟨g, hg, rfl⟩ := exists_linear_apply_eq hu hu'
  exact fun μ μ' h h' => .conj (affine (linearGroup_le_affineGroup hg)) hg
    (same (μ ∘ₗ (AddMonoidHom.mk' g hg).toZModLinearMap 2) (μ' ∘ₗ (AddMonoidHom.mk' g hg).toZModLinearMap 2) h h')

/-- With Toffoli gates, `H` flips `u` on the common zeros of any forms that vanish on the plane of `u` and `w`. -/
theorem flips_common_zeros (toffoli : ∀ u, HasToffoli H u) (forms : List (Dual (ZMod 2) V)) (hu : u ≠ 0) (hw : w ≠ 0)
    (ne : w ≠ u) (vanish : ∀ ψ ∈ forms, ψ u = 0 ∧ ψ w = 0) :
    Flips H u fun v => if ∀ ψ ∈ forms, ψ v = 0 then 1 else 0 := by
  induction forms generalizing u w with
  | nil => exact (flips_affine affine (φ := 0) rfl 1).congr (by simp)
  | cons ψ forms ih =>
    obtain ⟨⟨ψu, ψw⟩, rest⟩ := List.forall_mem_cons.1 vanish
    obtain ⟨φ, φw, φu⟩ := Binary.exists_form hw ne
    have gate := (toffoli u φ ψ φu ψu).add (flips_affine affine φu 0)
    refine (gate.commutator (ih hw hu ne.symm fun μ h => (rest μ h).symm) fun v => ?_).congr fun v => ?_
    · exact if_congr (forall₂_congr fun μ h => by rw [map_add, (rest μ h).1, add_zero]) rfl rfl
    · have derivative : ∀ a b : ZMod 2,
          (a + 1) * (b + 0) + (a + 1 + 0) + (a * b + (a + 0)) = if b = 0 then 1 else 0 := by
        decide
      simp only [map_add, φw, ψw, derivative, List.forall_mem_cons]
      by_cases h : ψ v = 0 <;> simp [h]

variable [Fintype V] [DecidableEq V]

/-- Some element of `H` moves exactly the four points of a given plane. -/
theorem exists_support_plane (toffoli : ∀ u, HasToffoli H u) (hu : u ≠ 0) (hw : w ≠ 0) (ne : w ≠ u) :
    ∃ g ∈ H, ∀ v, v ∈ g.support ↔ ∃ a b : ZMod 2, a • u + b • w = v := by
  let plane := Submodule.span (ZMod 2) {u, w}
  have separate (v : V) : ∃ ψ : Dual (ZMod 2) V, (∀ p ∈ plane, ψ p = 0) ∧ (ψ v = 0 → v ∈ plane) := by
    by_cases h : v ∈ plane
    · exact ⟨0, fun _ _ => rfl, fun _ => h⟩
    · obtain ⟨ψ, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem h
      exact ⟨ψ, zero, by simp [one]⟩
  choose ψ zero detects using separate
  obtain ⟨g, hg, e⟩ := flips_common_zeros affine toffoli (Finset.univ.toList.map ψ) hu hw ne
    (List.forall_mem_map.2 fun v _ => ⟨zero v u (Submodule.subset_span (by simp)),
      zero v w (Submodule.subset_span (by simp))⟩)
  refine ⟨g, hg, fun v => ?_⟩
  rw [← Submodule.mem_span_pair, show v ∈ g.support ↔ ∀ z, ψ z v = 0 by simp [e, hu]]
  exact ⟨fun h => detects v (h v), fun h z => zero z v h⟩

/-- The affine maps and the Toffoli gates generate the even permutations. -/
theorem alternatingGroup_le_of_toffoli (large : 16 ≤ Fintype.card V) (toffoli : ∀ u, HasToffoli H u) :
    alternatingGroup V ≤ H := by
  have ne {φ : Dual (ZMod 2) V} {a b : V} (ha : φ a = 1) (hb : φ b = 0) : a ≠ b := by rintro rfl; simp [ha] at hb
  obtain ⟨φ₀, u, h₀, -⟩ := Binary.exists_form_vanishing (V := V) ![] (by omega)
  obtain ⟨φ₁, w, h₁, z₁⟩ := Binary.exists_form_vanishing ![u] (by omega)
  obtain ⟨φ₂, u', h₂, z₂⟩ := Binary.exists_form_vanishing ![u, w] (by omega)
  obtain ⟨φ₃, w', h₃, z₃⟩ := Binary.exists_form_vanishing ![u, w, u'] (by omega)
  obtain ⟨g, hg, first⟩ := exists_support_plane affine toffoli (u := u) (ne h₀ (map_zero _)) (ne h₁ (map_zero _))
    (ne h₁ (z₁ 0))
  obtain ⟨g', hg', second⟩ := exists_support_plane affine toffoli (u := u') (ne h₂ (map_zero _)) (ne h₃ (map_zero _))
    (ne h₃ (z₃ 2))
  have meet : g.support ∩ g'.support = {0} := Finset.ext fun v => by
    rw [Finset.mem_inter, first, second, Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨⟨0, 0, by simp [h]⟩, 0, 0, by simp [h]⟩⟩
    rintro ⟨⟨a, b, e⟩, a', b', rfl⟩
    obtain rfl : 0 = b' := by
      simpa [show φ₃ u = 0 from z₃ 0, show φ₃ w = 0 from z₃ 1, show φ₃ u' = 0 from z₃ 2, h₃] using congrArg φ₃ e
    obtain rfl : 0 = a' := by simpa [show φ₂ u = 0 from z₂ 0, show φ₂ w = 0 from z₂ 1, h₂] using congrArg φ₂ e
    simp
  have cycle := Perm.isThreeCycle_commutatorElement meet
  have mem : ⁅g, g'⁆ ∈ H := mul_mem (mul_mem (mul_mem hg hg') (inv_mem hg)) (inv_mem hg')
  generalize ⁅g, g'⁆ = σ at cycle mem
  -- The affine group moves two points of this 3-cycle to any two points.
  obtain ⟨p, hp⟩ : ∃ p, σ p ≠ p := not_forall.1 fun h => cycle.ne_one (Equiv.ext h)
  refine Perm.alternatingGroup_le_of_threeCycle_connected fun a b => .single (or_iff_not_imp_left.2 fun hab => ?_)
  obtain ⟨k, hk, rfl, rfl⟩ := exists_affine_apply_eq hp hab
  exact ⟨_, mul_mem (mul_mem (affine hk) mem) (inv_mem (affine hk)), cycle.conj k, by simpa using hp, by simpa using hp⟩

omit [DecidableEq V] in
/-- A function with a derivative that is affine and not constant gives the Toffoli gates. -/
theorem hasToffoli_of_derivative (large : 16 ≤ Fintype.card V) (hu : u ≠ 0) {f : V → ZMod 2} (flips : Flips H u f)
    {ψ : Dual (ZMod 2) V} {c : ZMod 2} {z : V} (derivative : ∀ v, f (v + w) + f v = ψ v + c) (ψz : ψ z = 1) (u' : V) :
    HasToffoli H u' := by
  have ignores (v : V) : f (u + v) = f v := by simpa [add_comm] using flips.invariant v 1
  have ψu : ψ u = 0 := by
    have := derivative (u + 0)
    rw [add_assoc, ignores, ignores, derivative] at this
    simpa using this
  have ψw : ψ w = 0 := by
    have := derivative (0 + w)
    rw [Binary.add_cancel, add_comm, derivative] at this
    simpa using this
  obtain ⟨φ, y, φy, vanishes⟩ := Binary.exists_form_vanishing ![u, w, z] (by omega)
  have φu : φ u = 0 := vanishes 0
  have gate : Flips H u fun v => ψ v * φ v :=
    ((flips.commutator (flips_affine affine (u := w) (vanishes 1) 0) (by simp [φu])).add
      (flips_affine affine (φ := -c • φ) (by simp [φu]) 0)).congr fun v => by
        rw [derivative, LinearMap.smul_apply, smul_eq_mul]; ring
  exact hasToffoli_of_gate affine gate hu ψu φu ψz (vanishes 2) φy u'

end

variable [Fintype V] [DecidableEq V]

/-- **Lemma 8.8(b)**, for any one bit that is flipped by a function that is not affine. -/
theorem alternatingGroup_le_of_not_affine (large : 16 ≤ Fintype.card V) (affine : affineGroup V ≤ H) (hu : u ≠ 0)
    {f : V → ZMod 2} (flips : ∃ g ∈ H, ∀ v, g v = v + f v • u) (curved : ∃ v w, f (v + w) + f 0 ≠ f v + f w) :
    alternatingGroup V ≤ H := by
  refine alternatingGroup_le_of_toffoli affine large ?_
  -- Take derivatives for as long as they are not affine. Each depends on fewer directions than the one before.
  obtain ⟨s, ignores⟩ : ∃ s : Finset V, ∀ w ∉ s, ∀ v, f (v + w) = f v := ⟨.univ, by simp⟩
  induction s using Finset.strongInduction generalizing f with | _ s ih
  obtain ⟨z, w, curved⟩ := curved
  let f' (v : V) := f (v + w) + f v
  by_cases flat : ∀ v y, f' (v + y) + f' 0 = f' v + f' y
  · refine hasToffoli_of_derivative affine large hu flips (w := w) (c := f' 0) (z := z)
      (ψ := (AddMonoidHom.mk' (fun v => f' v - f' 0) fun v y => by linear_combination flat v y).toZModLinearMap 2)
      (fun v => (sub_add_cancel _ _).symm) ?_
    have differ : ∀ a b c d : ZMod 2, a + d ≠ b + c → a + b - (c + d) = 1 := by decide
    exact differ _ _ _ _ (by rwa [zero_add])
  · have hw : w ∈ s := by
      by_contra h
      exact curved (by rw [ignores w h, ← ignores w h 0, zero_add])
    refine ih _ (Finset.erase_ssubset hw) (f := f')
      ((Flips.commutator flips (flips_affine affine (u := w) (φ := 0) rfl 1) fun _ => rfl).congr (by simp [f']))
      (by simpa using flat) fun y hy v => ?_
    obtain rfl | ne := eq_or_ne y w
    · simp only [f', Binary.add_cancel]; exact add_comm _ _
    · have := ignores y (by simpa [ne] using hy)
      simp only [f', add_right_comm v y, this]

/-- **Lemma 8.8(b).** The affine group and a BCH transvection group generate the even permutations. -/
theorem alternatingGroup_le [Fintype K] [Nontrivial X] (large : 16 ≤ Fintype.card V) (four : 4 ≤ Fintype.card K)
    (affine : affineGroup V ≤ H) {x : Block V X} {y : Block V K} (hxy : x.Disjoint y) (cubic : cubicShears x y ≤ H) :
    alternatingGroup V ≤ H := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, -1}) (t := (.univ : Finset K))
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  obtain ⟨φ, one⟩ := Projective.exists_dual_eq_one (ZMod 2) (x := y.incl (c * (c + 1)))
    (by simpa [add_eq_zero_iff_eq_neg] using hc)
  let B : K →+ X := .mk' (fun k => x.proj (φ (y.incl k) • x.incl a)) (by simp [add_smul])
  have hB (k : K) : x.incl (B k) = φ (y.incl k) • x.incl a :=
    (ZMod.map_smul x.part _ _).trans (by rw [Block.part_apply, x.proj_incl])
  refine alternatingGroup_le_of_not_affine large affine (u := x.incl a) (by simpa using ha)
    (f := fun v => φ (y.incl (y.proj v ^ 3)))
    ⟨shear x _ (hxy.ignores fun k => B (k ^ 3)), cubic (shear_mem (𝓕 := cubicFunctions X y) ⟨B, 0, 0, by simp⟩ _),
      fun v => by rw [shear_apply, hB]⟩ ⟨y.incl c, y.incl 1, ?_⟩
  have expand : (c + 1) ^ 3 = c ^ 3 + 1 + c * (c + 1) + c * (c + 1) + c * (c + 1) := by ring
  simp [expand, one, Binary.add_cancel]

end AESIndependence
