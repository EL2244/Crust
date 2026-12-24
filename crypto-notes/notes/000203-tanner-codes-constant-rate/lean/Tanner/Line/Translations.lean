import Tanner.Line.Action
import Tanner.Line.SmallOrbit

/-!
# The orbit of `∞` under a subgroup of `SL₂ (K)`

Over an extension `L` in which quadratic equations can be solved, a fractional linear map other than the identity fixes
one or two points, and the maps that fix only `∞` are the translations. So `SmallOrbit.lean` applies: if a subgroup
contains more than three translations and a lower unitriangular matrix, then the finite points in the orbit of `∞`
are exactly the amounts by which it translates. Matrices act from the left here.
-/

noncomputable section

namespace Tanner.Dickson
open SL₂ ProjectiveLine OnePoint
open Matrix.SpecialLinearGroup (mapGL transvection_add transvection_inv)
open scoped MatrixGroups

variable {K L : Type} [Field K] [Field L] [DecidableEq L] [Algebra K L] (G : Subgroup SL(2, K))

/-- The `c` for which `G` contains the translation `y ↦ y + c`. -/
def translations : AddSubgroup K where
  carrier := {c | upper c ∈ G}
  zero_mem' := by simp
  add_mem' hc hc' := by simpa [transvection_add] using G.mul_mem hc hc'
  neg_mem' hc := by simpa only [Set.mem_ofPred, transvection_inv] using G.inv_mem hc

variable (L) in
/-- The group of permutations of the line over `L` that `G` induces. -/
def permutations : Subgroup (Equiv.Perm (OnePoint L)) := G.map ((MulAction.toPermHom _ _).comp (mapGL L))

variable {G} (L) in
/-- The permutation that `g ∈ G` induces. -/
def permutation {g : SL(2, K)} (hg : g ∈ G) : permutations L G := ⟨_, g, hg, rfl⟩

@[simp] theorem permutation_smul {g : SL(2, K)} (hg : g ∈ G) (x : OnePoint L) :
    permutation L hg • x = mapGL L g • x := rfl

variable (L) in
/-- The translations of `G`, as permutations. -/
def translate : Multiplicative (translations G) →* permutations L G :=
  .mk' (fun c => permutation L c.toAdd.2) fun c c' => Subtype.ext <| Equiv.ext fun x =>
    show mapGL L (upper (c.toAdd + c'.toAdd : K)) • x =
        mapGL L (upper (c.toAdd : K)) • mapGL L (upper (c'.toAdd : K)) • x by
      rw [upper, transvection_add, map_mul, mul_smul]

theorem translate_smul (c : Multiplicative (translations G)) (x : OnePoint L) :
    translate L G c • x = x.map (· + algebraMap K L c.toAdd) := by
  show mapGL L (upper (c.toAdd : K)) • x = _
  cases x <;> simp [smul_infty_eq_ite, smul_some_eq_ite]

theorem translate_injective : Function.Injective (translate L G) := fun c c' h => by
  simpa [translate_smul] using congrArg (· • ((0 : L) : OnePoint L)) h

/-- An element that fixes only `∞` is a scalar multiple of a translation. -/
theorem entries_of_fixesOnly {g : SL(2, K)} (h : FixesOnly (mapGL L g) (∞ : OnePoint L)) :
    g 1 0 = 0 ∧ g 1 1 = g 0 0 := by
  have corner : g 1 0 = 0 := by simpa [smul_infty_eq_self_iff] using h.smul_eq
  refine ⟨corner, (algebraMap K L).injective (of_not_not fun ne => ?_)⟩
  have := h ↑(algebraMap K L (g 0 1) / (algebraMap K L (g 1 1) - algebraMap K L (g 0 0)))
  simp [smul_coe_eq_self_iff, corner, mul_div_cancel₀ _ (sub_ne_zero.2 ne)] at this

variable [Fintype K]

/-- If `G` contains a scalar multiple `g` of a translation, then it contains the translation `g ^ (|K| + 1)`. -/
theorem mem_translations_of_entries {g : SL(2, K)} (hg : g ∈ G) (corner : g 1 0 = 0) (diag : g 1 1 = g 0 0) :
    g 0 0 * g 0 1 ∈ translations G := by
  have sign : g 0 0 * g 0 0 = 1 := by simpa [corner, diag] using det_eq g
  have powers (n : ℕ) : g.val ^ n = g 0 0 ^ n • (upper (n * (g 0 0 * g 0 1))).val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, corner, diag, pow_succ]
      grind
  have : g ^ (Fintype.card K + 1) = upper (g 0 0 * g 0 1) := Subtype.ext <| by
    rw [g.coe_pow, powers, pow_succ, FiniteField.pow_card, sign, one_smul, Nat.cast_succ,
      FiniteField.cast_card_eq_zero, zero_add, one_mul]
  exact show upper _ ∈ G from this ▸ G.pow_mem hg _

/-- The translations are the identity and the permutations that fix only `∞`. -/
theorem mem_range_translate (σ : permutations L G) :
    σ ∈ (translate L G).range ↔ σ = 1 ∨ FixesOnly σ (∞ : OnePoint L) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine or_iff_not_imp_left.2 fun ne x => ?_
    have : c ≠ 1 := fun one => ne (by rw [one, map_one])
    cases x <;> simp [translate_smul, this]
  · rintro (rfl | only)
    · exact Subgroup.one_mem _
    obtain ⟨_, g, hg, rfl⟩ := σ
    obtain ⟨corner, diag⟩ := entries_of_fixesOnly (L := L) (g := g) only
    refine ⟨.ofAdd ⟨_, mem_translations_of_entries G hg corner diag⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
    have sign : algebraMap K L (g 0 0) * algebraMap K L (g 0 0) = 1 := by
      simpa [corner, diag] using congrArg (algebraMap K L) (det_eq g)
    have ne : g 0 0 ≠ 0 := fun zero => by simp [zero] at sign
    show mapGL L (upper (g 0 0 * g 0 1)) • x = mapGL L g • x
    cases x <;> simp [smul_infty_eq_ite, smul_some_eq_ite, corner, diag, ne]
    grind

open Polynomial in
variable (K) in
/-- Over some finite extension, every element of `SL₂ (K)` has a fixed point. -/
theorem exists_extension_with_fixed_points : ∃ (L : Type) (_ : Field L) (_ : DecidableEq L) (_ : Algebra K L),
    Finite L ∧ ∀ g : SL(2, K), ∃ x : OnePoint L, mapGL L g • x = x := by
  classical
  let quadratic (c : K × K) : K[X] := X ^ 2 + C c.1 * X + C c.2
  have monic (c) : (quadratic c).Monic := by unfold quadratic; monicity!
  have deg (c) : (quadratic c).degree = 2 := by unfold quadratic; compute_degree!
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ c, quadratic c := ⟨_, rfl⟩
  refine ⟨p.SplittingField, inferInstance, inferInstance, inferInstance, inferInstance, fun g => ?_⟩
  by_cases corner : g 1 0 = 0
  · exact ⟨∞, by simp [smul_infty_eq_self_iff, corner]⟩
  let c := ((g 1 1 - g 0 0) / g 1 0, -g 0 1 / g 1 0)
  have ne : p ≠ 0 := hp ▸ (monic_prod_of_monic _ _ fun c _ => monic c).ne_zero
  have dvd : quadratic c ∣ p := hp ▸ Finset.dvd_prod_of_mem quadratic (Finset.mem_univ c)
  obtain ⟨y, root⟩ := ((SplittingField.splits p).of_dvd (Polynomial.map_ne_zero ne)
    (Polynomial.map_dvd _ dvd)).exists_eval_eq_zero (by rw [degree_map, deg]; decide)
  have := (_root_.map_ne_zero (algebraMap K p.SplittingField)).2 corner
  refine ⟨y, ?_⟩
  simp [quadratic, c, smul_coe_eq_self_iff] at root ⊢
  grind

/-- **The orbit of `∞`.** Let `G` contain more than three translations and a lower unitriangular matrix other than `1`.
Then `G` translates by the image `g₀₀ / g₁₀` of `∞` under any `g ∈ G` that moves it. -/
theorem div_mem_translations (large : 3 < Nat.card (translations G)) {b : K} (hb : lower b ∈ G) (ne : b ≠ 0)
    {g : SL(2, K)} (hg : g ∈ G) (moves : g 1 0 ≠ 0) : g 0 0 / g 1 0 ∈ translations G := by
  obtain ⟨L, _, _, _, _, fixed⟩ := exists_extension_with_fixed_points K
  have := Fintype.ofFinite L
  have := Fintype.ofFinite (permutations L G)
  have : Nontrivial (OnePoint L) := nontrivial_of_ne _ _ (coe_ne_infty 0)
  have one_or_two : FixesOneOrTwo (permutations L G) (OnePoint L) := by
    constructor <;> rintro ⟨_, g, _, rfl⟩
    · exact fixed g
    · exact fun hxy hxz hyz hx hy hz =>
        Subtype.ext (Equiv.ext (smul_eq_self_of_three (g := mapGL L g) hxy hxz hyz hx hy hz))
  have only_zero : FixesOnly (permutation L hb) ((0 : L) : OnePoint L) := fun x => by
    cases x <;> simp [smul_infty_eq_self_iff, smul_coe_eq_self_iff, ne]
  have same_size : Nat.card (translate L G).range = Nat.card (translations G) :=
    Nat.card_range_of_injective (translate_injective G)
  have image : permutation L hg • (∞ : OnePoint L) = ↑(algebraMap K L (g 0 0 / g 1 0)) := by
    simp [smul_infty_eq_ite, moves]
  have mem := MulAction.mem_orbit (∞ : OnePoint L) (permutation L hg)
  rw [one_or_two.orbit_eq_insert (mem_range_translate G) (same_size ▸ large) only_zero (by simp), image] at mem
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := mem.resolve_left (by simp)
  simp only [translate_smul, map_some, zero_add, coe_eq_coe] at hc
  exact (algebraMap K L).injective hc ▸ c.toAdd.2

end Tanner.Dickson
