import AESIndependence.Blocks.Binary
import AESIndependence.Blocks.Shears
import AESIndependence.Angles.Orbits
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Orbits of characters, for shears

Conjugating the shear that adds `f` by a map `g` of the other blocks gives the shear that adds `f ∘ g`. So Lemma 8.3
asks how often a character of the functions vanishes on all the `f ∘ g`. This file says so, and has two ways of
counting.
-/

noncomputable section
namespace AESIndependence
open Equiv

variable {V X ι : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup X]

/-- The values of a block of bits form a space of bits. -/
abbrev Block.module (x : Block V X) : Module (ZMod 2) X :=
  AddCommGroup.zmodModule fun a => x.incl_eq_zero.1 (by rw [map_nsmul, ZModModule.char_nsmul_eq_zero])

omit [Module (ZMod 2) V] in
theorem ignores_sub_part (x : Block V X) (f : V → X) : Ignores x fun v => f (v - x.part v) := fun v a => by simp

/-- All the shears with the target `x`. The function is evaluated with that block set to zero. -/
def shearFamily (x : Block V X) : Involutions (V → X) (Perm V) where
  toFun f := shear x _ (ignores_sub_part x f)
  map_add f f' := Equiv.ext fun v => by
    have same (a : X) : v + x.incl a - x.part (v + x.incl a) = v - x.part v := by simp
    rw [Perm.mul_apply, shear_apply, shear_apply, shear_apply, same, Pi.add_apply, x.incl.map_add]
    abel
  add_self := letI := x.module; ZModModule.add_self

theorem shearFamily_apply {x : Block V X} {f : V → X} (h : Ignores x f) (v : V) :
    shearFamily x f v = v + x.incl (f v) := by
  rw [← h v (-x.proj v), map_neg, ← sub_eq_add_neg]; rfl

theorem mem_shears_iff_family {x : Block V X} {𝓕 : AddSubgroup (V → X)} (h𝓕 : ∀ f ∈ 𝓕, Ignores x f) (g : Perm V) :
    g ∈ shears x 𝓕 ↔ ∃ f : 𝓕, shearFamily x f = g :=
  ⟨fun ⟨f, hf, i, e⟩ => ⟨⟨f, hf⟩, Equiv.ext fun v => (shearFamily_apply i v).trans (e v).symm⟩,
    fun ⟨f, e⟩ => ⟨f, f.2, h𝓕 f f.2, e ▸ shearFamily_apply (h𝓕 f f.2)⟩⟩

theorem shearFamily_mul {x : Block V X} {f : V → X} (h : Ignores x f) {g : Perm V}
    (commutes : ∀ v a, g (v + x.incl a) = g v + x.incl a) :
    shearFamily x f * g = g * shearFamily x fun v => f (g v) := Equiv.ext fun v => by
  have h' : Ignores x fun v => f (g v) := fun v a => (congrArg f (commutes v a)).trans (h _ a)
  rw [Perm.mul_apply, Perm.mul_apply, shearFamily_apply h, shearFamily_apply h', commutes]

/-- **Lemma 8.3, for shears.** The `y i` are the elements of a group `Y` that does not read the block `x`. -/
theorem spreads_shears [Fintype V] (x : Block V X) {𝓕 : AddSubgroup (V → X)} (h𝓕 : ∀ f ∈ 𝓕, Ignores x f)
    {Y : Subgroup (Perm V)} {p : ℝ} (μ : Law ι) (y : ι → Perm V) (hY : ∀ g, g ∈ Y ↔ ∃ i, y i = g)
    (commutes : ∀ i v a, y i (v + x.incl a) = y i v + x.incl a)
    (escape : ∀ χ : Character (V → X), (∃ i, ∃ f ∈ 𝓕, (χ fun v => f (y i v)) ≠ 0) →
      (μ.pr fun i => ∀ f ∈ 𝓕, (χ fun v => f (y i v)) = 0) ≤ p) : Spreads (shears x 𝓕) Y p := by
  have := Finite.of_injective _ x.incl_injective
  refine Spreads.of_characters (shearFamily x) μ (fun f : 𝓕 => shearFamily x f.1) y (fun i f v => f.1 (y i v))
    (mem_shears_iff_family h𝓕) hY (fun i f => shearFamily_mul (h𝓕 f.1 f.2) (commutes i)) fun χ ⟨i, f, h⟩ => ?_
  refine le_trans (μ.pr_mono ?_) (escape χ ⟨i, f.1, f.2, h⟩)
  exact fun _ all f hf => all ⟨f, hf⟩

/-! ## Counting -/

/-- An event that holds at most once on each line `g + φ c` is unlikely. -/
theorem pr_le_of_lines {A C : Type} [AddCommGroup A] [Finite A] [Fintype C] [Nonempty C] (φ : C → A) {E : A → Prop}
    (once : ∀ g c c', E (g + φ c) → E (g + φ c') → c = c') : (unif A).pr E ≤ (Fintype.card C : ℝ)⁻¹ := by
  classical
  calc (unif A).pr E = (unif C).ex fun c => (unif A).pr fun g => E (g + φ c) := by
        simp only [pr_unif_comp (law_add_right _) E, Law.ex_const]
    _ = (unif A).ex fun g => (unif C).pr fun c => E (g + φ c) := Law.ex_comm _ _ _
    _ ≤ _ := Law.ex_le_const _ fun g => by
      rw [pr_unif, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_one.2 fun c hc c' hc' => once g c c' (by simpa using hc) (by simpa using hc')

/-- The Schwartz–Zippel lemma for a power of `y + g`, where `g` is uniform in a space of functions. -/
theorem pr_pow_mem_le {P K : Type} [Fintype P] [Field K] [Fintype K] {𝓖 : AddSubgroup (P → K)}
    (closed : ∀ c : K, ∀ g ∈ 𝓖, c • g ∈ 𝓖) {L : Submodule K (P → K)} (y : P → K) {n : ℕ} (g₀ : 𝓖)
    (out : (fun v => (y v + g₀.1 v) ^ n) ∉ L) :
    ((unif 𝓖).pr fun g => (fun v => (y v + g.1 v) ^ n) ∈ L) ≤ n / Fintype.card K := by
  classical
  let _ := Fintype.ofFinite 𝓖
  obtain ⟨W, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem out
  let span : (𝓖 → K) →+ 𝓖 := .mk' (fun c => ⟨∑ g, c g • g.1, sum_mem fun g _ => closed _ _ g.2⟩)
    fun c c' => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
  have span_apply (c : 𝓖 → K) (v : P) : (span c).1 v = ∑ g : 𝓖, c g * g.1 v := Finset.sum_apply v _ _
  have onto : Function.Surjective span := fun g =>
    ⟨fun h => if h = g then 1 else 0, Subtype.ext (funext fun v => by simp [span_apply])⟩
  obtain ⟨p, degree, value⟩ : HasDegreeLE (fun c => W fun v => (y v + (span c).1 v) ^ n) (n * 1) :=
    (HasDegreeLEIn.sum (I := .univ) fun v _ => ((HasDegreeLEIn.affine .univ (fun g : 𝓖 => g.1 v) (y v)).pow n).mul_const
      (W fun w => if v = w then 1 else 0)).congr fun c => by
        rw [W.pi_apply_eq_sum_univ fun v => (y v + (span c).1 v) ^ n]
        simp only [span_apply, smul_eq_mul, add_comm (y _), mul_comm (c _)]
  obtain ⟨c₀, rfl⟩ := onto g₀
  have nonzero : p ≠ 0 := fun h => by simpa [h, one] using value c₀
  rw [← pr_unif_comp (law_of_surjective span onto)]
  refine (Law.pr_mono _ fun c h => (value c).symm.trans (zero _ h)).trans ?_
  rw [pr_unif]
  exact MvPolynomial.schwartz_zippel nonzero (by omega)

end AESIndependence
