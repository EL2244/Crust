import ShallowCiphers.Background.Depth

/-! # Properties of any size and density

A property is a circuit that reads a truth table (Definition 9.1). One that rejects all shallow functions tells them
from random tables, with an advantage that is at least its density. So pseudorandom formulas exclude natural properties,
which is the easy half of Proposition 8.4. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {μ n e e' Z Z' : ℕ} {a a' ε : ℝ}

/-- The fraction of all tables that A accepts. -/
def density (A : Table μ → F2) : ℝ := (unif (Table μ)).pr (A · = 1)

/-- Some circuit of size Z accepts a fraction a of all tables on μ variables and rejects all those of depth e. -/
def PropertyExists (μ e Z : ℕ) (a : ℝ) : Prop :=
  ∃ A : Table μ → F2, HasCirc A Z ∧ a ≤ density A ∧ ∀ f, HasDepth f e → A f = 0

theorem not_naturalPropertiesExist_iff :
    ¬NaturalPropertiesExist ↔ ∃ d, ∀ᶠ μ in atTop, ¬PropertyExists μ (d * μ.log2) (2 ^ μ) (1 / 2) :=
  not_forall.trans (exists_congr fun _ => not_frequently)

theorem PropertyExists.mono (h : PropertyExists μ e Z a) (depth : e' ≤ e) (size : Z ≤ Z') (density : a' ≤ a) :
    PropertyExists μ e' Z' a' :=
  let ⟨A, small, dense, rejects⟩ := h
  ⟨A, small.mono size, density.trans dense, fun f shallow => rejects f (shallow.mono depth)⟩

/-- A property on few variables is also one on more variables: it reads the part of the table where the others are 0. -/
theorem PropertyExists.more_variables (h : PropertyExists μ e Z a) (le : μ ≤ n) : PropertyExists n e Z a := by
  obtain ⟨A, small, dense, rejects⟩ := h
  refine ⟨fun f => A fun x => f (resize μ n x), small.comp_proj (by fun_prop), ?_,
    fun f shallow => rejects _ (shallow.comp_proj isProj_resize)⟩
  rwa [density, ← law_restrict (resize_injective le)] at dense

/-! ## A property is a distinguisher -/

theorem PropertyExists.density_le (h : PropertyExists μ e Z a) (random : CanLookRandom μ (HasDepth · e) Z ε) :
    a ≤ ε := by
  obtain ⟨A, small, dense, rejects⟩ := h
  obtain ⟨D, shallow, secure⟩ := random
  have never : D.pr (A · = 1) = 0 := Law.pr_eq_zero_iff.2 fun f drawn => F2.ne_one_iff.2 (rejects f (shallow f drawn))
  rw [density] at dense
  linarith [(abs_le.1 (secure A small)).1]

/-- Any advantage below 1/2 is small enough. -/
theorem no_natural_properties_of_canLookRandom {d : ℕ} (small : ε < 1 / 2)
    (random : ∀ᶠ μ in atTop, CanLookRandom μ (HasDepth · (d * μ.log2)) (2 ^ μ) ε) : ¬NaturalPropertiesExist :=
  not_naturalPropertiesExist_iff.2 ⟨d, random.mono fun _ random property => small.not_ge (property.density_le random)⟩

theorem no_natural_properties (formulas : PseudorandomFormulasExist) : ¬NaturalPropertiesExist := by
  obtain ⟨d, random⟩ := formulas 1
  refine no_natural_properties_of_canLookRandom (d := d) (ε := 1 / 2 ^ 2) (by norm_num) ?_
  filter_upwards [random, eventually_ge_atTop 2] with μ random large
  rw [pow_one] at random
  exact random.mono (fun _ => id) le_rfl (one_div_pow_le_one_div_pow_of_le one_le_two large)

end ShallowCiphers
