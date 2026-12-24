import Foundations.Bits.Degree
import Foundations.Math.Span
import Foundations.Prob.Hash

/-! Uniform maps whose output bits belong to a space of functions: how to prescribe one value, and extraction by
evaluating at a random point. -/

noncomputable section

namespace Pke

variable {W R : Type} [AddCommGroup R] [Module F2 R] [Bits R] [LinearBits R]

/-- The string-valued maps such that each output bit, as a function of the argument, belongs to `C`. -/
def mapsIn (C : Submodule F2 (W → F2)) (R : Type) [AddCommGroup R] [Bits R] [LinearBits R] : AddSubgroup (W → R) where
  carrier := {a | ∀ i, (fun z => bit i (a z)) ∈ C}
  add_mem' ha hb i := by
    simp only [Pi.add_apply, LinearBits.bit_add]
    exact C.add_mem (ha i) (hb i)
  zero_mem' i := by
    simp only [Pi.zero_apply, bit_zero]
    exact C.zero_mem
  neg_mem' {a} ha := by
    rwa [neg_eq_of_add_eq_zero_left (funext fun z => LinearBits.add_self (a z) : a + a = 0)]

variable {C : Submodule F2 (W → F2)}

theorem smul_mem_mapsIn {J : W → F2} (hJ : J ∈ C) (c : R) : (fun z => J z • c) ∈ mapsIn C R := fun i => by
  simp only [bit_smul, mul_comm (J _)]
  exact C.smul_mem (bit i c) hJ

omit [Module F2 R] in
theorem comp_mem_pow (one : 1 ∈ C) {a : W → R} (ha : a ∈ mapsIn C R) {ψ : R → F2} {d : ℕ} (hψ : DegLE ψ d) :
    (fun z => ψ (a z)) ∈ C ^ d := by
  induction hψ using DegLE.induction with
  | monomial T m hT =>
    have prod : ∏ i ∈ T, (fun z => bit i (a z)) ∈ C ^ T.card := by
      rw [← Finset.prod_const]
      exact prod_mem_prod_submodule (k := F2) T fun i _ => ha i
    have e : (fun z => monom T (bits (a z)) • m) = m • ∏ i ∈ T, fun z => bit i (a z) :=
      funext fun z => by simp [monom, bits, mul_comm]
    exact e ▸ Submodule.smul_mem _ m (pow_le_pow_right' (Submodule.one_le.2 one) hT prod)
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg

variable {g : W → F2} (hg : g ∈ C) {X : W}

/-- The sum of `a` and a multiple of `g`, chosen so that the result sends `X` to `y` whenever `g X = 1`. -/
def pin (X : W) (y : R) (a : mapsIn C R) : mapsIn C R := a + ⟨_, smul_mem_mapsIn hg (a.1 X + y)⟩

theorem pin_apply (y : R) (a : mapsIn C R) (z : W) : (pin hg X y a).1 z = a.1 z + g z • (a.1 X + y) := rfl

theorem pin_self (one : g X = 1) (y : R) (a : mapsIn C R) : (pin hg X y a).1 X = y := by
  rw [pin_apply, one, one_smul, add_add_cancel_left]

variable [Finite W] [Finite R]

theorem law_pin (one : g X = 1) : (law fun p : R × mapsIn C R => pin hg X p.1 p.2) = unif (mapsIn C R) := by
  have inv : Function.Involutive fun p : R × mapsIn C R => (p.2.1 X, pin hg X p.1 p.2) := fun ⟨y, a⟩ =>
    Prod.ext (pin_self hg one y a) (Subtype.ext (funext fun z => by
      rw [pin_apply, pin_self hg one, pin_apply, add_comm y, add_add_cancel_right]))
  exact law_fst_of_bijective (Prod.swap_bijective.comp inv.bijective)

omit hg

/-- If `C` separates points, then, given the map, its value at a random point is close to uniform. -/
theorem close_value [Fintype W] [Nonempty W] (sep : ∀ z z' : W, z ≠ z' → ∃ f ∈ C, f z ≠ f z') {Y : Type}
    [AddCommGroup Y] [Fintype Y] (φ : R →+ Y) (hφ : Function.Surjective φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (card : (Fintype.card Y : ℝ) ≤ 4 * δ ^ 2 * Fintype.card W) :
    Close δ (law fun p : mapsIn C R × W => (p.1, φ (p.1.1 p.2))) (unif (mapsIn C R × Y)) := by
  refine leftover_hash_add (fun z => φ.comp ((Pi.evalAddMonoidHom (fun _ => R) z).comp (mapsIn C R).subtype))
    (fun z z' ne y => ?_) hδ card
  obtain ⟨f, hf, ne⟩ := sep z z' ne
  obtain ⟨c, rfl⟩ := hφ y
  refine ⟨⟨_, smul_mem_mapsIn hf c⟩, ?_⟩
  change φ (f z • c) - φ (f z' • c) = φ c
  rw [← map_sub, ← sub_smul, F2.eq_one_of_ne_zero (sub_ne_zero.2 ne), one_smul]

end Pke
