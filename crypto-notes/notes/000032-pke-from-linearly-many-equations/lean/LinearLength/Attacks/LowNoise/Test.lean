import LinearLength.Background.Codes
import LinearLength.Background.Equations

/-!
# The test at low noise (Theorem 5.1)

An attacker who does not have the secret key gets one word `β y` from each multiplier `β`. Were there no errors, all of
these words would lie in one code of rate `3 ρ < 1`. The test counts the multipliers whose word does lie in that code.
They include every multiplier that vanishes on the errors, so there are many if the multipliers outnumber the errors.

The multipliers are over `F` and the equations over `K`. We work in a field `Ω` that contains both.
-/

noncomputable section

namespace LinearLength.LowNoise
open Finset Hypergraph LinearCode

variable {E F K : Type} [Field F] [Field K] (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω] (H : Triples)

/-- The coordinatewise product of `y` with a word over `F`. -/
def times (y : E → K) : (E → F) →ₗ[F] E → Ω where
  toFun β e := β e • algebraMap K Ω (y e)
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' _ _ := funext fun _ => mul_smul ..

@[simp] theorem times_apply (y : E → K) (β : E → F) (e : E) : times Ω y β e = β e • algebraMap K Ω (y e) := rfl

open Classical in
/-- The word `c_v`, which lists the coefficients of the unknown `v`. -/
def column (c : H.Edge → Fin 3 → K) (v : H.Unknown) (e : H.Edge) : K := ∑ i, if H.unknown e i = v then c e i else 0

/-- The code `𝒞`, spanned by all the spaces `c_v L_v`. -/
def code (L : H.Unknown → LinearCode F H.Edge) (c : H.Edge → Fin 3 → K) : LinearCode Ω H.Edge :=
  Submodule.span Ω {w | ∃ v, ∃ l ∈ L v, times Ω (column H c v) l = w}

variable {Ω} in
/-- The space `Z` of the multipliers that take the word `y` into the code `C`. -/
def locators (T : LinearCode F E) (C : LinearCode Ω E) (y : E → K) : LinearCode F E :=
  T ⊓ (C.restrictScalars F).comap (times Ω y)

/-- **The test** accepts the equations `y` if `Z` has dimension at least `τ M`. -/
def Accepts (T : LinearCode F H.Edge) (L : H.Unknown → LinearCode F H.Edge) (τ : ℝ) (y : H.Edge → Equation K) : Prop :=
  τ * H.M ≤ (locators T (code Ω H L fun e => (y e).1) fun e => (y e).2).dim

variable {Ω H} {T : LinearCode F H.Edge} {L : H.Unknown → LinearCode F H.Edge} {c : H.Edge → Fin 3 → K} {γ ρ τ : ℝ}

theorem mem_locators {T : LinearCode F E} {C : LinearCode Ω E} {y : E → K} {β : E → F} :
    β ∈ locators T C y ↔ β ∈ T ∧ times Ω y β ∈ C := Iff.rfl

@[simp] theorem column_unknown (e : H.Edge) (i : Fin 3) : column H c (H.unknown e i) e = c e i := by
  simp [column, (H.distinct e).eq_iff]

theorem column_eq_zero {v : H.Unknown} {e : H.Edge} (absent : e ∉ H.edgesAt v) : column H c v e = 0 :=
  sum_eq_zero fun i _ => ite_eq_right fun same => absent (mem_edgesAt.2 ⟨i, same⟩)

theorem column_congr {c' : H.Edge → Fin 3 → K} {v : H.Unknown} {e : H.Edge}
    (same : ∀ i, H.unknown e i = v → c e i = c' e i) : column H c v e = column H c' v e :=
  sum_congr rfl fun i _ => by
    split_ifs with here
    exacts [same i here, rfl]

theorem sum_column_mul (x : H.Unknown → K) (e : H.Edge) :
    ∑ v, column H c v e * x v = ∑ i, c e i * x (H.unknown e i) := by
  classical
  simp only [column, sum_mul]
  rw [sum_comm]
  simp

theorem times_column_mem {v : H.Unknown} {l : H.Edge → F} (mem : l ∈ L v) : times Ω (column H c v) l ∈ code Ω H L c :=
  Submodule.subset_span ⟨v, l, mem, rfl⟩

/-- A multiplier takes the true right-hand sides into the code. -/
theorem times_mem_code (codes : H.HasLocalCodes T L γ ρ) {β : H.Edge → F} (multiplier : β ∈ T) (x : H.Unknown → K) :
    times Ω (fun e => ∑ i, c e i * x (H.unknown e i)) β ∈ code Ω H L c := by
  have by_unknowns : times Ω (fun e => ∑ i, c e i * x (H.unknown e i)) β =
      ∑ v, algebraMap K Ω (x v) • times Ω (column H c v) (Set.indicator (H.edgesAt v) β) := by
    ext e
    rw [times_apply, ← sum_column_mul, map_sum, smul_sum, Finset.sum_apply]
    refine sum_congr rfl fun v _ => ?_
    by_cases present : e ∈ H.edgesAt v
    · simp [Set.indicator_of_mem (mem_coe.2 present), mul_comm]
    · simp [column_eq_zero present]
  rw [by_unknowns]
  exact Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (times_column_mem (codes.contained v (indicator_mem_restricted multiplier)))

variable (Ω) in
/-- **Completeness.** The test accepts if some secret violates at most `(γ - τ) M` of the equations, whatever their
coefficients are. -/
theorem accepts_of_few_errors (codes : H.HasLocalCodes T L γ ρ) {x : H.Unknown → K} {y : H.Edge → Equation K}
    (few : #(errors H x y) ≤ (γ - τ) * H.M) : Accepts Ω H T L τ y := by
  have located : T.vanishingOn (errors H x y) ≤ locators T (code Ω H L fun e => (y e).1) fun e => (y e).2 := by
    rintro β ⟨multiplier, vanishes⟩
    have same : times Ω (fun e => (y e).2) β = times Ω (fun e => ∑ i, (y e).1 i * x (H.unknown e i)) β := by
      ext e
      by_cases error : e ∈ errors H x y
      · simp only [times_apply, vanishes e error, zero_smul]
      · simp only [times_apply, not_not.1 (mem_errors.not.1 error)]
    exact mem_locators.2 ⟨multiplier, same ▸ times_mem_code codes multiplier x⟩
  have many := (T.dim_le_dim_vanishingOn_add (errors H x y)).trans
    (Nat.add_le_add_right (Submodule.finrank_mono located) _)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add] at many
  rw [Accepts]
  linarith [codes.large]

end LinearLength.LowNoise
