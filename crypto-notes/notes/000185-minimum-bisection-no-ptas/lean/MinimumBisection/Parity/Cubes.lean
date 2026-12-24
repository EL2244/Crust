import MinimumBisection.Parity.FirstGap
import MinimumBisection.Parity.Scattering
import Shared.Probability.RandomLinear

/-!
# Cubes inside the lines (Section 7.3)

These are the offsets by which the first system is scattered: the 255 other corners of a cube of dimension 8, in which
the point `x` moves along a random line of the PCP and the function `p` moves freely.
-/

noncomputable section

namespace MinimumBisection

open Finset

variable {F X : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [AddCommGroup X] [Module F X] [Module (ZMod 2) X]

/-- Every linear form over F₂ is the trace of a linear form over `F`. -/
theorem exists_eq_trace (y : Form X) : ∃ β : X →ₗ[F] F, ∀ (t : F) x, y (t • x) = Algebra.trace (ZMod 2) F (β x * t) := by
  have along (x : X) : ∃ a : F, ∀ t : F, y (t • x) = Algebra.trace (ZMod 2) F (a * t) :=
    FiniteField.exists_forall_eq_trace_mul (y ∘ₗ (LinearMap.toSpanSingleton F X x).restrictScalars (ZMod 2))
  choose β hβ using along
  refine ⟨⟨⟨β, fun x x' => ?_⟩, fun c x => ?_⟩, fun t x => hβ x t⟩ <;>
    refine FiniteField.eq_of_forall_trace_mul_eq (ZMod 2) fun t => ?_
  · rw [← hβ, smul_add, map_add, add_mul, map_add, hβ, hβ]
  · show Algebra.trace _ _ (β (c • x) * t) = Algebra.trace _ _ (c * β x * t)
    rw [← hβ, smul_smul, hβ]
    exact congrArg _ (by ring)

/-- A step to a random point on a random line. -/
def lineStep (F : Type) [Field F] [Fintype F] [Module F X] (H : Law X) : Law X := H.bind fun h => law fun t : F => t • h

/-- **Lemma 6.6.** The lines in evading directions mix. -/
theorem bias_lineStep {H : Law X} {η : ℝ} (evading : Evading F H η) : HasBiasLE (lineStep F H) η := fun y ne => by
  classical
  obtain ⟨β, hβ⟩ := exists_eq_trace (F := F) y
  have line (h : X) : ((unif F).ex fun t => bitSign (y (t • h))) = if β h = 0 then 1 else 0 := by
    simp only [hβ]
    split_ifs with zero
    · simp [zero]
    · exact ex_character (y := Algebra.traceForm (ZMod 2) F (β h))
        fun vanishes => zero ((traceForm_nondegenerate (ZMod 2) F).1 _ (DFunLike.congr_fun vanishes))
  simp only [lineStep, Law.ex_bind, ex_law, line]
  rw [← Law.pr_eq, abs_of_nonneg (Law.pr_nonneg ..)]
  exact evading β (fun zero => ne (LinearMap.ext fun x => by simpa [zero] using hβ 1 x)) 0

/-- Moving freely in a second coordinate does not raise the bias. -/
theorem HasBiasLE.prod_unif {ν : Law X} {η : ℝ} (h : HasBiasLE ν η) (nonneg : 0 ≤ η) (G : Type) [AddCommGroup G]
    [Module (ZMod 2) G] [Finite G] : HasBiasLE (ν.prod (unif G)) η := fun y ne => by
  obtain ⟨y₁, y₂, split⟩ : ∃ (y₁ : Form X) (y₂ : Form G), ∀ u, y u = y₁ u.1 + y₂ u.2 :=
    ⟨y ∘ₗ .inl _ X G, y ∘ₗ .inr _ X G, fun u => by simp [← map_add]⟩
  simp only [split, bitSign_add]
  rw [Law.ex_prod_mul _ _ (fun x => bitSign (y₁ x)) fun p => bitSign (y₂ p)]
  by_cases free : y₂ = 0
  · simpa [free] using h y₁ fun zero => ne (LinearMap.ext fun u => by simp [split, zero, free])
  · simpa [ex_character free] using nonneg

/-- A numbering of the corners of the cube of dimension 8, other than the origin. -/
def corner : Fin 255 ≃ {ν : Fin 8 → ZMod 2 // ν ≠ 0} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun]; simp)

variable (τ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] F)

/-- The linear map `L_ω` of the paper, for `ω = (t, h, p)`. The map `τ` lays the cube inside the field. -/
def cubeMap (t : F) (h : X) (p : Fin 8 → Quad (Fin 4 → F)) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Var F X where
  toFun ν := ((τ ν * t) • h, ∑ i, ν i • p i)
  map_add' _ _ := by simp [add_mul, add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]

/-- The offsets from one corner of a random cube to the other corners. -/
def cube (H : Law X) : Law (Fin 255 → Var F X) := do
  let h ← H
  let t ← unif F
  let p ← unif (Fin 8 → Quad (Fin 4 → F))
  return fun c => cubeMap τ t h p (corner c)

variable {τ} {H : Law X}

/-- The honest assignment has degree at most `2 · 3 + 1` on a cube. -/
theorem bitDegree_honest [CharP F 2] {f : X → Fin 4 → F} {h : X} (low : DegreeAlong F f 10 h) (t : F) (p) (u : Var F X) :
    BitDegreeLE (fun ν => honest f (u + cubeMap τ t h p ν)) 7 := by
  obtain ⟨y, hy⟩ := low u.1
  have symbol : BitDegreeLE (fun ν => f (u.1 + (τ ν * t) • h)) 3 := by
    simp only [hy]
    exact .sum fun i _ => ((BitDegreeLE.pow_le_ten (Nat.le_of_lt_succ i.2)).comp
      (.linear (.mulRight _ t ∘ₗ τ))).map ((LinearMap.toSpanSingleton F _ (y i)).restrictScalars (ZMod 2))
  have bit (q : Quad (Fin 4 → F)) : BitDegreeLE (fun ν => q.1 (f (u.1 + (τ ν * t) • h))) 6 :=
    (bitDegreeLE_iff (d := 2).2 q.2).comp symbol
  refine (((bit u.2).mono (Nat.le_succ 6)).add (.sum (s := univ) fun i _ =>
    (BitDegreeLE.linear (.proj (φ := fun _ => ZMod 2) i)).mul (bit (p i)))).congr fun ν => ?_
  simp [honest, cubeMap]

/-- **Lemma 7.5(a).** Each honest bit is the sum of the 255 other corners of a cube. -/
theorem sum_cube_honest [CharP F 2] {f : X → Fin 4 → F} (low : ∀ h ∈ H.support, DegreeAlong F f 10 h) :
    ∀ z ∈ (cube τ H).support, ∀ u, ∑ c, honest f (u + z c) = honest f u := by
  simp only [cube, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, mem_singleton]
  rintro _ ⟨h, hh, t, -, p, -, rfl⟩ u
  have total := (bitDegree_honest (τ := τ) (low h hh) t p u).sum_eq_zero (by decide)
  rw [← add_sum_erase _ _ (mem_univ 0), sum_subtype (p := (· ≠ 0)) _ (by simp), ← corner.sum_comp, map_zero,
    add_zero] at total
  exact (CharTwo.add_eq_zero.1 total).symm

/-- **Lemma 7.5(b).** Any two corners of a cube differ by a step along a random line and a uniform function. -/
theorem cube_spreads (embeds : Function.Injective τ) {η : ℝ} (evading : Evading F H η) (nonneg : 0 ≤ η) :
    Spreads (cube τ H) η := by
  have step {ν : Fin 8 → ZMod 2} (ne : ν ≠ 0) : HasBiasLE
      (H.bind fun h => (unif F).bind fun t => (unif (Fin 8 → Quad (Fin 4 → F))).map fun p => cubeMap τ t h p ν) η := by
    convert (bias_lineStep evading).prod_unif nonneg (Quad (Fin 4 → F)) using 1
    ext φ
    refine H.ex_congr fun h => ?_
    have scale : τ ν ≠ 0 := fun zero => ne (embeds (zero.trans (map_zero τ).symm))
    exact ((unif F).ex_congr fun t => ex_unif_comp (law_sum_smul ne) fun p => φ ((τ ν * t) • h, p)).trans
      (ex_unif_equiv (Equiv.mulLeft₀ _ scale) fun t => (unif _).ex fun p => φ (t • h, p))
  refine ⟨fun c => step (corner c).2, fun c c' ne => ?_⟩
  have := step (sub_ne_zero.2 (Subtype.val_injective.ne (corner.injective.ne ne.symm)))
  simp only [map_sub] at this
  exact this

end MinimumBisection
