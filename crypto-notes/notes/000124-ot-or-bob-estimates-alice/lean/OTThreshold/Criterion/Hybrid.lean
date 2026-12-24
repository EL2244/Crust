import OTThreshold.Criterion.Descent

/-! # The hybrid argument (Step 1 of Theorem 11.1)

An experiment that tells `N` real samples from `N` imaginary ones gives a test that is correlated with the error of the
estimate. -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity

variable {V W : Type} {N : ℕ}

/-- The mean sign of the experiment `Φ` on `N` samples of `ν`. -/
def bias (ν : Law W) (Φ : (Fin N → W) → Law F2) : ℝ := (ν.iid (Fin N)).ex fun s => (Φ s).ex bitSign

/-- The first `i` samples are real, and the rest are imaginary. -/
def hybrid (i : ℕ) (real fake : Fin N → W) (j : Fin N) : W := if j.val < i then real j else fake j

/-- Put `w` at the place `i`, if there is such a place. -/
def plant (i : ℕ) (w : W) (s : Fin N → W) (j : Fin N) : W := if j.val = i then w else s j

theorem ex_plant (ν : Law W) (i : ℕ) (φ : (Fin N → W) → ℝ) :
    ((ν.iid (Fin N)).ex fun s => ν.ex fun w => φ (plant i w s)) = (ν.iid (Fin N)).ex φ := by
  by_cases inside : i < N
  · have eq (w : W) (s : Fin N → W) : plant i w s = Function.update s ⟨i, inside⟩ w :=
      funext fun j => by simp [plant, Function.update_apply, Fin.ext_iff]
    simp only [eq]
    exact (Law.ex_pi_update (fun _ => ν) ⟨i, inside⟩ φ).symm
  · have eq (w : W) (s : Fin N → W) : plant i w s = s := funext fun j => ite_eq_right (by omega)
    simp only [eq, Law.ex_const]

/-- Neighboring hybrids differ in the law of one sample. -/
theorem hybrid_step (ν ν' : Law W) (φ : (Fin N → W) → ℝ) (i : ℕ) :
    ((ν'.iid (Fin N)).ex fun fake => (ν.iid (Fin N)).ex fun real =>
      (ν.ex fun w => φ (plant i w (hybrid i real fake))) - ν'.ex fun w => φ (plant i w (hybrid i real fake))) =
    (ν'.iid (Fin N)).ex fun fake => (ν.iid (Fin N)).ex fun real =>
      φ (hybrid (i + 1) real fake) - φ (hybrid i real fake) := by
  simp only [Law.ex_sub]
  congr 1
  · have eq (w : W) (real fake : Fin N → W) : plant i w (hybrid i real fake) = hybrid (i + 1) (plant i w real) fake :=
      funext fun j => by grind [plant, hybrid]
    simp only [eq]
    exact Law.ex_congr _ fun fake => ex_plant ν i fun real => φ (hybrid (i + 1) real fake)
  · have eq (w : W) (real fake : Fin N → W) : plant i w (hybrid i real fake) = hybrid i real (plant i w fake) :=
      funext fun j => by grind [plant, hybrid]
    simp only [eq, (ν'.iid (Fin N)).ex_comm (ν.iid (Fin N))]
    exact Law.ex_congr _ fun real => ex_plant ν' i fun fake => φ (hybrid i real fake)

variable (ν : Law (V × F2)) (σ : V → Law F2)

/-- A function of a view and a sign is linear in the sign, so it sees the difference only through its slope. -/
theorem ex_sub_ex_relabel (ψ : V × F2 → ℝ) : ν.ex ψ - (relabel ν σ).ex ψ =
    ν.ex fun p => (bitSign p.2 - (σ p.1).ex bitSign) * (unif F2).ex fun b => bitSign b * ψ (p.1, b) := by
  rw [relabel, Law.ex_bind, ← Law.ex_sub]
  refine ν.ex_congr fun ⟨v, y⟩ => ?_
  have linear (y : F2) : ψ (v, y) = (ψ (v, 0) + ψ (v, 1)) / 2 + bitSign y * ((ψ (v, 0) - ψ (v, 1)) / 2) := by
    rcases F2.eq_zero_or_one y with rfl | rfl <;> simp <;> ring
  rw [Law.ex_map, (σ v).ex_congr linear, linear y]
  simp only [ex_unif_F2, bitSign_zero, bitSign_one, Law.ex_add, Law.ex_const, Law.ex_mul_const]
  ring

/-- The paper's `T`. Put the view `v`, with a random bit, at a random place between real samples and the imaginary ones, and
add that bit to the result of the experiment. -/
def hybridTest (Φ : (Fin N → V × F2) → Law F2) (fake : Fin N → V × F2) (v : V) : Law F2 :=
  (randomIndex (N.log2 + 1)).bind fun i => (ν.iid (Fin N)).bind fun real => (unif F2).bind fun b =>
    (Φ (plant i (v, b) (hybrid i real fake))).map fun result => b + result

theorem residual_bind {Ω : Type} (μ : Law Ω) (T : Ω → V → Law F2) :
    (residual ν σ fun v => μ.bind fun ω => T ω v) = μ.ex fun ω => residual ν σ (T ω) := by
  simp only [residual, Law.ex_bind, μ.ex_comm ν, Law.ex_const_mul]

/-- **Equation 11.1.** -/
theorem ex_residual_hybridTest (Φ : (Fin N → V × F2) → Law F2) :
    (((relabel ν σ).iid (Fin N)).ex fun fake => residual ν σ (hybridTest ν Φ fake)) =
      (bias ν Φ - bias (relabel ν σ) Φ) / 2 ^ (N.log2 + 1) := by
  let φ (s : Fin N → V × F2) := (Φ s).ex bitSign
  let H (i : ℕ) := ((relabel ν σ).iid (Fin N)).ex fun fake => (ν.iid (Fin N)).ex fun real => φ (hybrid i real fake)
  have one (i : ℕ) (s : Fin N → V × F2) :
      (residual ν σ fun v => (unif F2).bind fun b => (Φ (plant i (v, b) s)).map fun result => b + result) =
        (ν.ex fun w => φ (plant i w s)) - (relabel ν σ).ex fun w => φ (plant i w s) := by
    simp only [ex_sub_ex_relabel, residual, φ, Law.ex_bind, Law.ex_map, bitSign_add, Law.ex_const_mul]
  have first (real fake : Fin N → V × F2) : hybrid 0 real fake = fake := rfl
  have last (real fake : Fin N → V × F2) : hybrid (2 ^ (N.log2 + 1)) real fake = real :=
    funext fun j => ite_eq_left (j.2.trans Nat.lt_log2_self)
  calc _ = (randomIndex (N.log2 + 1)).ex fun i => H (i + 1) - H i := by
        unfold hybridTest
        simp only [residual_bind ν σ (randomIndex _), residual_bind ν σ (ν.iid _), one]
        rw [Law.ex_comm]
        exact Law.ex_congr _ fun i => (hybrid_step ν _ φ i).trans (by simp only [H, Law.ex_sub])
    _ = _ := (ex_randomIndex_step _ H).trans (by simp only [H, first, last, Law.ex_const, bias, φ])

end OTThreshold.Criterion
