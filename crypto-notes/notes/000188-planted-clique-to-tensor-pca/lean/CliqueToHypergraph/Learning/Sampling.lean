import CliqueToHypergraph.Learning.Predictors
import Shared.Probability.Concentration.Chebyshev

/-!
# Storing a predictor

The mean output of a predictor is close to the average of many of its circuits, each with its own stored answers. Only
the answers cost calls to the score, so the average is cheap to run.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- Some `n²` samples estimate the means of a family of functions bounded by `B` with an average error of at most `B / n`. -/
theorem exists_good_sample {Ω M : Type} (ν : Law Ω) (μ : Law M) (f : Ω → M → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (bounded : ∀ ω ∈ ν.support, ∀ m, |f ω m| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∃ ω : Fin (n ^ 2) → Ω, (∀ j, ω j ∈ ν.support) ∧
      (μ.ex fun m => |(∑ j, f (ω j) m) / n ^ 2 - ν.ex (f · m)|) ≤ B / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨ω, mem, good⟩ := (ν.iid (Fin (n ^ 2))).exists_mem_le_ex fun ω =>
    μ.ex fun m => |(∑ j, f (ω j) m) / n ^ 2 - ν.ex (f · m)|
  refine ⟨ω, Law.mem_support_pi.1 mem, good.trans ?_⟩
  rw [Law.ex_comm]
  refine μ.ex_le_const fun m => le_of_sq_le_sq ((Law.ex_sq_le _ _).trans ?_) (div_nonneg hB hn.le)
  have one := Law.variance_le_of_bounded (μ := ν) (X := (f · m)) fun ω hω => abs_le.1 (bounded ω hω m)
  have all := Law.variance_pi_sum (fun _ : Fin (n ^ 2) => ν) univ fun _ ω => f ω m
  rw [Law.variance, Law.ex_pi_sum (fun _ : Fin (n ^ 2) => ν) univ fun _ ω => f ω m] at all
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at all
  calc _ = n ^ 2 * ν.variance (f · m) / n ^ 4 := by
        rw [← all, ← Law.ex_div_const]
        exact Law.ex_congr _ fun ω => by rw [sq_abs]; field_simp
    _ ≤ n ^ 2 * ((B - -B) ^ 2 / 4) / n ^ 4 := by gcongr
    _ = (B / n) ^ 2 := by field_simp; ring

variable {M X ι : Type} [Bits M] [Bits X] [Fintype ι] {b b' s s' : ℕ} {ψ ψ' : M → X → ℝ}

namespace TwoPhase

theorem mono (h : TwoPhase b s ψ) (hb : b ≤ b') (hs : s ≤ s') : TwoPhase b' s' ψ :=
  let ⟨ι, _, store, eval, build, run, e⟩ := h
  ⟨ι, inferInstance, store, eval, build.mono hb, run.mono hs, e⟩

theorem congr (h : TwoPhase b s ψ) (e : ∀ m x, ψ' m x = ψ m x) : TwoPhase b s ψ' :=
  (funext fun m => funext (e m) : ψ' = ψ) ▸ h

/-- Both phases, one after the other. -/
theorem easyReal (h : TwoPhase b s ψ) (x : X) : EasyReal ((2 * s + 1) * (b + 1)) (ψ · x) :=
  let ⟨_, _, _, _, build, run, e⟩ := h
  (run.call₂ build.localCirc (localCirc_wires (.const x))).congr fun m => congrFun (e m) x

theorem const_mul (c : ℝ) (h : TwoPhase b s ψ) : TwoPhase b s fun m x => c * ψ m x :=
  let ⟨ι, _, store, eval, build, run, e⟩ := h
  ⟨ι, inferInstance, store, fun a x => c * eval a x, build, run.const_mul c, fun m => by simp only [e]⟩

theorem sum {ψ : ι → M → X → ℝ} (h : ∀ i, TwoPhase b s (ψ i)) :
    TwoPhase (Fintype.card ι * b) (Fintype.card ι * s) fun m x => ∑ i, ψ i m x := by
  choose κ _ store eval build run e using h
  refine ⟨Σ i, κ i, inferInstance, fun m k => store k.1 m k.2, fun a x => ∑ i, eval i (fun k => a ⟨i, k⟩) x, ?_,
    .sum univ fun i => (run i).rewire (f := fun z : ((Σ i, κ i) → Bool) × X => (fun k => z.1 ⟨i, k⟩, z.2))
      (by fun_prop), fun m => by simp only [e]⟩
  exact IsProj.comp_circ (g := fun (a : ∀ i, κ i → Bool) (k : Σ i, κ i) => a k.1 k.2) (by fun_prop)
    (.pi_const (f := fun m i => store i m) build)

/-- A stored bit can switch a function off. -/
theorem guard {p : M → Prop} [DecidablePred p] (hp : Easy b' p) (h : TwoPhase b s ψ) :
    TwoPhase (b' + b) (3 * (s + 2)) fun m x => if p m then ψ m x else 0 := by
  obtain ⟨ι, _, store, eval, build, run, e⟩ := h
  refine ⟨Option ι, inferInstance, fun m k => k.elim (decide (p m)) (store m),
    fun a x => if a none then eval (fun i => a (some i)) x else 0, ?_, ?_, fun m => by simp [e]⟩
  · exact IsProj.comp_circ (g := fun (a : Bool × (ι → Bool)) (k : Option ι) => k.elim a.1 a.2)
      (.pi fun k => .elim k IsProj.id.fst IsProj.id.snd) ((easy_iff.1 hp).prodMk build)
  · exact EasyReal.ite (.bit (localCirc_wires (by fun_prop)))
      (run.rewire (f := fun z : (Option ι → Bool) × X => (fun i => z.1 (some i), z.2)) (by fun_prop)) .zero

end TwoPhase

/-- A predictor for the function `r m` is the mean of a random function that is built from `m` and is cheap to run. -/
theorem Predictor.exists_random_twoPhase {D : Type} [Bits D] [Nonempty D] {Φ : (D → ℝ) → X → ℝ} (h : Predictor s Φ)
    {r : M → D → ℝ} (hr : ∀ y, Tossable b (r · y)) :
    ∃ ν : Law (M → X → ℝ), (∀ ψ ∈ ν.support, TwoPhase (s * b) ((s + 3) * 4) ψ ∧ ∀ m x, |ψ m x| ≤ 1) ∧
      ∀ m x, Φ (r m) x = ν.ex fun ψ => ψ m x := by
  obtain ⟨C, small, mean⟩ := h.exists_circuits
  choose ask cheap answers using fun query : Fin s → D =>
    RandomCirc.signs (m := fun m q => r m (query q)) fun q => (hr (query q)).toss
  refine ⟨C.bind fun c => (ask c.1).map fun store m x => sgn (c.2 (store m, x)), fun ψ hψ => ?_, fun m x => ?_⟩
  · obtain ⟨c, hc, hψ⟩ := Law.mem_support_bind.1 hψ
    obtain ⟨store, mem, rfl⟩ := Law.mem_support_map.1 hψ
    exact ⟨⟨Fin s, inferInstance, store, fun a x => sgn (c.2 (a, x)), by simpa using (cheap _ _ mem).hasCirc,
      .sgn (small c hc), fun _ => rfl⟩, fun _ _ => (abs_sgn _).le⟩
  · exact (mean _ (fun y => (hr y).bounded m) x).trans <| C.ex_congr fun c =>
      congrArg (Law.ex · fun a => sgn (c.2 (a, x))) (answers c.1 m)

/-- The average of `n²` of these functions is within `1 / n` of the predictor's mean output. -/
theorem Predictor.exists_twoPhase {D : Type} [Bits D] [Nonempty D] {Φ : (D → ℝ) → X → ℝ} (h : Predictor s Φ)
    {r : M → D → ℝ} (hr : ∀ y, Tossable b (r · y)) (μ : Law (M × X)) {n : ℕ} (hn : 0 < n) :
    ∃ ψ : M → X → ℝ, TwoPhase (n ^ 2 * (s * b)) (n ^ 2 * ((s + 3) * 4)) ψ ∧ (∀ m x, |ψ m x| ≤ 1) ∧
      (μ.ex fun z => |ψ z.1 z.2 - Φ (r z.1) z.2|) ≤ 1 / n := by
  obtain ⟨ν, good, mean⟩ := h.exists_random_twoPhase hr
  obtain ⟨ψ, mem, close⟩ := exists_good_sample ν μ (fun ψ z => ψ z.1 z.2) zero_le_one
    (fun ψ hψ z => (good ψ hψ).2 _ _) hn
  refine ⟨fun m x => (∑ j, ψ j m x) / n ^ 2, ?_, fun m x => ?_, by simpa only [mean] using close⟩
  · simpa only [Fintype.card_fin, div_eq_inv_mul] using
      (TwoPhase.sum fun j => (good _ (mem j)).1).const_mul ((n : ℝ) ^ 2)⁻¹
  · rw [abs_div, abs_sq]
    refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
    exact (sum_le_sum fun j _ => (good _ (mem j)).2 m x).trans (by simp)

end CliqueToHypergraph
