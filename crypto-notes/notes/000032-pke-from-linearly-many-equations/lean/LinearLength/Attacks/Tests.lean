import LinearLength.Background.Equations
import Shared.Cryptography.Indist
import Shared.LinearAlgebra.GrowthTactic

/-!
# Tests

Each attack looks only at a subsystem of the equations, and works whatever the secret is. This file says what such a
test is, and that it makes the problem easy.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter Real

variable {K : Type} [Field K] [Finite K] {κ : Law K} {η ε δ : ℝ} {S S' : ℕ}

/-- The test should accept noisy equations and reject random ones. It errs with probability at most `ε`. -/
structure Separates (H : Triples) (κ : Law K) (η : ℝ) (accepts : (H.Edge → Equation K) → Prop) (ε : ℝ) : Prop where
  noisy : ∀ x, (equationsOf H κ η x).pr (¬accepts ·) ≤ ε
  random : (randomEquations H κ).pr accepts ≤ ε

theorem Separates.mono {H : Triples} {accepts} (h : Separates H κ η accepts ε) (le : ε ≤ δ) :
    Separates H κ η accepts δ :=
  ⟨fun x => (h.noisy x).trans le, h.random.trans le⟩

theorem Separates.le_pr_noisy {H : Triples} {accepts} (h : Separates H κ η accepts ε) :
    1 - ε ≤ (noisyEquations H κ η).pr accepts := by
  have rejects : (noisyEquations H κ η).pr (¬accepts ·) ≤ ε := (unif _).ex_le_const h.noisy
  rw [Law.pr_not] at rejects
  linarith

/-- The triples of `G` are among those of `H`, once its unknowns are renamed. -/
def IsSubsystem (G H : Triples) : Prop :=
  ∃ (edge : G.Edge ↪ H.Edge) (rename : G.Unknown → H.Unknown), ∀ e i, H.unknown (edge e) i = rename (G.unknown e i)

/-- The list that keeps from every block only the triple in the places `p`. -/
abbrev Hypergraph.select {k : ℕ} (H : Hypergraph k) (p : Fin 3 ↪ Fin k) : Triples where
  Edge := H.Edge
  Unknown := H.Unknown
  unknown e i := H.unknown e (p i)
  distinct e := (H.distinct e).comp p.injective

theorem Hypergraph.isSubsystem_select {k : ℕ} (H : Hypergraph k) {ι : Type} [Fintype ι] {pattern : ι → Fin 3 → Fin k}
    (distinct : ∀ l, (pattern l).Injective) (l : ι) :
    IsSubsystem (H.select ⟨_, distinct l⟩) (H.triples pattern distinct) :=
  ⟨⟨(·, l), fun _ _ => congrArg Prod.fst⟩, id, fun _ _ => rfl⟩

variable [Bits K]

/-- Some circuit of size `S` errs with probability at most `ε`. -/
def HasTest (H : Triples) (κ : Law K) (η : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ test : (H.Edge → Equation K) → F2, HasCirc test S ∧ Separates H κ η (test · = 1) ε

theorem Separates.hasTest {H : Triples} {accepts} [DecidablePred accepts] (h : Separates H κ η accepts ε)
    (circuit : HasCirc (fun y => if accepts y then (1 : F2) else 0) S) : HasTest H κ η S ε :=
  ⟨_, circuit, by simpa using h⟩

theorem HasTest.mono {H : Triples} (h : HasTest H κ η S ε) (size : S ≤ S') (error : ε ≤ δ) : HasTest H κ η S' δ :=
  let ⟨test, circuit, separates⟩ := h
  ⟨test, circuit.mono size, separates.mono error⟩

/-- A test for a subsystem is a test for the whole system. -/
theorem HasTest.of_subsystem {G H : Triples} (h : HasTest G κ η S ε) (sub : IsSubsystem G H) : HasTest H κ η S ε := by
  obtain ⟨test, circuit, separates⟩ := h
  obtain ⟨edge, rename, same⟩ := sub
  refine ⟨fun y => test fun e => y (edge e), circuit.comp_proj (by fun_prop), fun x => ?_, ?_⟩
  · have part : (equationsOf H κ η x).map (fun y e => y (edge e)) = equationsOf G κ η (x ∘ rename) := by
      simp only [equationsOf, Law.pi_map_comp _ edge.injective, same, Function.comp]
    exact (part ▸ separates.noisy (x ∘ rename) :)
  · have part : (randomEquations H κ).map (fun y e => y (edge e)) = randomEquations G κ :=
      Law.pi_map_comp _ edge.injective
    exact (part ▸ separates.random :)

theorem HasTest.not_looksRandom {H : Triples} (h : HasTest H κ η S ε) (small : δ < 1 - 2 * ε) :
    ¬LooksRandom H κ η S δ := fun looks => by
  obtain ⟨test, circuit, separates⟩ := h
  linarith [le_of_abs_le (looks test circuit), separates.le_pr_noisy, separates.random]

/-- Tests of polynomial size whose error is `exp (-Ω(M))` make the problem easy. Here `length m` is the number of
equations, up to a constant factor. -/
theorem Easy.of_tests {H : ℕ → Triples} {length : ℕ → ℕ} {C c : ℕ} {a : ℝ} (grow : Tendsto length atTop atTop)
    (share : ∀ m, length m ≤ (H m).M ∧ (H m).M ≤ C * length m) (pos : 0 < a)
    (tests : ∀ m, HasTest (H m) κ η ((length m + 2) ^ c) (exp (-(a * length m)))) : Easy H κ η := by
  refine ⟨2 * c, a / 2 / (C + 1), by positivity, ?_⟩
  have large : ∀ᶠ M : ℕ in atTop, M + 2 ≤ M ^ 2 ∧ 2 < exp (a / 2 * M) := by growth
  filter_upwards [grow.eventually large] with m ⟨square, two⟩
  refine ((tests m).mono ?_ le_rfl).not_looksRandom ?_
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (square.trans (Nat.pow_le_pow_left (share m).1 2)) c
  · have share : ((H m).M : ℝ) ≤ (C + 1) * length m := by
      exact_mod_cast (share m).2.trans (Nat.mul_le_mul_right _ C.le_succ)
    refine sub_lt_sub_left ?_ 1
    calc 2 * exp (-(a * length m)) < exp (a / 2 * length m) * exp (-(a * length m)) :=
          mul_lt_mul_of_pos_right two (exp_pos _)
      _ = exp (-(a / 2 / (C + 1) * ((C + 1) * length m))) := by rw [← exp_add]; congr 1; field_simp; ring
      _ ≤ _ := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left share (by positivity)))

/-- An easy problem is not hard. -/
theorem Easy.not_hard {H : ℕ → Triples} (easy : Easy H κ η) (grow : Tendsto (fun m => (H m).M) atTop atTop) :
    ¬Hard H κ η := fun hard => by
  obtain ⟨c, a, pos, easy⟩ := easy
  have large : ∀ᶠ M : ℕ in atTop, exp (-(a * M)) ≤ 3 / 4 := by growth
  obtain ⟨m, easy, hard, small⟩ := (easy.and ((hard c).and (grow.eventually large))).exists
  exact easy (Indist.mono hard le_rfl (by linarith))

end LinearLength
