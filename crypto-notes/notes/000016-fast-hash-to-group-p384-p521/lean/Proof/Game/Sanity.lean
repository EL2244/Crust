import Spec.Game

/-! # The game is not vacuous

Probabilities sum to one, a constant map and simulators that ignore the oracle or forget their answers
are told apart, and the simulator made from a sampler asks at most one question a step. -/
namespace HashToGroup.Game
open Function
open scoped Classical

theorem toReal_true_add_false (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  rw [← ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), h, ENNReal.toReal_one]

/-- Acceptance is a probability, and the probabilities of true and false sum to one. -/
theorem accept_mem {Q A σ} (D : Prog Q A Bool) (O : Oracle Q A σ) (s : σ) :
    0 ≤ D.accept O s ∧ D.accept O s ≤ 1 ∧
      D.accept O s + (((D.run O s).map Prod.fst) false).toReal = 1 := by
  have h := toReal_true_add_false ((D.run O s).map Prod.fst)
  have h0 : 0 ≤ (((D.run O s).map Prod.fst) false).toReal := ENNReal.toReal_nonneg
  refine ⟨ENNReal.toReal_nonneg, ?_, h⟩
  unfold Prog.accept; linarith

variable {M X Y : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem uniform_hit (c : Y) :
    ((PMF.uniformOfFintype Y).bind fun y => PMF.pure (decide (c = y))) true = (Fintype.card Y : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_eq_single c]
  · simp
  · intro y hy
    simp [PMF.pure_apply, Ne.symm hy]

theorem adv_eq (a b : ℝ) (ha : a = 1) (hb : b = ((Fintype.card Y : ENNReal)⁻¹).toReal) :
    |a - b| = 1 - 1 / Fintype.card Y := by
  have h1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have : b = 1 / Fintype.card Y := by rw [hb]; simp
  rw [ha, this, abs_of_nonneg]
  rw [sub_nonneg, div_le_one (by linarith)]; exact h1

/-- Ask the construction and compare with c. -/
noncomputable def constTest (m : M) (c : Y) : Distinguisher M X Y :=
  .ask (.inr m) fun y : Y => .ret (decide (c = y))

/-- A constant map is told apart with one question, whatever the simulator. -/
theorem const_distinguishable (m : M) (c : Y) (S : Simulator M X Y) :
    (constTest (X := X) m c).Asks 1 ∧
      advantage (fun _ : X => c) S (constTest m c) = 1 - 1 / Fintype.card Y := by
  refine ⟨fun _ => trivial, adv_eq _ _ ?_ ?_⟩
  · simp [Prog.accept, constTest, Prog.run, realWorld, randomOracle, PMF.map, PMF.bind_bind, comp_def,
      PMF.bind_const]
  · rw [← uniform_hit c]
    simp [Prog.accept, constTest, Prog.run, idealWorld, randomOracle, PMF.map, PMF.bind_bind, comp_def]

/-- A program that asks nothing leaves the oracle's state unchanged. -/
theorem run_of_asks_zero {Q A α σ} (O : Oracle Q A σ) (s : σ) :
    ∀ P : Prog Q A α, P.Asks 0 → ∃ p : PMF α, P.run O s = p.bind fun a => PMF.pure (a, s)
  | .ret a, _ => ⟨PMF.pure a, by simp [Prog.run]⟩
  | .ask _ _, h => h.elim
  | .rand p k, h => by
    choose g hg using fun ω => run_of_asks_zero O s (k ω) (h ω)
    exact ⟨p.bind g, by simp [Prog.run, hg, PMF.bind_bind]⟩

/-- Ask the primitive and the construction, and check that the answers agree. -/
noncomputable def matchTest (f : X → Y) (m : M) : Distinguisher M X Y :=
  .ask (.inl m) fun x : X => .ask (.inr m) fun y : Y => .ret (decide (f x = y))

/-- A simulator that does not ask its oracle is caught with two questions. -/
theorem blind_distinguishable (f : X → Y) (m : M) (S : Simulator M X Y) (h : (S.step m S.init).Asks 0) :
    (matchTest f m).Asks 2 ∧ advantage f S (matchTest f m) = 1 - 1 / Fintype.card Y := by
  refine ⟨fun _ _ => trivial, adv_eq _ _ ?_ ?_⟩
  · simp [Prog.accept, matchTest, Prog.run, realWorld, randomOracle, PMF.map, PMF.bind_bind, comp_def,
      PMF.bind_const]
  · obtain ⟨p, hp⟩ := run_of_asks_zero (randomOracle (M := M) (X := Y)) (fun _ => none) _ h
    have e : ((matchTest f m).run (idealWorld S) (S.init, fun _ => none)).map Prod.fst
        = p.bind fun a => (PMF.uniformOfFintype Y).bind fun y => PMF.pure (decide (f a.1 = y)) := by
      simp [matchTest, Prog.run, idealWorld, hp, randomOracle, PMF.map, PMF.bind_bind, comp_def]
    unfold Prog.accept
    rw [e, PMF.bind_apply]
    simp only [uniform_hit]
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- A simulator without memory, which answers every question with a new uniform x. -/
noncomputable def forgetful : Simulator M X Y where
  State := Unit
  init := ()
  step _ _ := .rand (PMF.uniformOfFintype X) fun x => .ret (x, ())

/-- Ask the primitive twice and compare. -/
noncomputable def repeatTest (m : M) : Distinguisher M X Y :=
  .ask (.inl m) fun x : X => .ask (.inl m) fun x' : X => .ret (decide (x = x'))

/-- The simulator without memory is caught by a repeated question. -/
theorem forgetful_distinguishable (f : X → Y) (m : M) :
    (repeatTest (X := X) (Y := Y) m).Asks 2 ∧
      advantage f forgetful (repeatTest m) = 1 - 1 / Fintype.card X := by
  refine ⟨fun _ _ => trivial, adv_eq _ _ ?_ ?_⟩
  · simp [Prog.accept, repeatTest, Prog.run, realWorld, randomOracle, PMF.map, PMF.bind_bind, comp_def,
      PMF.bind_const]
  · have e : ((repeatTest (X := X) (Y := Y) m).run (idealWorld forgetful) ((), fun _ => none)).map Prod.fst
        = (PMF.uniformOfFintype X).bind fun a =>
          (PMF.uniformOfFintype X).bind fun y => PMF.pure (decide (a = y)) := by
      simp [repeatTest, Prog.run, idealWorld, forgetful, PMF.map, PMF.bind_bind, comp_def]
    change (((repeatTest (X := X) (Y := Y) m).run (idealWorld forgetful) ((), fun _ => none)).map
      Prod.fst true).toReal = _
    rw [e, PMF.bind_apply]
    simp only [uniform_hit]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The simulator made from a sampler asks at most one question a step, and none on a repeated question. -/
theorem samplerSim_cost {Ω : Type} [Fintype Ω] [Nonempty Ω] (sample : Y → Ω → X) (m : M) (s : M → Option X) :
    ((samplerSim sample).step m s).Asks 1 ∧
      ((s m).isSome → ((samplerSim sample).step m s).Asks 0) := by
  cases h : s m <;> simp [samplerSim, h, Prog.Asks]

/-- A random oracle gives the same answer to a repeated question, from any state. -/
theorem randomOracle_repeat (m : M) (T : M → Option X) :
    (Prog.ask (A := fun _ => X) m fun x => .ask m fun x' => .ret (decide (x = x'))).accept randomOracle T
      = 1 := by
  cases h : T m <;>
    simp [Prog.accept, Prog.run, randomOracle, h, PMF.map, PMF.bind_bind, comp_def, PMF.bind_const]

end HashToGroup.Game
