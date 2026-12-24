import EkexMemory.Run.Model

/-! # The final phase as a function of a code and its samples

An observer is shown a run only if its noise is quiet under both cosets, and is otherwise shown a fixed view. -/

noncomputable section
namespace EkexMemory.Parameters
open Matrix EKEX EKEX.Run Schedule Classical
variable (P : Parameters)

/-- The code of the cosets, and the signs of their short members. -/
abbrev Base : Type := Code 53 (Twelve (P.n P.last)) × (Bool → Fin (P.n P.last) → Bool)

/-- The noise of a sample, and the vector whose syndrome is sent. -/
abbrev SampleCoins : Type := SampleNoise (P.n P.last) × (Twelve (P.n P.last) → 𝔽)

def realCoins (b : Fin 8 → Bool) : Law P.SampleCoins := P.sampleNoise.map fun c => (c, short b c)

def idealCoins : Law P.SampleCoins := P.sampleNoise.bind fun c => law fun y => (c, y)

/-- What is wired in when the final phase is written down: the bit, the closing values, the dialogues, and the view that is shown
if the noise is not quiet. -/
structure Setting : Type where
  coin : Bool
  closing : Closing
  talk : Spoken P.last
  otherwise : P.View

/-- What the observer is shown of a run whose plan is drawn from `plan d` when the noise is `d`. -/
def gated (a : Bool) (otherwise : P.View) (plan : P.Noise → Law P.Plan) : Law (P.View × Bool) :=
  P.noiseLaw.bind fun d => ((plan d).bind Plan.alone).map fun v => (if ∀ j, P.Quiet d j then v else otherwise, a)

variable {P}

/-- What the observer is shown, from the codes and the samples. -/
def Setting.gate (E : P.Setting) (t : P.Answered) (x : P.Base) (y : Fin P.samples → Sample (P.n P.last)) : P.View × Bool :=
  (if ∀ j, Decodable fun i => ((y i).1, (y i).2.2 j) then viewOf t x.1 E.closing x.2 y E.talk true else E.otherwise, E.coin)

/-- The run, from the law of the samples' coins and the joint law of all its codes. -/
def Setting.run (E : P.Setting) (coins : Law P.SampleCoins)
    (codes : (Bool → Fin (P.n P.last) → Bool) → Law (P.Answered × Code 53 (Twelve (P.n P.last)))) : Law (P.View × Bool) :=
  (unif _).bind fun w => (coins.iid (Fin P.samples)).bind fun c =>
    (codes w).map fun t => E.gate t.1 (t.2, w) fun i => opened t.2 w (c i).1 (c i).2

theorem gated_real (a otherwise) (t : Tale P.last) : P.gated a otherwise (fun d => .pure (P.agreeingPlan t d)) =
    Setting.run ⟨a, t.1.closing, t.2.2, otherwise⟩ (P.realCoins t.1.b) fun w =>
      (P.schedule.alone (P.realScripts t.1) P.last).bind (realCodes t.1 (w !t.1.a)) := by
  simp only [Setting.run, realCoins, Law.iid, Law.pi_map]
  rfl

theorem gated_ideal (a otherwise) (t : Tale P.last) : P.gated a otherwise (P.idealPlan t) =
    Setting.run ⟨a, t.1.closing, t.2.2, otherwise⟩ P.idealCoins fun _ =>
      ((P.schedule.alone (P.idealScripts t.1 t.2.1) P.last).prod P.freshAnswer).prod P.lastLaw := by
  simp only [Setting.run, idealCoins, Law.iid, Law.pi_bind, ← law_pi_eq_pi]
  rfl

/-- Showing the fixed view multiplies an observer's advantage by the probability of quiet noise. -/
theorem ex_gated (φ : P.View × Bool → ℝ) (a otherwise plan) : (P.gated a otherwise plan).ex φ =
    φ (otherwise, a) + P.quiet * ((((P.quietLaw.bind plan).bind Plan.alone).ex fun v => φ (v, a)) - φ (otherwise, a)) := by
  have : P.quiet * P.quietLaw.ex (fun d => (((plan d).bind Plan.alone).ex fun v => φ (v, a)) - φ (otherwise, a)) =
      P.noiseLaw.ex fun d =>
        (((plan d).bind Plan.alone).ex fun v => φ (if ∀ j, P.Quiet d j then v else otherwise, a)) - φ (otherwise, a) := by
    rw [quiet, quietLaw, Law.pr_mul_ex_cond]
    refine Law.ex_congr _ fun d => ?_
    split_ifs
    exacts [rfl, by rw [Law.ex_const, sub_self]]
  rw [Law.ex_sub, Law.ex_sub, Law.ex_const, Law.ex_const] at this
  exact eq_add_of_sub_eq' this.symm

end EkexMemory.Parameters
