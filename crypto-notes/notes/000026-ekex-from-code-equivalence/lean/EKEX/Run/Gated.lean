import EKEX.Run.Model

/-! # The final phase as a function of a code and its samples

An observer is shown a run only if its noise is quiet under both cosets, and is otherwise shown a fixed view. -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule
variable (P : Parameters)

/-- Bob's last code, and the signs of the short members of its two cosets. -/
abbrev Base : Type := Code 37 (Final (P.n P.last)) × (Bool → Fin (P.n P.last) → Bool)

/-- A noise vector, and the vector whose syndrome is sent. -/
abbrev SampleCoins : Type := (Fin (P.n P.last) → F) × (Final (P.n P.last) → F)

def realCoins (a : Bool) : Law P.SampleCoins := (noise 37 _ P.ℓ₁ P.ℓ₂).bind fun e => law fun μ => (e, short a μ e)

def idealCoins : Law P.SampleCoins := (noise 37 _ P.ℓ₁ P.ℓ₂).bind fun e => law fun y => (e, y)

abbrev lastLaw : Law (Code 37 (Final (P.n P.last))) := randomCode 37 _ (P.schedule.hullDim P.last + 2)

variable {P}

/-- The syndrome of a sample, and its two decryptions. -/
def opened (x : P.Base) (c : P.SampleCoins) : Sample (P.n P.last) := (echelon x.1 *ᵥ c.2, fun j => c.1 ⬝ᵥ fun k => sign (x.2 j k))

/-- What is wired in when the final phase is written down: the coin, the two final numbers, the entries on the third pair, and
the view that is shown if the noise is not quiet. -/
structure Setting (P : Parameters) : Type where
  coin : Bool
  (final third : Bool → Fin 2 → F)
  otherwise : P.View

def Setting.gate (E : P.Setting) (s : P.schedule.Stage P.last 37) (x : P.Base) (y : Fin P.samples → Sample (P.n P.last)) :
    P.View × Bool :=
  (if ∀ j, P.Passes fun i => (y i).2 j then viewOf s x.1 (member E.final E.third x.2) y true else E.otherwise, E.coin)

/-- The run, from the law of the samples' coins and the joint law of the rounds and Bob's last code. -/
def Setting.run (E : P.Setting) (coins : Law P.SampleCoins)
    (rounds : (Bool → Fin (P.n P.last) → Bool) → Law (P.schedule.Stage P.last 37 × Code 37 (Final (P.n P.last)))) : Law (P.View × Bool) :=
  (unif _).bind fun w => (coins.iid (Fin P.samples)).bind fun c => (rounds w).map fun t => E.gate t.1 (t.2, w) fun i => opened (t.2, w) (c i)

variable (P) in
/-- What the observer is shown of a run whose plan is drawn from `plan d` when the noise is `d`. -/
def gated (a : Bool) (otherwise : P.View) (plan : P.Noise → Law P.Plan) : Law (P.View × Bool) :=
  P.noiseLaw.bind fun d => ((plan d).bind Plan.alone).map fun v => (if ∀ j, P.Quiet d j then v else otherwise, a)

theorem Plan.gate_eq (x : P.Plan) (pure : ∀ i, x.decrypted i = fun j => x.noise.2 i ⬝ᵥ fun k => sign (x.noise.1 j k))
    (a : Bool) (otherwise : P.View) :
    (x.alone.map fun v => (if ∀ j, P.Quiet x.noise j then v else otherwise, a)) =
      (P.schedule.alone x.scripts P.last).bind fun s => (x.code s).map fun X =>
        Setting.gate ⟨a, x.final, x.third, otherwise⟩ s (X, x.noise.1) fun i => opened (X, x.noise.1) (x.noise.2 i, x.vector i) := by
  simp only [Plan.alone, Plan.finish, Law.bind_map, Law.map_map, Plan.keep, pure]
  refine Law.bind_congr _ fun s => Law.map_congr _ fun X => Prod.ext (if_ctx_congr Iff.rfl (fun quiet => ?_) fun _ => rfl) rfl
  exact congrArg (viewOf s X _ _) (decide_eq_true (quiet _))

theorem gated_real (pos : 0 < P.last) (a otherwise) : P.gated a otherwise (P.planGiven a a) =
    (unif _).bind fun A => (unif _).bind fun B => (unif _).bind fun u =>
      Setting.run ⟨a, fun j => claim (j, numbers a A B), u, otherwise⟩ (P.realCoins a) fun w =>
        (P.schedule.alone (P.realScripts (a, A) (a, B)) P.last).bind fun s => (finalCode a (signsOf s.2.2) (w a) s.2.1).map (s, ·) := by
  have this (A B d c) := (P.realPlan (a, A) (a, B) (d, c)).gate_eq (P.decrypted_of_equal pos a A B _) a otherwise
  have final (A B c) : (P.realPlan (a, A) (a, B) c).final = _ := (P.finalNumbers_eq a A B pos).1
  simp only [final] at this
  simp only [gated, planGiven, Law.bind_bind, law_bind, Law.bind_map]
  refine (Law.bind_congr _ fun d => Law.bind_congr _ fun A => Law.bind_congr _ fun B => Law.bind_congr _ (this A B d)).trans ?_
  refine (Law.bind_comm ..).trans (Law.bind_congr _ fun A => (Law.bind_comm ..).trans (Law.bind_congr _ fun B => Law.ext' fun φ => ?_))
  simp only [Setting.run, realCoins, noiseLaw, Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.ex_bind, Law.ex_prod, ex_unif_pair, ex_law]
  exact Eq.trans (Law.ex_congr _ fun w => Law.ex_comm ..) (Law.ex_comm ..)

theorem gated_ideal (a otherwise) : P.gated a otherwise P.idealGiven =
    (unif _).bind fun N => (unif _).bind fun u =>
      Setting.run ⟨a, fun j => claim (j, N), u, otherwise⟩ P.idealCoins fun _ => (P.schedule.alone (P.idealScripts N) P.last).prod P.lastLaw := by
  have this (d N u blind) := Plan.gate_eq (P := P) ⟨true, (false, N), (false, 0), d, u, 0, blind⟩
    (fun i => funext fun j => by simp [Plan.decrypted, plain]) a otherwise
  simp only [gated, idealGiven, Law.bind_bind, law_bind, Law.bind_map]
  refine (Law.bind_congr _ fun d => Law.bind_congr _ fun N => Law.bind_congr _ fun u => Law.bind_congr _ (this d N u)).trans ?_
  refine (Law.bind_comm ..).trans (Law.bind_congr _ fun N => Law.ext' fun φ => ?_)
  simp only [Setting.run, idealCoins, noiseLaw, Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.ex_bind, Law.ex_prod, ex_law]
  exact Eq.trans (Law.ex_congr _ fun w => Law.ex_comm ..) (Law.ex_comm ..)

end EKEX.Parameters
