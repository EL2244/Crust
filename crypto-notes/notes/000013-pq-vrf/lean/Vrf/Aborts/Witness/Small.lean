import Vrf.Aborts.Main
/-! # Witness and controls: states among 64 points, and a hash onto bits -/
noncomputable section
namespace Vrf.Aborts.Witness
open Classical Common Qrom
open Vrf.Core (Spread work)
open scoped ENNReal
variable {Vd : Type}

instance {Y Req S : Type} [Nonempty S] [Nonempty Vd] : Nonempty (Prover Y Req S Vd) :=
  ⟨⟨fun _ => .pure (Classical.arbitrary _), fun _ _ _ => .pure (Classical.arbitrary _)⟩⟩
abbrev Nothing : Empty → Type := fun _ => Unit
abbrev Play (Vd : Type) := Player Nothing (Fin 64) Bool Unit Vd
/-- The state is uniform, and it is the point. -/
def prover (f : Fin 64 → Bool → Vd) : Prover Bool Unit (Fin 64) Vd := ⟨fun _ => unif _, fun _ y a => .pure (f y a)⟩
def point (_ : Unit) (y : Fin 64) := y
def realOf (p : Play Vd) (F) := real point .closed (pure ()) (fun _ => p) F
def simOf (p : Play Vd) (shown) (G : Prover ..) := simulated .closed (pure ()) (fun _ => p) (G.joint point shown)
/-- The premises on counts and laws, for one attempt, h calls, ε = 1/64 and η₁ = 0. -/
def Fits (p : Play Vd) (F G : Prover Bool Unit (Fin 64) Vd) (h : ℕ) (η₂ : ℝ) : Prop :=
  Counted (fun c => !c matches .attempt _) (· matches .hash _) 1 0 0 h p ∧ Law.Calls (· matches .attempt _) p 1 ∧
  Only (fun r => Spread ((G.start r).map (point r)) (1 / 64) ∧ statDist (F.start r) (G.start r) ≤ 0 ∧
    ∀ y a, statDist (F.verdict r y a) (G.verdict r y a) ≤ η₂) p

/-- The state is shown if the hash says true. -/
def G := prover fun y a => if a then some y else none
/-- Reads the hash at 0 first, and wins if an attempt passes at 0 against that answer. -/
def early : Play (Option (Fin 64)) := .ask (.hash 0) fun b => .ask (.attempt ()) fun v => .ret (v = some 0 ∧ b = false)
/-- The premises hold together with ν = 1, both bounds are below 1, and the games differ. So the bound fails at e = 0, where the
bound on masses is the one premise that is not met. -/
def Met : Prop := Quantum.Tabled Env.closed all ∧ (∀ v : Option (Fin 64), ¬ v.isSome → v ∈ ({none} : Finset _)) ∧
  Fits early G G 1 0 ∧ 3 * √((work 0 0 1 + 1) * (2 * 1 + 1) * 1 * (1 / 64)) < 1 ∧
  realOf early G = 0 ∧ simOf early Option.isSome G = 1 / 256 ∧
  attempts .closed (pure ()) (fun _ => early) (G.joint point Option.isSome) = 1 ∧
  ∀ ε, Spread ((G.start ()).map (point ())) ε → 1 / 64 ≤ ε
/-- The precision is needed. A prover that drops each attempt is 1/2 from the simulator, above the term 3/64 for the points. -/
def NeedsPrecision : Prop := let F := prover fun _ _ => none; let p : Play _ := .ask (.attempt ()) fun v => .ret v.isSome
  Fits p F G 0 1 ∧ realOf p F = 0 ∧ simOf p Option.isSome G = 1 / 2
/-- The count of hidden verdicts is needed. If they name the point and the answer, one call gains 1/2, above the term 2/64 at ν = 0. -/
def NeedsHidden : Prop := let T := prover Prod.mk
  let p : Play _ := .ask (.attempt ()) fun v => .ask (.hash v.1) fun b => .ret (b = v.2)
  Fits p T T 1 0 ∧ realOf p T = 1 ∧ simOf p (fun _ => false) T = 1 / 2
/-- The term for bad first steps is needed, and it is attained. If no step is good, the premises hold at e = η₁ = η₂ = 0 for any two provers.
One that drops each attempt is 1 from the simulator of one that drops none. -/
def NeedsGood : Prop := let p : Play (Option (Fin 64)) := .ask (.attempt ()) fun v => .ret v.isSome
  mean (Env.closed.law (pure ())) (fun _ => if False then .ofReal 1 else 0) ≤ .ofReal 0 ∧
  Core.mass (Env.closed.law (pure ())) {_w | ¬ False} = 1 ∧
  realOf p (prover fun _ _ => none) = 0 ∧ simOf p Option.isSome (prover fun y _ => some y) = 1
def Claim : Prop := Met ∧ NeedsPrecision ∧ NeedsHidden ∧ NeedsGood

theorem law_eq {β : Type} (f : Unit → Below Nothing (Fin 64) Bool β) (φ : β → ℝ≥0∞) :
    mean ((world .closed).law (Core.left (pure ()) >>= f)) φ =
      mean (lawWith readY ((f ()).via (Math.fill fun _ => ())) fun _ => none) fun r => φ r.1 := by
  rw [world, Math.law_beside, Env.closed, Env.law_fixed, Math.fixed_aside, Env.mean_law, random_eq]
  exact mean_pure ..
theorem real_eq (p : Play Vd) (F) :
    realOf p F = (mean (lawWith (realH (fun _ => ()) point F) p fun _ => none) fun r => ind r.1).toReal :=
  congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ((law_eq (fun _ => p.via (realK point F)) _).trans (by rw [tie_real])))
theorem run_eq (p : Play Vd) (sim) (φ) : mean (run .closed (pure ()) (fun _ => p) sim) φ =
    mean (lawWith (simH (fun _ => ()) sim) p (([], 0), fun _ => none)) fun r => φ (r.1, r.2.1) :=
  (law_eq _ _).trans (tie_sim ..)
theorem sim_eq (p : Play Vd) (shown G) : simOf p shown G =
    (mean (lawWith (simH (fun _ => ()) (G.joint point shown)) p (([], 0), fun _ => none)) fun r => ind r.1).toReal :=
  congrArg ENNReal.toReal ((mean_ind _ _).symm.trans (run_eq ..))
theorem bit (φ : Bool → ℝ≥0∞) : mean (unif Bool) φ = (φ true + φ false) / 2 := by simp [mean_unif]
theorem at_point (f : Fin 64 → Bool → Vd) (x) : (((prover f).start ()).map (point ()) x).toReal = 1 / 64 := by
  rw [show point () = id from rfl, PMF.map_id]; simp [prover]
theorem counted {Q α : Type} {R : Q → Type} {p : Prog Q R α} {a o h} (u : Law.Calls o p h) : Counted a o 1 0 0 h p :=
  (Counted.classical u).mono zero_le le_rfl le_rfl le_rfl

theorem met : Met := by
  refine ⟨Quantum.Lifting.tabled_fixed _ _, by simp, ⟨counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩),
    ⟨zero_le, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨nofun, fun _ => ⟨fun r _ => ⟨fun x => (at_point _ x).le, (statDist_self _).le, fun _ _ =>
    (statDist_self _).le⟩, fun _ => trivial⟩⟩⟩, ?_, ?_, ?_, ?_, fun ε h => (at_point _ 0).ge.trans (h 0)⟩
  · rw [← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num [work]
  · rw [real_eq, ENNReal.toReal_eq_zero_iff]
    refine .inl ?_
    simp only [early, lawWith, realH, readY, G, prover, mean_bind, mean_map, mean_pure]
    refine le_zero_iff.1 (mean_le _ fun b _ => mean_le _ fun y _ => mean_le _ fun a ha => (ind_neg ?_).le)
    rintro ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ : a.1 = true ∧ y = 0 := by simpa using u
    simp [point] at ha
    simp [ha] at u
  · rw [sim_eq]
    simp only [early, lawWith, simH, look, readY, G, prover, Prover.joint, mean_bind, mean_bind', mean_map, mean_pure, mean_pure',
      List.find?_nil, Option.elim, bit]
    simp [div_eq_mul_inv, mean_mul_const, mean_ind_eq]
    norm_num
  · rw [attempts, run_eq]
    simp [early, lawWith, simH, look, readY]
theorem needsPrecision : NeedsPrecision := by
  refine ⟨⟨counted (by exact ⟨le_rfl, fun _ => trivial⟩), ⟨le_rfl, fun _ => trivial⟩,
    ⟨fun r _ => ⟨fun x => (at_point _ x).le, (statDist_self _).le, fun _ _ => statDist_le_one ..⟩, fun _ => trivial⟩⟩, ?_, ?_⟩
  · simp [real_eq, lawWith, realH, prover]
  · simp [sim_eq, lawWith, simH, G, prover, Prover.joint, bit]
theorem needsHidden : NeedsHidden := by
  refine ⟨⟨counted (by exact ⟨zero_le, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩),
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨fun r _ => ⟨fun x => (at_point _ x).le, (statDist_self _).le, fun _ _ => (statDist_self _).le⟩, fun _ => ⟨nofun, fun _ => trivial⟩⟩⟩, ?_, ?_⟩
  · simp [real_eq, lawWith, realH, prover, readY, point]
  · simp [sim_eq, lawWith, simH, look, readY, prover, Prover.joint, bit, ENNReal.inv_two_add_inv_two]
theorem needsGood : NeedsGood := by
  refine ⟨by simp, ?_, by simp [real_eq, lawWith, realH, prover], by simp [sim_eq, lawWith, simH, prover, Prover.joint]⟩
  exact congrArg ENNReal.toReal ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => id)
theorem claim : Claim := ⟨met, needsPrecision, needsHidden, needsGood⟩
end Vrf.Aborts.Witness
