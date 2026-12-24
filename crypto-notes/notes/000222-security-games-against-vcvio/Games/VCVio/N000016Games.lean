import Games.N000016.Composition
import Games.VCVio.N000016
import Proof.Game.Compose
import Proof.Game.Sanity
import Spec.Separation
/-! The security games of note 000016 and its composition theorem in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle HashToGroup.Game Games.N000016
namespace Games.VCVio.N000016
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The queries weigh at most n; dice are free. -/
abbrev Weighs (w : Q → ℕ) (oa : OracleComp (unifSpec + hs R) α) (n : ℕ) : Prop :=
  oa.IsQueryBound n (fun t b => Sum.elim (fun _ => 0) w t ≤ b) fun t b => b - Sum.elim (fun _ => 0) w t

/-- `Cost` is VCVio's query bound. -/
theorem cost_iff (w : Q → ℕ) (oa : OracleComp (unifSpec + hs R) α) (n : ℕ) : (prog oa).Cost w n ↔ Weighs w oa n := by
  rw [Games.N000016.cost_iff, prog, up_down, comp_fair]; exact (References.Oracle.cost_iff w oa n).symm

/-- Dice are passed on. -/
def passed : QueryImpl unifSpec (StateT τ (OracleComp (unifSpec + hs R'))) :=
  fun n t => (·, t) <$> (liftM ((unifSpec + hs R').query (.inl n)) : OracleComp (unifSpec + hs R') _)

/-- The program with its queries answered by g. -/
noncomputable def through (g : QueryImpl (hs R) (StateT τ (OracleComp (unifSpec + hs R')))) (oa : OracleComp (unifSpec + hs R) α) (t : τ) :
    OracleComp (unifSpec + hs R') (α × τ) :=
  (simulateQ (passed (τ := τ) (R' := R') + g) oa).run t

/-- `via` is `simulateQ`. -/
theorem via_eq (g : QueryImpl (hs R) (StateT τ (OracleComp (unifSpec + hs R')))) (oa : OracleComp (unifSpec + hs R) α) (t : τ) :
    (prog oa).via (fun q t => prog ((g q).run t)) t = prog (through g oa t) := by
  refine up_bijective.1 ?_
  simp only [up_via, prog, up_down, through]
  induction oa using OracleComp.inductionOn generalizing t with
  | pure a => rfl
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, comp_bind]
    rcases q with n | q
    · exact congrArg (Comp.sample _) (funext fun u => ih u t)
    · exact (congrArg (Comp.bind (comp fair ((g q).run t))) (funext fun o => ih o.1 o.2)).trans (comp_bind ..).symm

/-- `beside` is VCVio's pair of oracles with separate states. -/
theorem beside_eq (O : Oracle Q R σ) (O' : Oracle Q' R' τ) (u : σ × τ) :
    let pair := QueryImpl.parallelStateT (m := PMF) (spec₁ := hs R) (spec₂ := hs R') O O'
    (∀ q, beside O O' (.inl q) u = (pair (.inl q)).run u) ∧ ∀ q, beside O O' (.inr q) u = (pair (.inr q)).run u :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {C M X Y Z : Type} {A : C → Type} [DecidableEq M] [Fintype X] [Nonempty X] [SampleableType X]
  [Fintype Y] [Nonempty Y] [SampleableType Y]

/-- An adversary answers calls, with a state, dice and an oracle to X. -/
abbrev Adv (A : C → Type) (M X σ : Type) := QueryImpl (hs A) (StateT σ (OracleComp (unifSpec + fn M X)))

/-- The oracles of a game: the adversary over the random oracle, and f after that oracle. -/
noncomputable def gameImpl (f : X → Z) (B : Adv A M X σ) : QueryImpl (hs (Reply A M Z)) (StateT (σ × (fn M X).QueryCache) ProbComp)
  | .inl c => fun u => (fun r => (r.1.1, r.1.2, r.2)) <$> runWith (fn M X).randomOracle ((B c).run u.1) u.2
  | .inr m => fun u => (fun r => (f r.1, u.1, r.2)) <$> ((fn M X).randomOracle m).run u.2

/-- VCVio's probability that the adversary wins. -/
noncomputable def wins (f : X → Z) (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) : ℝ :=
  (Pr[= true | Prod.fst <$> runWith (gameImpl f B) G (s, ∅)]).toReal

/-- An adversary of VCVio as one of the note. -/
noncomputable def adversary (B : Adv A M X σ) (s : σ) : Adversary A M X := ⟨σ, s, fun c s => prog ((B c).run s)⟩

/-- `win` is VCVio's probability. -/
theorem win_eq (f : X → Z) (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) :
    win f (prog G) (adversary B s) = wins f G B s := by
  rw [wins, ← accept_eq, win]
  congr 1; funext q ⟨s, T⟩
  rcases q with c | m
  · refine ((law_map ..).trans (congrArg (PMF.map _) ?_)).symm
    refine (run_state ..).trans (.trans ?_ (Games.N000016.run_eq ..).symm)
    exact congrArg₂ (fun O c => Comp.run O c T) (funext₂ oracle_eq) (up_down _).symm
  · exact ((law_map ..).trans (congrArg (PMF.map _) (oracle_eq m T))).symm

/-- The adversary whose queries the simulator answers. -/
noncomputable def composed (B : Adv A M X σ) (S : Sim M X Y τ) : Adv A M Y (σ × τ) :=
  fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> through S ((B c).run u.1) u.2

omit [DecidableEq M] [Fintype X] [Nonempty X] [SampleableType X] [Fintype Y] [Nonempty Y] [SampleableType Y] in
/-- `compose` is that adversary. -/
theorem compose_eq (B : Adv A M X σ) (s : σ) (S : Sim M X Y τ) (t : τ) :
    (adversary B s).compose (simulator S t) = adversary (composed B S) (s, t) := by
  simp only [adversary, simulator, Adversary.compose, via_eq]
  congr; funext c u
  refine up_bijective.1 ?_
  rw [up_bind, prog, prog, up_down, up_down]
  exact (comp_bind fair _ _).symm.trans (congrArg _ (map_eq_pure_bind ..).symm)

/-- Queries of the adversary go to the left. -/
def left : QueryImpl (unifSpec + fn M X) (OracleComp (unifSpec + hs (Answer M X Z)))
  | .inl n => liftM ((unifSpec + hs (Answer M X Z)).query (.inl n))
  | .inr m => liftM ((unifSpec + hs (Answer M X Z)).query (.inr (.inl m)))

/-- A call runs the adversary, and a query of the game goes to the right. -/
noncomputable def serve (B : Adv A M X σ) : QueryImpl (hs (Reply A M Z)) (StateT σ (OracleComp (unifSpec + hs (Answer M X Z))))
  | .inl c => fun s => simulateQ left ((B c).run s)
  | .inr m => fun s => OracleComp.queryBind (spec := unifSpec + hs (Answer M X Z)) (.inr (.inr m)) fun z => pure (z, s)

/-- Game and adversary as one program. -/
noncomputable def joint (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) :
    OracleComp (unifSpec + hs (Answer M X Z)) Bool :=
  Prod.fst <$> through (serve B) G s

omit [DecidableEq M] [Fintype X] [Nonempty X] [SampleableType X] in
/-- `against` is that program. -/
theorem against_eq (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) :
    against (prog G) (adversary B s) = prog (joint G B s) := by
  have l {α} (oa : OracleComp (unifSpec + fn M X) α) :
      (prog oa).rename .inl (fun _ x => x) = prog (simulateQ (left (Z := Z)) oa) := by
    induction oa using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases t with n | m
      · exact congrArg (Prog.rand _) (funext ih)
      · exact congrArg (Prog.ask _) (funext ih)
  have e : (adversary B s).serve (Z := Z) = fun q t => prog ((serve B q).run t) := by
    funext q t; rcases q with c | m
    · exact l _
    · rfl
  refine up_bijective.1 ?_
  rw [against, e, up_bind]
  erw [via_eq]
  rw [prog, prog, up_down, up_down]
  exact (comp_bind fair _ _).symm.trans (congrArg _ (map_eq_pure_bind ..).symm)

/-- Composition. Let the simulator S keep the advantage of all distinguishers below ε a query, and let game and adversary
ask q queries together. Then the game on out after f is won as often, up to q ε, as the game on out after a random oracle
is won by the composed adversary. -/
theorem composition (f : X → Y) (S : Sim M X Y τ) (t : τ) (ε : ℝ) (h : ∀ (q : ℕ) D, Bounded D q → gap f S t D ≤ q * ε)
    (out : Y → Z) (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) (q : ℕ)
    (hq : Bounded (joint G B s) q) : |wins (out ∘ f) G B s - wins out G (composed B S) (s, t)| ≤ q * ε := by
  rw [← win_eq, ← win_eq, ← compose_eq]
  exact HashToGroup.Game.composition ((simulator_iff f S t ε).2 h) out _ _ (against_eq G B s ▸ (asks_iff _ q).2 hq)

omit [DecidableEq M] [Fintype X] [Nonempty X] [SampleableType X] [Fintype Y] [Nonempty Y] [SampleableType Y] in
/-- If the simulator asks at most d times a query, the composed adversary asks at most d times as much, and the game as much. -/
theorem composed_weighs (G : OracleComp (unifSpec + hs (Reply A M Z)) Bool) (B : Adv A M X σ) (s : σ) (S : Sim M X Y τ) (t : τ)
    {a b d n : ℕ} (hS : ∀ m t, Bounded ((S m).run t) d) (h : Weighs (weights (a * d) b) (joint G B s) n) :
    Weighs (weights a b) (joint G (composed B S) (s, t)) n := by
  rw [← cost_iff, ← against_eq] at h ⊢
  rw [← compose_eq]
  exact compose_cost (fun m t => (asks_iff _ d).2 (hS m t)) h

omit [Fintype X] [Nonempty X] [SampleableType X] [Fintype Y] [Nonempty Y] [SampleableType Y] in
/-- The simulator of a sampler asks at most once a query. -/
theorem sampler_bounded {Ω : Type} [SampleableType Ω] (sample : Y → Ω → X) (m : M) (s : M → Option X) :
    Bounded ((sampler sample m).run s) 1 := by
  have lift {α β} (c : ProbComp α) (k : α → β) :
      ((comp fair (liftComp c (unifSpec + fn M Y))).bind fun a => .pure (k a)).Cost (fun _ => 1) 0 := by
    rw [cost_map]
    induction c using OracleComp.inductionOn with
    | pure a => exact .pure _ _
    | query_bind n k ih => erw [liftComp_bind, comp_bind]; exact .sample _ _ _ ih
  rw [← asks_iff, Games.N000016.asks_iff, prog, up_down, sampler]
  cases h : s m with
  | some x => erw [QueryImpl.withCaching_run_some _ h]; exact .pure _ _
  | none =>
    erw [QueryImpl.withCaching_run_none _ h]
    simp only [map_eq_pure_bind, comp_bind, bind_assoc]
    exact .query (w := fun _ => 1) m _ 0 fun y => lift _ _

open scoped Classical in
/-- A constant map is told apart with one query, whatever the simulator. -/
theorem const_gap (m : M) (y : Y) (S : Sim M X Y τ) (t : τ) :
    let D : OracleComp (unifSpec + hs (Answer M X Y)) Bool :=
      OracleComp.queryBind (spec := unifSpec + hs (Answer M X Y)) (.inr (.inr m)) fun y' : Y => pure (decide (y = y'))
    Bounded D 1 ∧ gap (fun _ : X => y) S t D = 1 - 1 / Fintype.card Y :=
  have h := const_distinguishable m y (simulator S t)
  ⟨(asks_iff _ 1).1 h.1, (advantage_eq _ (simulator S t) S (fun _ _ => (up_down _).symm ▸ .refl _) _).symm.trans h.2⟩

end Games.VCVio.N000016
