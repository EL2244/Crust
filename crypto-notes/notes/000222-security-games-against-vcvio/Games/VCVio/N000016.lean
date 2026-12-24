import Games.N000016.Prog
import Games.VCVio.Keyed
import Games.VCVio.N000005
/-! The indifferentiability game of note 000016 in VCVio's terms. VCVio has no such game; its two worlds are written here as
implementations of an oracle with two interfaces over VCVio's random oracle. -/
open OracleComp OracleSpec Sylvanite ENNReal References.Oracle HashToGroup.Game Games.N000016
namespace Games.VCVio.N000016
variable {Q α σ : Type} {R : Q → Type}

/-- Programs are VCVio's programs over the oracle and an oracle that draws from a named law. -/
theorem ofProg_bijective : Function.Bijective fun p : Prog Q R α => ofComp (up p) := ofComp_bijective.comp up_bijective

/-- `run` is `simulateQ`. -/
theorem run_eq (O : Oracle Q R σ) (p : Prog Q R α) (s : σ) :
    p.run O s = (simulateQ (r := StateT σ PMF) (handler (fun p s => p.map (·, s)) O) (ofComp (up p))).run s :=
  (Games.N000016.run_eq ..).trans (References.Oracle.run_eq ..)

/-- A program of VCVio with fair dice as a program of the note. -/
noncomputable def prog (oa : OracleComp (unifSpec + hs R) α) : Prog Q R α := down (comp fair oa)

/-- At most n queries to the oracle; dice are free. -/
abbrev Bounded (oa : OracleComp (unifSpec + hs R) α) (n : ℕ) : Prop :=
  oa.IsQueryBound n (fun t b => Sum.elim (fun _ => 0) (fun _ => 1) t ≤ b) fun t b => b - Sum.elim (fun _ => 0) (fun _ => 1) t

/-- `Asks` is VCVio's query bound. -/
theorem asks_iff (oa : OracleComp (unifSpec + hs R) α) (n : ℕ) : (prog oa).Asks n ↔ Bounded oa n := by
  rw [Games.N000016.asks_iff, prog, up_down, comp_fair]; exact (cost_iff _ oa n).symm

/-- The run of a program against a stateful oracle of VCVio. -/
noncomputable def runWith (impl : QueryImpl (hs R) (StateT σ ProbComp)) (oa : OracleComp (unifSpec + hs R) α) (s : σ) :
    ProbComp (α × σ) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa).run s

/-- `accept` is VCVio's probability of the output true. -/
theorem accept_eq (impl : QueryImpl (hs R) (StateT σ ProbComp)) (oa : OracleComp (unifSpec + hs R) Bool) (s : σ) :
    (prog oa).accept (fun q s => lawOf ((impl q).run s)) s = (Pr[= true | Prod.fst <$> runWith impl oa s]).toReal := by
  rw [pr_law, law_map, runWith, run_state, Prog.accept, Games.N000016.run_eq, prog, up_down]

variable {M X Y Ω : Type} [DecidableEq M] [Fintype X] [Nonempty X] [SampleableType X] [Fintype Y] [Nonempty Y] [SampleableType Y]

/-- The oracle from M to X. -/
abbrev fn (M X : Type) : OracleSpec M := hs fun _ : M => X

omit [Fintype X] [Nonempty X] [SampleableType X] in
theorem cache_eq (T : M → Option X) (m : M) (x : X) : QueryCache.cacheQuery (spec := fn M X) T m x = Function.update T m (some x) := rfl

/-- The note's random oracle is VCVio's, from every table. -/
theorem oracle_eq (m : M) (T : M → Option X) : lawOf (((fn M X).randomOracle m).run T) = HashToGroup.Game.randomOracle m T := by
  unfold HashToGroup.Game.randomOracle
  cases h : T m with
  | some x => erw [QueryImpl.withCaching_run_some _ h]; simp [lawOf]
  | none =>
    erw [QueryImpl.withCaching_run_none _ h, law_map]
    congr 1; ext x; rw [← pr_law]; simp

/-- The real world: the random oracle, and f after it. -/
noncomputable def realImpl (f : X → Y) : QueryImpl (hs (Answer M X Y)) (StateT (fn M X).QueryCache ProbComp)
  | .inl m => (fn M X).randomOracle m
  | .inr m => f <$> (fn M X).randomOracle m

/-- A simulator answers queries to the primitive, with a state, dice and an oracle to Y. -/
abbrev Sim (M X Y σ : Type) := QueryImpl (fn M X) (StateT σ (OracleComp (unifSpec + fn M Y)))

/-- The ideal world: the simulator over the random oracle, and that oracle. -/
noncomputable def idealImpl (S : Sim M X Y σ) : QueryImpl (hs (Answer M X Y)) (StateT (σ × (fn M Y).QueryCache) ProbComp)
  | .inl m => fun u => (fun r => (r.1.1, r.1.2, r.2)) <$> runWith (fn M Y).randomOracle ((S m).run u.1) u.2
  | .inr m => fun u => (fun r => (r.1, u.1, r.2)) <$> ((fn M Y).randomOracle m).run u.2

/-- VCVio's advantage between the two experiments. -/
noncomputable def gap (f : X → Y) (S : Sim M X Y σ) (s : σ) (D : OracleComp (unifSpec + hs (Answer M X Y)) Bool) : ℝ :=
  (Prod.fst <$> runWith (realImpl f) D ∅).boolDistAdvantage (Prod.fst <$> runWith (idealImpl S) D (s, ∅))

theorem real_eq (f : X → Y) : (fun q T => lawOf ((realImpl (M := M) f q).run T)) = realWorld f := by
  funext q T
  rcases q with m | m
  · exact oracle_eq m T
  · exact (congrArg lawOf (StateT.run_map ..)).trans ((law_map ..).trans (congrArg (PMF.map _) (oracle_eq m T)))

theorem ideal_eq (S : Simulator M X Y) (S' : Sim M X Y S.State) (h : ∀ m s, Same (comp fair ((S' m).run s)) (up (S.step m s))) :
    (fun q u => lawOf ((idealImpl S' q).run u)) = idealWorld S := by
  funext q ⟨s, T⟩
  rcases q with m | m
  · refine (law_map ..).trans (congrArg (PMF.map _) ?_)
    rw [runWith, run_state, h, Games.N000016.run_eq]
    congr 1; funext m T; exact oracle_eq m T
  · exact (law_map ..).trans (congrArg (PMF.map _) (oracle_eq m T))

/-- The advantage is VCVio's, for a simulator of VCVio that no oracle tells from the note's. -/
theorem advantage_eq (f : X → Y) (S : Simulator M X Y) (S' : Sim M X Y S.State)
    (h : ∀ m s, Same (comp fair ((S' m).run s)) (up (S.step m s))) (D : OracleComp (unifSpec + hs (Answer M X Y)) Bool) :
    advantage f S (prog D) = gap f S' S.init D := by
  rw [advantage, ← real_eq, ← ideal_eq S S' h, accept_eq, accept_eq, gap, ProbComp.boolDistAdvantage,
    evalDist_apply_singleton, evalDist_apply_singleton]
  rfl

/-- For such a simulator, indifferentiability is the bound for all of VCVio's distinguishers. -/
theorem indifferentiable_iff (f : X → Y) (S : Simulator M X Y) (S' : Sim M X Y S.State)
    (h : ∀ m s, Same (comp fair ((S' m).run s)) (up (S.step m s))) (ε : ℝ) :
    Indifferentiable f S ε ↔ ∀ (q : ℕ) D, Bounded D q → gap f S' S.init D ≤ q * ε := by
  refine ⟨fun H q D hq => advantage_eq f S S' h D ▸ H q _ ((asks_iff D q).2 hq), fun H q D hq => ?_⟩
  obtain ⟨d, hd, le⟩ := exists_det f S D
  have e : prog (ofDice d) = down (dice d) := congrArg down (comp_ofDice d)
  refine le.trans (e ▸ advantage_eq f S S' h _ ▸ H q _ ((asks_iff _ q).1 ?_))
  rw [e, Games.N000016.asks_iff, up_down]
  exact hd.cost ((Games.N000016.asks_iff D q).1 hq)

/-- Every simulator of VCVio is one of the note's. -/
noncomputable def simulator (S' : Sim M X Y σ) (s : σ) : Simulator M X Y := ⟨σ, s, fun m s => prog ((S' m).run s)⟩

theorem simulator_iff (f : X → Y) (S' : Sim M X Y σ) (s : σ) (ε : ℝ) :
    Indifferentiable f (simulator S' s) ε ↔ ∀ (q : ℕ) D, Bounded D q → gap f S' s D ≤ q * ε :=
  indifferentiable_iff f (simulator S' s) S' (fun _ _ => (up_down _).symm ▸ .refl _) ε

variable [Fintype Ω] [Nonempty Ω] [SampleableType Ω]

/-- The simulator of a sampler: ask the oracle, draw the coins, sample, with VCVio's cache in front. -/
noncomputable def sampler (sample : Y → Ω → X) : Sim M X Y (fn M X).QueryCache :=
  QueryImpl.withCaching (spec := fn M X) fun m => do
    let y ← (liftM ((unifSpec + fn M Y).query (.inr m)) : OracleComp (unifSpec + fn M Y) Y)
    let ω ← (liftComp ($ᵗ Ω) (unifSpec + fn M Y) : OracleComp (unifSpec + fn M Y) Ω)
    return sample y ω

theorem comp_lift (c : ProbComp α) : Same (comp fair (liftComp c (unifSpec + hs R))) (.sample (lawOf c) .pure) := by
  induction c using OracleComp.inductionOn with
  | pure a => exact fun _ _ _ => by simp [comp, Comp.run, lawOf]
  | query_bind n k ih =>
    have e : lawOf (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) = fair n := by ext u; rw [← pr_law]; simp
    intro _ h s
    have l : comp fair (liftComp (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) (unifSpec + hs R)) = .sample (fair n) .pure := rfl
    erw [liftComp_bind, comp_bind, lawOf, liftM_bind, l]
    exact (congrArg₂ PMF.bind e.symm (funext fun u => ih u _ h s)).trans (PMF.bind_bind ..).symm

theorem sampler_same (sample : Y → Ω → X) (m : M) (s : M → Option X) :
    Same (comp fair ((sampler sample m).run s)) (up ((samplerSim sample).step m s)) := by
  unfold sampler samplerSim
  cases h : s m with
  | some x => erw [QueryImpl.withCaching_run_some _ h]; simp only [h]; exact .refl _
  | none =>
    erw [QueryImpl.withCaching_run_none _ h]
    simp only [h, map_eq_pure_bind, comp_bind, up, bind_assoc, ← cache_eq]
    have e : lawOf ($ᵗ Ω) = PMF.uniformOfFintype Ω := by ext x; rw [← pr_law]; simp
    exact (Same.refl (.query m .pure)).bind fun y => (e ▸ comp_lift ($ᵗ Ω)).bind fun _ => .refl _

/-- The note's statement for the simulator of a sampler is the bound for VCVio's distinguishers and that simulator. -/
theorem sampler_iff (f : X → Y) (sample : Y → Ω → X) (ε : ℝ) :
    Indifferentiable (M := M) f (samplerSim sample) ε ↔ ∀ (q : ℕ) D, Bounded D q → gap (M := M) f (sampler sample) ∅ D ≤ q * ε :=
  indifferentiable_iff f (samplerSim sample) (sampler sample) (sampler_same sample) ε

omit [SampleableType X] [SampleableType Y] [SampleableType Ω] in
/-- `jointDist` is VCVio's total variation distance between (x, f x) and (sample y ω, y). -/
theorem jointDist_eq (f : X → Y) (sample : Y → Ω → X) : jointDist f sample =
    (((PMF.uniformOfFintype X).map fun x => (x, f x)).etvDist
      ((PMF.uniformOfFintype Y).bind fun y => (PMF.uniformOfFintype Ω).map fun ω => (sample y ω, y))).toReal := by
  letI : DecidableEq X := fun _ _ => Classical.propDecidable _
  letI : DecidableEq Y := fun _ _ => Classical.propDecidable _
  have a (x y) : (((PMF.uniformOfFintype X).map fun x => (x, f x)) (x, y)).toReal = (if f x = y then 1 else 0 : ℝ) / Fintype.card X := by
    rw [PMF.map_apply, tsum_eq_single x fun x' h => by simp [h.symm]]
    by_cases h : f x = y <;> simp [h, eq_comm (a := y)]
  have b (x y) : (((PMF.uniformOfFintype Y).bind fun y => (PMF.uniformOfFintype Ω).map fun ω => (sample y ω, y)) (x, y)).toReal =
      (Finset.univ.filter fun ω => sample y ω = x).card / (Fintype.card Y * Fintype.card Ω : ℝ) := by
    rw [PMF.bind_apply, tsum_eq_single y fun y' h => by simp [PMF.map_apply, h.symm], PMF.map_apply, tsum_fintype]
    simp [← Finset.sum_filter, eq_comm, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have d (u v : ℝ≥0∞) (hu : u ≠ ⊤) (hv : v ≠ ⊤) : (ENNReal.absDiff u v).toReal = |u.toReal - v.toReal| := by
    rcases le_total u v with h | h
    · rw [ENNReal.absDiff, tsub_eq_zero_of_le h, zero_add, ENNReal.toReal_sub_of_le h hv, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hv h))]
    · rw [ENNReal.absDiff, tsub_eq_zero_of_le h, add_zero, ENNReal.toReal_sub_of_le h hu,
        abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hu h))]
  rw [PMF.etvDist, ENNReal.toReal_div, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
    unfold ENNReal.absDiff; exact add_ne_top.2 ⟨sub_ne_top (PMF.apply_ne_top _ _), sub_ne_top (PMF.apply_ne_top _ _)⟩, Fintype.sum_prod_type]
  simp only [d _ _ (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), a, b, jointDist]
  rw [one_div, inv_mul_eq_div]; congr

/-- Every finite type that has an element can be drawn. -/
theorem sampleable (α : Type) [Fintype α] [Nonempty α] : Nonempty (SampleableType α) :=
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  ⟨.ofEquiv (Fintype.equivFin α).symm⟩

end Games.VCVio.N000016
