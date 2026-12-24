import References.Oracle
import Games.Layer
import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.SimSemantics.StateT.BundledSemantics
/-! The games of `Games/Layer.lean` are the experiments of VCVio. A VCVio program asks an oracle `C` for coins, where `t` is drawn
from `law t`, and the oracle `R`. With `C = unifSpec` these are VCVio's usual programs, and with `C = laws` all programs of note 000005. -/
open OracleComp OracleSpec Sylvanite ENNReal References.Oracle
namespace Games.VCVio
universe u
variable {ι : Type u} {C : OracleSpec.{u, 0} ι} (law : ∀ t, PMF (C t)) {Q M PK SK S α β σ : Type} {R : Q → Type}

/-- A program of VCVio as a program of note 000005. -/
noncomputable def comp (oa : OracleComp (C + hs R) α) : Comp Q R α :=
  OracleComp.construct (C := fun _ => Comp Q R α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl t, k => .sample (law t) k
      | .inr q, k => .query q k) oa

/-- The same for a program that also asks for signatures. -/
noncomputable def caller (oa : OracleComp (C + hs R + (M →ₒ S)) α) : Comp (Q ⊕ M) (SumR R fun _ => S) α :=
  OracleComp.construct (C := fun _ => Comp (Q ⊕ M) (SumR R fun _ => S) α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl (.inl t), k => .sample (law t) k
      | .inl (.inr q), k => .query (.inl q) k
      | .inr m, k => .query (.inr m) k) oa

/-- A scheme of VCVio as a scheme of the layer. -/
noncomputable def scheme (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) : Scheme Q R M PK SK S :=
  ⟨comp law X.keygen, fun pk sk m => comp law (X.sign pk sk m), fun pk m s => comp law (X.verify pk m s)⟩

theorem comp_bind (oa : OracleComp (C + hs R) α) (f : α → OracleComp (C + hs R) β) :
    comp law (oa >>= f) = (comp law oa).bind fun a => comp law (f a) := by
  induction oa using OracleComp.recOn with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with t | q
    · exact congrArg (Comp.sample _) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)

theorem bind_assoc {γ} (c : Comp Q R α) (f : α → Comp Q R β) (g : β → Comp Q R γ) :
    (c.bind f).bind g = c.bind fun a => (f a).bind g := by
  induction c <;> simp_all [Comp.bind]

/-- The oracle that VCVio's experiment gives to the forger. -/
abbrev served (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (pk : PK) (sk : SK) :
    QueryImpl (C + hs R + (M →ₒ S)) (WriterT (QueryLog (M →ₒ S)) (OracleComp (C + hs R))) :=
  (HasQuery.toQueryImpl (spec := C + hs R) (m := OracleComp (C + hs R))).liftTarget
    (WriterT (QueryLog (M →ₒ S)) (OracleComp (C + hs R))) + X.signingOracle pk sk

/-- VCVio's log as a list of pairs, newest first. -/
def pairs (log : QueryLog (M →ₒ S)) : List (M × S) := (log.map fun e => (e.1, e.2)).reverse

theorem signer_eq (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (pk : PK) (sk : SK)
    (oa : OracleComp (C + hs R + (M →ₒ S)) α) (l : List (M × S)) :
    (caller law oa).sim ((scheme law X).signer pk sk) l =
      (comp law (simulateQ (served X pk sk) oa).run).bind fun o => .pure (o.1, pairs o.2 ++ l) := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', comp_bind, bind_assoc]
    simp only [map_eq_pure_bind, comp_bind, bind_assoc]
    rcases t with (t | q) | m
    · exact congrArg (Comp.sample _) (funext fun u => ih u l)
    · exact congrArg (Comp.query _) (funext fun u => ih u l)
    · have e : (served X pk sk (.inr m)).run = X.sign pk sk m >>= fun s => pure (s, [⟨m, s⟩]) := by
        simp [served, SignatureAlg.signingOracle]
      erw [e, comp_bind, bind_assoc]
      refine (bind_assoc ..).trans (congrArg (Comp.bind _) (funext fun s => (ih s _).trans ?_))
      refine congrArg (Comp.bind _) (funext fun o => ?_)
      simp [comp, Comp.bind, pairs]

/-- VCVio's experiment for unforgeability with any test of freshness in the place of its own. -/
theorem forge_eq (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (A : X.unforgeableAdv) (fresh : List (M × S) → M × S → Bool) :
    comp law (do
      let (pk, sk) ← X.keygen
      let ((msg, s), log) ← (simulateQ (served X pk sk) (A.main pk)).run
      let verified ← X.verify pk msg s
      return fresh (pairs log) (msg, s) && verified) = (scheme law X).forge fresh fun pk => caller law (A.main pk) := by
  simp only [comp_bind, Scheme.forge, signer_eq, bind_assoc]
  simp [scheme, Comp.bind, comp]

/-- `rt` runs programs as `F` runs their translations. -/
def Runs (rt : ProbCompRuntime (OracleComp (C + hs R))) (F : Comp Q R Bool → PMF Bool) : Prop :=
  ∀ c, rt.evalDist c {true} = F (comp law c) true

/-- `euf` is VCVio's experiment for existential unforgeability. -/
theorem euf_eq {rt F} (h : Runs law rt F) (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (A : X.unforgeableAdv) :
    A.advantage rt = F ((scheme law X).euf fun pk => caller law (A.main pk)) true := by
  classical
  rw [Scheme.euf, ← forge_eq, ← h, SignatureAlg.unforgeableAdv.advantage, SignatureAlg.unforgeableExp]
  congr 3; funext ⟨pk, sk⟩
  refine bind_congr fun ⟨⟨m, s⟩, log⟩ => bind_congr fun v => ?_
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst, pairs, Function.comp_def, -not_exists]

/-- `suf` is VCVio's experiment for strong unforgeability. -/
theorem suf_eq {rt F} (h : Runs law rt F) (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (A : X.strongUnforgeableAdv) :
    A.advantage rt = F ((scheme law X).suf fun pk => caller law (A.main pk)) true := by
  classical
  rw [Scheme.suf, ← forge_eq law X ⟨A.main⟩, ← h, SignatureAlg.strongUnforgeableAdv.advantage, SignatureAlg.strongUnforgeableExp,
    SignatureAlg.strongUnforgeableGame]
  congr 3; funext ⟨pk, sk⟩
  refine bind_congr fun ⟨⟨m, s⟩, log⟩ => bind_congr fun v => ?_
  have : (m, s) ∈ pairs log ↔ ⟨m, s⟩ ∈ log := by
    simp only [pairs, List.mem_reverse, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨_, h, e, e'⟩ => e ▸ e' ▸ h, fun h => ⟨_, h, rfl, rfl⟩⟩
  simp [SignatureAlg.signingLogContains, this]

/-- `nma` is VCVio's experiment for forgery from the key alone. -/
theorem nma_eq {rt F} (h : Runs law rt F) (X : SignatureAlg (OracleComp (C + hs R)) M PK SK S) (A : X.eufNmaAdv) :
    A.advantage rt = F ((scheme law X).nma fun pk => comp law (A.main pk)) true := by
  rw [SignatureAlg.eufNmaAdv.advantage, SignatureAlg.eufNmaExp, h]
  simp only [comp_bind]; rfl

/-- `lawOf` gives the masses of VCVio's measure. -/
theorem law_eq [MeasurableSpace α] [MeasurableSingletonClass α] (c : ProbComp α) (x : α) : 𝒟[c] {x} = lawOf c x :=
  (evalDist_apply_singleton ..).trans (pr_law ..)

/-- Fair dice. -/
noncomputable abbrev fair (n : ℕ) : PMF (unifSpec n) := PMF.uniformOfFintype (Fin (n + 1))

theorem comp_fair (oa : OracleComp (unifSpec + hs R) α) : comp fair oa = toComp oa := by
  induction oa using OracleComp.recOn with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with t | q
    · exact congrArg (Comp.sample _) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)

theorem comp_laws (c : Comp Q R α) : comp (C := laws) (·.2) (ofComp c) = c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample _) (funext ih)

/-- VCVio's runtime for a stateful oracle, the form that its Fiat-Shamir, GPV, Fischlin and Fujisaki-Okamoto developments use. -/
noncomputable def stateful (impl : QueryImpl (hs R) (StateT σ ProbComp)) (s : σ) : ProbCompRuntime (OracleComp (unifSpec + hs R)) :=
  ⟨.withStateOracle impl s, .ofMonadLift _, MeasureSemanticsVia.withStateOracle_evalDist_map impl s⟩

theorem run_state (impl : QueryImpl (hs R) (StateT σ ProbComp)) (oa : OracleComp (unifSpec + hs R) α) (s : σ) :
    lawOf ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa).run s) =
      (comp fair oa).run (fun q s => lawOf ((impl q).run s)) s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp [comp, Comp.run, lawOf]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, lawOf, liftM_bind]
    rcases t with m | q
    · have e : lawOf ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) (.inl m)).run s) = (fair m).map (·, s) := by
        refine (law_map (fun u => (u, s)) (liftM (unifSpec.query m) : ProbComp (Fin (m + 1)))).trans ?_
        congr 1; ext u; rw [← pr_law]; simp
      exact (congrArg (PMF.bind · _) e).trans <| (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun u => ih u s))
    · exact congrArg (PMF.bind _) (funext fun o => ih o.1 o.2)

/-- Against any stateful oracle of VCVio, `run` is its runtime. -/
theorem runs_stateful (impl : QueryImpl (hs R) (StateT σ ProbComp)) (s : σ) :
    Runs fair (stateful impl s) fun c => (c.run (fun q s => lawOf ((impl q).run s)) s).map Prod.fst := fun c => by
  beta_reduce; rw [← run_state, ← law_map, ← pr_law, ← evalDist_apply_singleton]; rfl

/-- Against VCVio's random oracle, `rom` is its runtime. -/
theorem runs_rom [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ t : (hs R).Domain, SampleableType ((hs R).Range t)] :
    Runs fair (stateful (hs R).randomOracle ∅) (rom (unif R)) := fun c => by
  have h := congrArg (PMF.map Prod.fst) (ro_agrees c [])
  rw [PMF.map_comp, ← law_map] at h
  rw [comp_fair, rom]
  exact (evalDist_apply_singleton _ _).trans <| (pr_law _ _).trans (congrArg (· true) h)

/-- A runtime for the programs over `laws`: laws are drawn, queries are answered by `h` from the state `s`. -/
noncomputable def drawn (h : ∀ q, σ → PMF (R q × σ)) (s : σ) : ProbCompRuntime (OracleComp (laws + hs R)) where
  toMeasureSemanticsVia :=
    { Sem := StateT σ PMF, instMonadSem := inferInstance
      interpret := simulateQ' (r := StateT σ PMF) (handler (fun p s => p.map (·, s)) h)
      observe := fun mx => (StateT.run' mx s).toMeasure
      observe_apply_univ_le_one := fun _ => MeasureTheory.prob_le_one }
  toProbCompLift := ⟨simulateQ' fun n => liftM ((laws + hs R).query (.inl ⟨_, fair n⟩))⟩
  evalDist_map_eq f hf mx := by
    simp only [MeasureSemanticsVia.evalDist, simulateQ'_apply, simulateQ_map, StateT.run'_map']
    exact (PMF.toMeasure_map f _ hf).symm

/-- For all programs of note 000005, `run` is this runtime. -/
theorem runs_drawn (h : ∀ q, σ → PMF (R q × σ)) (s : σ) : Runs (C := laws) (·.2) (drawn h s) fun c => (c.run h s).map Prod.fst := fun c => by
  obtain ⟨c, rfl⟩ := ofComp_bijective.2 c
  rw [comp_laws]; beta_reduce; rw [run_eq]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

end Games.VCVio
