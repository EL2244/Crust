import Games.Layer.Kem
import Games.VCVio.Layer
import VCVio.CryptoFoundations.KeyEncapMech
/-! `Kem.cca` is VCVio's game for IND-CCA, for programs with fair dice. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {Q K PK SK C σ α : Type} {R : Q → Type} [DecidableEq C] [Fintype K] [Nonempty K] [SampleableType K]
  (X : KEMScheme (OracleComp (unifSpec + hs R)) K PK SK C)

noncomputable def kem : Kem Q R K PK SK C := ⟨comp fair X.keygen, fun pk => comp fair (X.encaps pk), fun sk c => comp fair (X.decaps sk c)⟩

omit [Fintype K] [Nonempty K] [SampleableType K] in
theorem opened (sk : SK) (b : Option C) (impl : QueryImpl X.IND_CCA_oracleSpec (OracleComp (unifSpec + hs R)))
    (h₁ : ∀ t, impl (.inl t) = liftM ((unifSpec + hs R).query t)) (h₂ : ∀ c, comp fair (impl (.inr c)) = (kem X).opener sk b (.inr c))
    (oa : OracleComp (unifSpec + hs R + (C →ₒ Option K)) α) : comp fair (simulateQ impl oa) = (caller fair oa).subst ((kem X).opener sk b) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    erw [simulateQ_bind, simulateQ_spec_query, comp_bind]
    rcases t with (t | q) | c
    · erw [h₁]; exact congrArg (Comp.sample _) (funext ih)
    · erw [h₁]; exact congrArg (Comp.query _) (funext ih)
    · erw [h₂]; exact congrArg (Comp.bind _) (funext ih)

theorem lifted (impl : QueryImpl (hs R) (StateT σ ProbComp)) (s : σ) (c : ProbComp α) :
    Same (comp fair ((stateful impl s).liftProbComp c)) (.sample (lawOf c) .pure) := by
  induction c using OracleComp.inductionOn with
  | pure a => exact fun _ _ _ => by simp [lawOf, Comp.run]; rfl
  | query_bind t k ih =>
    intro τ h u
    have : lawOf (liftM (unifSpec.query t) >>= k) = (fair t).bind fun i => lawOf (k i) := by
      rw [lawOf, liftM_bind]; congr 1; ext i; erw [← pr_law]; simp
    rw [this, Comp.run, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun i => ih i τ h u)

/-- Under any oracle with a state. -/
theorem cca_eq (impl : QueryImpl (hs R) (StateT σ ProbComp)) (s : σ) (A : X.IND_CCA_Adversary) (b : Bool) :
    X.IND_CCA_Game (stateful impl s) A {b} = (((kem X).cca (fun pk => caller fair (A.preChallenge pk))
      fun st c k => caller fair (A.postChallenge st c k)).run (fun q s => lawOf ((impl q).run s)) s).map Prod.fst b := by
  have run (c : OracleComp (unifSpec + hs R) Bool) :
      (stateful impl s).evalDist c {b} = ((comp fair c).run (fun q s => lawOf ((impl q).run s)) s).map Prod.fst b := by
    rw [← run_state, ← law_map, ← pr_law, ← evalDist_apply_singleton]; rfl
  have unif (β : Type) [Fintype β] [Nonempty β] [SampleableType β] : lawOf (uniformSample β) = PMF.uniformOfFintype β := by ext x; rw [← pr_law]; simp
  rw [KEMScheme.IND_CCA_Game, run]
  refine congrArg (fun p => PMF.map Prod.fst p b) ((?_ : Same _ _) _ _ _)
  simp only [comp_bind, Kem.cca]
  refine (Same.refl _).bind fun k => ?_
  erw [opened X k.2 none _ (fun _ => rfl) fun _ => rfl]
  refine (Same.refl _).bind fun st => (unif Bool ▸ lifted impl s _).bind fun b => (Same.refl _).bind fun c => (unif K ▸ lifted impl s _).bind fun u => ?_
  erw [opened X k.2 (some c.1) _ (fun _ => rfl) fun y => by
    by_cases h : y = c.1 <;> simp [KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add, Kem.opener, h, kem] <;> rfl]
  exact .refl _

end Games.VCVio
