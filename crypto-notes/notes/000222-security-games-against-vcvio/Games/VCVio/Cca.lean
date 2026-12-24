import Games.Layer.Cca
import Games.Layer.Monad
import Games.VCVio.Dice
import VCVio.CryptoFoundations.AsymmEncAlg.INDCCA
/-! `Cipher.cca` is VCVio's IND-CCA experiment. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {Q M PK SK C α : Type} {R : Q → Type} (X : AsymmEncAlg (OracleComp (unifSpec + hs R)) M PK SK C)

/-- A scheme of VCVio as a scheme of the layer. -/
noncomputable def cipher : Cipher Q R M PK SK C :=
  ⟨comp fair X.keygen, fun pk m => comp fair (X.encrypt pk m), fun sk c => comp fair (X.decrypt sk c)⟩

theorem opener_eq (sk : SK) (b : Option C) (impl : QueryImpl (unifSpec + hs R + (C →ₒ Option M)) (OracleComp (unifSpec + hs R)))
    (h0 : ∀ t, impl (.inl t) = liftM ((unifSpec + hs R).query t)) (h1 : ∀ c, comp fair (impl (.inr c)) = (cipher X).opener sk b (.inr c))
    (oa : OracleComp (unifSpec + hs R + (C →ₒ Option M)) α) :
    comp fair (simulateQ impl oa) = (dice (forger oa)).subst ((cipher X).opener sk b) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, comp_bind]
    simp only [ih]
    rcases t with (t | q) | c
    · rw [h0]; rfl
    · rw [h0]; rfl
    · rw [h1]; rfl

theorem run_lift {σ} (h : ∀ q, σ → PMF (R q × σ)) (c : ProbComp α) (s) :
    (comp fair (liftM c : OracleComp (unifSpec + hs R) α)).run h s = (lawOf c).map (·, s) := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [comp, Comp.run, lawOf, PMF.pure_map]
  | query_bind n k ih =>
    have e : lawOf (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) = fair n := by ext u; rw [← pr_law]; simp
    rw [liftM_bind, comp_bind, lawOf, liftM_bind]
    refine Eq.trans ?_ ((congrArg (PMF.bind · _) e).symm.trans (PMF.map_bind ..).symm)
    exact congrArg (PMF.bind _) (funext ih)

variable [DecidableEq C] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ t : (hs R).Domain, SampleableType ((hs R).Range t)]

/-- In the random oracle model, VCVio's advantage is the distance between the two values of the bit. -/
theorem cca_rom (A : X.IND_CCA_Adversary) :
    let world := fun b => rom (unif R) ((cipher X).cca (fun pk => dice (forger (A.chooseMessages pk)))
      (fun t c => dice (forger (A.distinguish t c))) b) true
    AsymmEncAlg.IND_CCA_Advantage (stateful (hs R).randomOracle ∅) A = |(world true).toReal - (world false).toReal| := by
  intro world
  let W := fun b => rom (unif R) ((cipher X).cca (fun pk => dice (forger (A.chooseMessages pk))) (fun t c => dice (forger (A.distinguish t c))) b)
  have r : ∀ (c : OracleComp (unifSpec + hs R) Bool) x, (stateful (hs R).randomOracle ∅).evalDist c {x} = rom (unif R) (comp fair c) x :=
    fun c x => by
      have h := congrArg (PMF.map Prod.fst) (ro_agrees c [])
      rw [PMF.map_comp, ← law_map] at h
      rw [comp_fair, rom]
      exact (evalDist_apply_singleton _ _).trans <| (pr_law _ _).trans (congrArg (· x) h)
  have u : lawOf ($ᵗ Bool) = PMF.uniformOfFintype Bool := by ext x; rw [← pr_law]; simp
  have g : ∀ x, AsymmEncAlg.IND_CCA_Game (stateful (hs R).randomOracle ∅) A {x} =
      ((PMF.uniformOfFintype Bool).bind fun b => (W b).map (b == ·)) x := fun x => by
    rw [AsymmEncAlg.IND_CCA_Game, r]
    refine congrArg (fun p : PMF Bool => p x) ?_
    have pre := fun sk => opener_eq (α := M × M × A.State) X sk none (X.IND_CCA_preChallengeImpl sk) (fun _ => rfl) fun _ => by
      simp [Cipher.opener]; rfl
    have post := fun sk c => opener_eq (α := Bool) X sk (some c) (X.IND_CCA_postChallengeImpl sk c) (fun _ => rfl) fun d => by
      show comp fair (if d = c then _ else _) = _
      by_cases e : d = c <;> simp [Cipher.opener, e] <;> rfl
    simp only [W, rom, Cipher.cca, comp_bind, run_bind, PMF.map_bind]
    rw [PMF.bind_comm]; congr; funext k
    erw [pre]
    rw [PMF.bind_comm]; congr; funext o
    erw [run_lift, u, PMF.bind_map]
    congr; funext b
    simp only [Function.comp]
    congr; funext c
    erw [post]
    simp [comp, Comp.run, Function.comp_def, ← PMF.bind_pure_comp]
  have t : ∀ b, (W b false).toReal = 1 - (W b true).toReal := fun b => by
    have := congrArg ENNReal.toReal ((tsum_fintype _).symm.trans (W b).tsum_coe)
    rw [Fintype.sum_bool, ENNReal.toReal_add ((W b).apply_ne_top _) ((W b).apply_ne_top _), ENNReal.toReal_one] at this
    linarith
  rw [AsymmEncAlg.IND_CCA_Advantage, MeasureTheory.Measure.boolBias, g, g]
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply]
  simp [ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top, t]
  congr 1; ring

end Games.VCVio
