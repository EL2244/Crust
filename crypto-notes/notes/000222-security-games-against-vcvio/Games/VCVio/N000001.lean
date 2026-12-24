import Games.N000001.Mldsa
import Games.N000001.Threshold
import Games.VCVio.Lattice
import Games.VCVio.N000005
import Games.VCVio.Keyed
import Games.VCVio.Kem
import VCVio.CryptoFoundations.PRG
import Common.Tools.StatDist
/-! Note 000001 in VCVio's terms. -/
open Common hiding laws
open OracleComp OracleSpec Sylvanite References.Oracle Common.Ladder Classical
namespace Games.VCVio.N000001
open Games.N000001
variable {Q α : Type} {R : Q → Type}

/-- Programs are VCVio's programs over the oracle and one more, which draws from a named law. -/
theorem prog_bijective : Function.Bijective fun p : Prog Q R α => ofComp (up p) := ofComp_bijective.comp up_bijective

/-- `statDist` is VCVio's total variation distance. -/
theorem statDist_eq (p q : PMF α) : statDist p q = (p.etvDist q).toReal := by rw [statDist_eq_excess, N000005.etvDist_eq]; rfl

/-- A scheme of the note as one of VCVio. -/
noncomputable def alg (Γ : SigScheme Q R) : SignatureAlg (OracleComp (laws + hs R)) Bytes Γ.PK Γ.SK (Option Γ.Sig) :=
  ⟨ofComp (Games.N000001.scheme Γ).keygen, fun pk sk m => ofComp ((Games.N000001.scheme Γ).sign pk sk m), fun pk m s => ofComp ((Games.N000001.scheme Γ).verify pk m s)⟩

theorem scheme_alg (Γ : SigScheme Q R) : VCVio.scheme (C := laws) (·.2) (alg Γ) = Games.N000001.scheme Γ := by
  simp only [VCVio.scheme, alg, comp_laws]

def ofCaller {M S} : Comp (Q ⊕ M) (SumR R fun _ => S) α → OracleComp (laws + hs R + (M →ₒ S)) α
  | .pure a => pure a
  | .sample p k => OracleComp.queryBind (spec := laws + hs R + (M →ₒ S)) (.inl (.inl ⟨_, p⟩)) fun r => ofCaller (k r)
  | .query (.inl q) k => OracleComp.queryBind (spec := laws + hs R + (M →ₒ S)) (.inl (.inr q)) fun r => ofCaller (k r)
  | .query (.inr m) k => OracleComp.queryBind (spec := laws + hs R + (M →ₒ S)) (.inr m) fun r => ofCaller (k r)

theorem caller_ofCaller {M S} (c : Comp (Q ⊕ M) (SumR R fun _ => S) α) : caller (C := laws) (·.2) (ofCaller c) = c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih => rcases q with q | m <;> exact congrArg (Comp.query _) (funext ih)

section
variable (Γ : SigScheme Q R) {σ : Type} (h : ∀ x, σ → PMF (R x × σ)) (s : σ)

/-- UF-NMA of the note is VCVio's experiment, run by `drawn` under any oracle with a state. -/
theorem nma_eq (B) : Γ.nma ⟨σ, .pure s, h⟩ B = (SignatureAlg.eufNmaAdv.advantage (sigAlg := alg Γ) (drawn h s)
    ⟨fun pk => ofComp ((up (B pk)).bind fun o => .pure (o.1, some o.2))⟩).toReal := by
  rw [VCVio.nma_eq _ (runs_drawn h s), scheme_alg, Games.N000001.nma_eq]; simp only [comp_laws, Games.N000001.law, PMF.pure_bind]

/-- EUF-CMA likewise. -/
theorem euf_eq (B) : Γ.euf ⟨σ, .pure s, h⟩ B =
    (SignatureAlg.unforgeableAdv.advantage (sigAlg := alg Γ) (drawn h s) ⟨fun pk => ofCaller (Games.N000001.forger B pk)⟩).toReal := by
  rw [VCVio.euf_eq _ (runs_drawn h s), scheme_alg, Games.N000001.euf_eq]; simp only [caller_ofCaller, Games.N000001.law, PMF.pure_bind]

/-- SUF-CMA likewise. -/
theorem suf_eq (B) : Γ.suf ⟨σ, .pure s, h⟩ B =
    (SignatureAlg.strongUnforgeableAdv.advantage (sigAlg := alg Γ) (drawn h s) ⟨fun pk => ofCaller (Games.N000001.forger B pk)⟩).toReal := by
  rw [VCVio.suf_eq _ (runs_drawn h s), scheme_alg, Games.N000001.suf_eq]; simp only [caller_ofCaller, Games.N000001.law, PMF.pure_bind]

/-- Each forger of VCVio is matched by one of the note. -/
theorem euf_back (s₀) (A : (alg Γ).unforgeableAdv) : (A.advantage (drawn h s)).toReal ≤
    Γ.euf ⟨σ, .pure s, h⟩ (Games.N000001.back s₀ fun pk => caller (C := laws) (·.2) (A.main pk)) := by
  rw [VCVio.euf_eq _ (runs_drawn h s), scheme_alg]
  exact le_of_eq_of_le (by simp only [Games.N000001.law, PMF.pure_bind]) (Games.N000001.euf_back _ s₀ _)

/-- The same for SUF-CMA. -/
theorem suf_back (s₀) (A : (alg Γ).strongUnforgeableAdv) : (A.advantage (drawn h s)).toReal ≤
    Γ.suf ⟨σ, .pure s, h⟩ (Games.N000001.back s₀ fun pk => caller (C := laws) (·.2) (A.main pk)) := by
  rw [VCVio.suf_eq _ (runs_drawn h s), scheme_alg]
  exact le_of_eq_of_le (by simp only [Games.N000001.law, PMF.pure_bind]) (Games.N000001.suf_back _ s₀ _)

/-- With one party, the threshold game at each level is VCVio's experiment. -/
theorem solo_eq (f release level B) : (Threshold.Model.static f).adv ⟨σ, .pure s, h⟩ ∅ (goal f release level) (plays B) =
    (SignatureAlg.unforgeableAdv.advantage (sigAlg := alg Γ) (drawn h s) ⟨fun pk => ofCaller (Games.N000001.forger B pk)⟩).toReal :=
  (Games.N000001.solo_eq ..).trans (euf_eq ..)
end

section
variable (W : World) {sA : ProbComp (Rho × Mat)} (hA : Same (up W.matrix) (.sample (lawOf sA) .pure))
include hA

/-- MLWE: for samplers with the note's laws, and a distinguisher of VCVio with the law of the note's. -/
theorem mlwe_eq {sS sE sU} (hS : lawOf sS = boxInt 5 (-4) 8) (hE : lawOf sE = boxInt 6 (-4) 8) (hU : lawOf sU = Common.unif _)
    (D : W.Distinguisher (Vec 6 Fq)) (B) (hB : ∀ a t, lawOf (B (a, t)) = law W.env (bit (up (D a t)))) :
    |W.mlwe65 D| = NoisyLearning.advantage ⟨sA, sS, modq <$> sE, fun s a => a.2.app (modq s), sU⟩ B := by
  rw [Games.N000001.mlwe_eq W _ hA, lwe_eq, law_map, hS, hE, hU, funext fun x : _ × _ => hB x.1 x.2]

/-- MSIS. -/
theorem msis_eq (b₁ b₂ D B) (hB : ∀ a, lawOf (B a) = law W.env (up (D a))) : W.msis b₁ b₂ D = (SIS.advantage ⟨sA, fun a y =>
    decide (y ≠ 0 ∧ a.2.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ b₁ ∧ size (centred y.2) ≤ b₂)⟩ B).toReal := by
  rw [Games.N000001.msis_eq W _ hA, sis_eq, funext hB]
end

/-- Each law that dice can draw is the law of a program of VCVio. -/
theorem exists_law {p : PMF α} (h : Rolled p) : ∃ B : ProbComp α, lawOf B = p := by
  obtain ⟨d, hd⟩ := h Empty fun e => nomatch e
  exact ⟨ofCoins d, (law_ofCoins d).trans ((hd.eval _).trans (PMF.bind_pure p))⟩

/-- IND-CCA, for a mechanism and a distinguisher of VCVio that act as the note's: the bias of the guess in VCVio's game. -/
theorem cca_eq {K σ : Type} [Fintype K] [Nonempty K] [SampleableType K] (X : Common.Kem Q R K) (impl : QueryImpl (hs R) (StateT σ ProbComp)) (s : σ)
    (D) (X' : KEMScheme (OracleComp (unifSpec + hs R)) K X.EK X.DK X.CT) (post)
    (hk : Same (VCVio.kem X').keygen (Games.N000001.kem X).keygen) (he : ∀ pk, Same ((VCVio.kem X').encaps pk) ((Games.N000001.kem X).encaps pk))
    (hd : ∀ sk c, Same ((VCVio.kem X').decaps sk c) ((Games.N000001.kem X).decaps sk c))
    (hD : ∀ pk c k, Same (caller fair (post pk c k)) (bit (up₂ (D (pk, c, k))))) :
    let G := X'.IND_CCA_Game (stateful impl s) ⟨X.EK, pure, post⟩
    |X.cca ⟨σ, .pure s, fun q s => lawOf ((impl q).run s)⟩ D| = |(G {true}).toReal - (G {false}).toReal| := by
  intro G
  have w (b) : Same ((VCVio.kem X').world (fun pk c k => caller fair (post pk c k)) b)
      ((Games.N000001.kem X).world (fun pk c k => bit (up₂ (D (pk, c, k)))) b) :=
    hk.bind fun k => (he _).bind fun c σ h s => congrArg (PMF.bind _) (funext fun u => by
      rw [run_subst, run_subst, hD]; congr; funext q t
      rcases q with q | y
      · rfl
      · simp only [Kem.opener]; split
        exacts [rfl, hd ..])
  simp only [G, VCVio.cca_eq]
  refine (Games.N000001.cca_eq ..).trans (.trans ?_ (Kem.cca_bias ..).symm)
  simp only [Games.N000001.law, PMF.pure_bind]
  rw [w true, w false]

/-- The PRF game, for a distinguisher of VCVio that acts as the note's with its environment inside. -/
theorem prf_eq {K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [DecidableEq X] [SampleableType Y] (E : Env Q R)
    (F : PRFScheme K X Y) (hF : lawOf F.keygen = Common.unif K) (D) (B : PRFScheme.PRFAdversary X Y)
    (hB : Same (comp (R := fun _ => Y) fair B) (inside E D)) : |prf E (fun k x => pure (F.eval k x)) D| = F.prfAdvantage B := by
  refine (Games.N000001.prf_eq ..).trans (.trans ?_ (adv_eq _ _ _ _ (pr_law _ _) (pr_law _ _)))
  rw [prfReal_eq, prfIdeal_eq, dice_toDice, hF, prfIdeal, prfIdeal, hB.rom, prfReal, prfReal, funext fun k => hB.eval (F.eval k)]

/-- A fixed generator against uniform values. -/
theorem prg_eq {K X : Type} [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [SampleableType K] [SampleableType X] (E : Env Q R) (G : K → X) (D)
    (B : X → ProbComp Bool) (hB : ∀ x, lawOf (B x) = law E (bit (up (D x)))) :
    |prg E (fun k => pure (G k)) (Common.unif X) D| = PRGScheme.prgAdvantage ⟨G⟩ B := by
  have u (β : Type) [Fintype β] [Nonempty β] [SampleableType β] : lawOf (uniformSample β) = Common.unif β := by
    ext x; rw [← pr_law]; simp [Common.unif]
  rw [prg, tell_eq, adv_toReal, PRGScheme.prgAdvantage, ProbComp.boolDistAdvantage, evalDist_apply_singleton, evalDist_apply_singleton, pr_law, pr_law]
  simp only [PRGScheme.prgRealExp, PRGScheme.prgIdealExp, liftM_bind, hB, u, up_bind, up_sample, up_pure, bit, Comp.bind, law_sample]
  rfl

/-- Collisions. -/
theorem collision_eq {X Y : Type} [DecidableEq X] [DecidableEq Y] (E : Env Q R) (f : X → Y) (D B) (hB : lawOf B = law E (up D)) :
    Common.collision E (fun x => pure (f x)) D = (CollisionResistance.crAdvantage f B).toReal := by
  unfold CollisionResistance.crAdvantage
  rw [Games.N000001.collision_eq, evalDist_apply_singleton, pr_law, VCVio.collision_eq, hB]; congr!

/-- SelfTargetMSIS in its published form: a solver of VCVio that acts as the note's and then asks for its own input has the same success. -/
theorem stmsis_eq [Nonempty Ball] [SampleableType Ball] {sP} (hP : lawOf sP = Common.unif _) (ζ D)
    (B : SelfTargetMSIS.Adversary ⟨sP, fun A t h (y : Ball) r => fits ζ A t h y r⟩)
    (hB : ∀ a, Same (comp (R := fun _ => Ball) fair (B.run a))
      (((named D a).subst fun q => .query q fun y => .pure y.1).bind fun o => .query o.1 fun _ => .pure o)) :
    stmsisOne uniformBall ζ D = (SelfTargetMSIS.advantage B).toReal := by
  rw [selfTarget_eq, stmsis_ball, hP]
  simp only [selfTarget, dice_toDice]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind _) (funext fun a => congrArg (PMF.map _) (hB a _ _ _).symm))

section
variable {Z : Type} {V : Z → Type} [∀ q, Fintype (Two (fun _ : Bytes => Out) V q)] [∀ q, Nonempty (Two (fun _ : Bytes => Out) V q)]
  [∀ t : (hs (Two (fun _ : Bytes => Out) V)).Domain, SampleableType ((hs (Two (fun _ : Bytes => Out) V)).Range t)] (full : Bool) (L qh qs : ℕ)

noncomputable abbrev ν (z : Z) : PMF (V z) := PMF.uniformOfFintype (Two (fun _ : Bytes => Out) V (.inr z))

omit [∀ t : (hs (Two (fun _ : Bytes => Out) V)).Domain, SampleableType ((hs (Two (fun _ : Bytes => Out) V)).Range t)] in
/-- ML-DSA-65 on ideal draws is a scheme of VCVio over fair dice and the oracles. -/
theorem mldsa_exists : ∃ X : SignatureAlg (OracleComp (unifSpec + hs (Two (fun _ : Bytes => Out) V))) _ _ _ _,
    (VCVio.scheme fair X).Same (mldsa ν full L) := by
  obtain ⟨⟨a, ha⟩, hb, hc⟩ := mldsa_rolls (V := V) ν full L
  choose b hb using hb; choose c hc using hc
  have e {α} (d : Dice _ (Two (fun _ : Bytes => Out) V) α) : comp fair (ofDice d) = dice d := by rw [← dice_toDice, toDice_ofDice]
  exact ⟨⟨ofDice a, fun pk sk m => ofDice (b pk sk m), fun pk m s => ofDice (c pk m s)⟩,
    (e a ▸ ha :), fun _ _ _ => (e _ ▸ hb _ _ _ :), fun _ _ _ => (e _ ▸ hc _ _ _ :)⟩

/-- The note's bound holds for VCVio's advantage under VCVio's random oracle. -/
theorem mldsa_bound {X} (hX : (VCVio.scheme fair X).Same (mldsa (V := V) ν full L)) (A : X.unforgeableAdv)
    (h : ∀ k, (A.main k).IsQueryBoundP (· matches .inr _) qs ∧ (A.main k).IsQueryBoundP (· matches .inl (.inr (.inl _))) qh) :
    let F := fun k => dice (forger (A.main k))
    (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤
      lweTerm ν full L F + targetTerm ν full L F + stockLoss L qh qs + oracleLoss (qh + (L + 2) * qs + 3) := by
  intro F
  have : Sylvanite.unif _ = oracles (V := V) ν := funext fun x => by cases x; exacts [by simp only [oracles]; congr!, rfl]
  rw [euf_rom hX, this]
  refine (Games.N000001.mldsa_bound ν full L qh qs F (fun k => (dice_cost ..).1 ((atMost_iff _ _ (by simp) ?_ (by simp) ..).1 (h k).2)) fun k => ?_).1
  · rintro (_ | _) <;> simp
  · exact cost_le (by rintro (_ | _) <;> simp [signs]) ((dice_cost ..).1 ((atMost_iff Sum.isRight _ (by simp) (by simp) (by simp) ..).1 (h k).1))

/-- The same for SUF-CMA, with a term for MSIS. -/
theorem mldsa_strong {X} (hX : (VCVio.scheme fair X).Same (mldsa (V := V) ν full L)) (A : X.strongUnforgeableAdv)
    (h : ∀ k, (A.main k).IsQueryBoundP (· matches .inr _) qs ∧ (A.main k).IsQueryBoundP (· matches .inl (.inr (.inl _))) qh) :
    let F := fun k => dice (forger (A.main k))
    (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤
      lweTerm ν full L F + targetTerm ν full L F + stockLoss L qh qs + oracleLoss (qh + (L + 2) * qs + 3) + sisTerm ν full L F := by
  intro F
  have : Sylvanite.unif _ = oracles (V := V) ν := funext fun x => by cases x; exacts [by simp only [oracles]; congr!, rfl]
  rw [suf_rom hX, this]
  refine (Games.N000001.mldsa_bound ν full L qh qs F (fun k => (dice_cost ..).1 ((atMost_iff _ _ (by simp) ?_ (by simp) ..).1 (h k).2)) fun k => ?_).2
  · rintro (_ | _) <;> simp
  · exact cost_le (by rintro (_ | _) <;> simp [signs]) ((dice_cost ..).1 ((atMost_iff Sum.isRight _ (by simp) (by simp) (by simp) ..).1 (h k).1))
end

end Games.VCVio.N000001
