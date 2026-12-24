import Games.N000008.Pre
import Games.N000008.Mq
import Games.N000008.Prf
import Games.VCVio.Keyed
/-! Note 000008 in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite Faest Selection References.Oracle Games.N000008
namespace Games.VCVio.N000008
variable (S : Selection.Scheme) (o : S.Others) {α : Type}

instance : ∀ t : (hs (Hashes S).R).Domain, SampleableType ((hs (Hashes S).R).Range t)
  | .inl _ | .inr _ => inferInstanceAs (SampleableType (BitVec _))

/-- A program of the note with the other functions fixed to `o`, over the hashes as one oracle. -/
def alg (p : Prog S.All α) : OracleComp (unifSpec + hs (Hashes S).R) α := ofDice (p.lift (S := S.All) (S' := Hashes S) fun
  | .other q => .pure (o q)
  | .g j x => Prog.ask (S := Hashes S) (.inl (j, x))
  | .last ι μ c => Prog.ask (S := Hashes S) (.inr (ι, μ, c)))

/-- VCVio's random oracle, in its runtime for oracles with a state. -/
noncomputable abbrev model := stateful (hs (Hashes S).R).randomOracle ∅

theorem comp_alg (p : Prog S.All α) : comp fair (alg S o p) = (dice p).subst (fix S o) := by
  rw [alg, comp_ofDice]; erw [dice_lift]; congr; funext q; cases q <;> rfl

/-- `probROM` is the probability under VCVio's random oracle. -/
theorem probROM_eq (p : Prog S.All Bool) : (S.probROM o p : ℝ) = ((model S).evalDist (alg S o p) {true}).toReal := by
  rw [runs_rom, comp_alg, Games.N000008.probROM_eq]

/-- A selection signature on strings, with the sampler of the box or of the owner. -/
def onStrings (owner : Bool := false) : SignatureAlg (OracleComp (unifSpec + hs (Hashes S).R)) Bits S.PK S.Key S.Signature where
  keygen := alg S o (S.others S.gen)
  sign pk w μ := alg S o ((S.others (S.preBy owner pk w)).bind fun p => S.fin p μ)
  verify pk μ σ := alg S o (S.check pk μ σ)

/-- Key-only forgery is VCVio's experiment without signing queries. -/
theorem nma (B : S.PK → Prog S.All (Bits × S.Signature)) : (S.probROM o (S.nmaGame B) : ℝ) =
    (SignatureAlg.eufNmaAdv.advantage (sigAlg := onStrings S o) (model S) ⟨fun pk => alg S o (B pk)⟩).toReal := by
  rw [nma_eq fair runs_rom, Games.N000008.nma_rom]
  simp only [scheme, onStrings]; erw [comp_alg, funext₃ fun _ _ _ => comp_alg S o _, funext₃ fun _ _ _ => comp_alg S o _, funext fun _ => comp_alg S o _]; rfl

/-- A program over the hashes as a program over all functions. -/
noncomputable def hashesOnly (oa : OracleComp (unifSpec + hs (Hashes S).R) α) : Prog S.All α :=
  (toDice oa).lift (S := Hashes S) fun
    | .inl (j, x) => Prog.ask (S := S.All) (.g j x)
    | .inr (ι, μ, c) => Prog.ask (S := S.All) (.last ι μ c)

/-- Every forger of VCVio arises in this way. -/
theorem alg_hashesOnly (oa : OracleComp (unifSpec + hs (Hashes S).R) α) : alg S o (hashesOnly S oa) = oa := by
  refine toDice_bijective.1 ((toDice_ofDice _).trans ?_)
  erw [hashesOnly, Prog.lift_lift]
  refine (congrArg (Prog.lift · _) (funext ?_)).trans (Games.N000006.lift_ask _)
  rintro (⟨j, x⟩ | ⟨ι, μ, c⟩) <;> rfl

/-- A forger over the hashes as a forger over all functions. -/
noncomputable def widen {b} (A : (onStrings S o b).unforgeableAdv) (pk : S.PK) : Prog (Signing S) (Bits × S.Signature) :=
  (forger (A.main pk)).lift (S := ⟨_, SumR (Hashes S).R fun _ : Bits => S.Signature⟩) fun
    | .inl (.inl (j, x)) => Prog.ask (S := Signing S) (.inl (.g j x))
    | .inl (.inr (ι, μ, c)) => Prog.ask (S := Signing S) (.inl (.last ι μ c))
    | .inr m => Prog.ask (S := Signing S) (.inr m)

/-- VCVio's advantage against the scheme is a chance of winning the game with public presignatures. -/
theorem pre {b} (A : (onStrings S o b).unforgeableAdv) : (A.advantage (model S)).toReal = S.probROM o (S.preGame (toPre S b (widen S o A))) := by
  have h {α} (p : Prog S.All α) : Same (comp fair (alg S o p)) ((dice p).subst (fix S o)) := comp_alg S o p ▸ .refl _
  rw [euf_rom (X := onStrings S o b) (Y := (Games.N000008.scheme S b).subst (fix S o)) ⟨h _, fun _ _ _ => h _, fun _ _ _ => h _⟩, pre_rom]
  simp only [widen]
  congr; funext pk
  erw [dice_lift, subst_subst]
  refine ((congrArg (Comp.subst · _) (funext ?_)).trans (subst_ask _)).symm
  rintro ((⟨j, x⟩ | ⟨ι, μ, c⟩) | m) <;> rfl

variable (G : Protocol) (o : G.S.Others)

/-- The scheme on messages that an owner of the key runs alone. -/
def ownerAlg : SignatureAlg (OracleComp (unifSpec + hs (Hashes G.S).R)) Bits G.S.PK G.S.Key G.S.Signature where
  keygen := alg G.S o (G.S.others G.S.gen)
  sign pk w m := alg G.S o (G.ownerSign pk w m)
  verify pk m σ := alg G.S o ((G.S.others (G.mu m)).bind fun μ => G.S.check pk μ σ)

theorem same : (scheme fair (ownerAlg G o)).Same ((owner G).subst (fix G.S o)) :=
  have h {α} (p : Prog G.S.All α) : Same (comp fair (alg G.S o p)) ((dice p).subst (fix G.S o)) := comp_alg G.S o p ▸ .refl _
  ⟨h _, fun _ _ _ => h _, fun _ _ _ => h _⟩

/-- VCVio's advantage against the owner is a chance of winning the threshold game. -/
theorem euf (f : Protocol.Prf G) (A : (ownerAlg G o).unforgeableAdv) :
    (A.advantage (model G.S)).toReal = G.S.probROM o (G.game f (toGameRom G fun pk => forger (A.main pk))) := by
  rw [euf_rom (same G o), game_rom]

/-- The note's bound for that advantage. -/
theorem bound (hG : G.Valid) (hc : G.corrupt.length < G.t) (f sim p) (hp : G.S.Unpredictable o sim p) (A : (ownerAlg G o).unforgeableAdv) (q qs : ℕ)
    (hA : ∀ pk, (A.main pk).IsQueryBoundP (· matches .inr _) qs ∧ (A.main pk).IsQueryBoundP (· matches .inl (.inr _)) q) :
    (A.advantage (model G.S)).toReal ≤ G.boundROM o f sim p (toGameRom G fun pk => forger (A.main pk)) ⟨q, qs, 0, 0, 0⟩ := by
  rw [euf_rom (same G o)]
  exact owner_bound G hG hc o f sim p hp _ q qs fun pk => ((budgets_iff ..).1 (by convert hA pk <;> rename_i x <;> rcases x with (_ | _) | _ <;> rfl)).symm

/-- Under one name of a key, `advPrf` is the difference of VCVio's two experiments. -/
theorem prf (name) (F : G.S.Functions) (f : Protocol.Prf G) [SampleableType G.Word] (B : PRFScheme.PRFAdversary G.MaskInput G.Word) :
    (G.advPrf F f (toPrf G name (toDice (R := fun _ => G.Word) B)) : ℝ) =
      (𝒟[PRFScheme.prfRealExp ⟨anyOf _, f.mask⟩ B] {true}).toReal - (𝒟[PRFScheme.prfIdealExp B] {true}).toReal := by
  rw [advPrf_eq, evalDist_apply_singleton, evalDist_apply_singleton, pr_law, pr_law, prfReal_eq, prfIdeal_eq, law_uniform]; rfl

/-- A uniform system with the value at a uniform point, and its solutions. -/
def systems (P : Mqom.Params) : GenerableRelation (Mqom.System P × Mqom.Point P) (Option (Mqom.Point P)) fun y x' => x'.map y.1.eval == some y.2 :=
  ⟨do let x ← ofCoins Mqom.point; let s ← ofCoins Mqom.system; pure ((s, s.eval x), some x), fun y x h => by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨_, _, _, _, e⟩ := h; cases e; simp⟩

/-- `advMqUniform` is VCVio's experiment for this relation. -/
theorem mq {P} (H : Mqom.Hashes P) (B : Mqom.System P → Mqom.Point P → Prog (Mqom.HashSig P) (Option (Mqom.Point P))) :
    (Mqom.advMqUniform H B : ℝ) = (𝒟[hardRelationExp (systems P) fun y =>
      ofCoins ((B y.1 y.2).lift (S := Mqom.HashSig P) fun q => .pure (H q.1 q.2))] {true}).toReal := by
  have e {α} (p : Prog Sig.empty α) : (liftM (ofCoins p) : PMF α) = Games.N000006.law p := law_ofCoins p
  rw [advMqUniform_eq, evalDist_apply_singleton, pr_law, hardRelation_eq, systems]
  simp only [lawOf, liftM_bind, liftM_pure, e, Games.N000006.law_fixed]
  rfl

end Games.VCVio.N000008
