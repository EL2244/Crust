import Games.N000006.Assumptions
import Games.VCVio.Keyed
/-! Note 000006 in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite Faest Faest.Ctx References.Oracle Games.N000006
namespace Games.VCVio.N000006
variable (C : Ctx) (det : Bool)

/-- The hash functions as one oracle. -/
abbrev Hash := hs fun _ : Query => C.Ans
abbrev Alg := SignatureAlg (OracleComp (unifSpec + Hash C)) Bits (PK C.P) C.Key (Option Bits)
/-- VCVio's random oracle, in its runtime for oracles with a state. -/
noncomputable abbrev model := stateful (Hash C).randomOracle ∅

/-- FAEST on bit strings. The signer can fail, which is the signature `none`. -/
def faestAlg : Alg C where
  keygen := ofDice ((C.keyGen (S := C.O)).bind fun k => .pure (k.2, k.1))
  sign pk k m := ofDice (C.signBits det k pk m)
  verify pk m s := ofDice (s.elim (.pure false) (C.verifyBits pk m))

/-- FAEST′, the variant that the threshold protocol signs. -/
def faestAlg' : Alg C where
  keygen := ofDice ((C.keyGen (S := C.O)).bind fun k => .pure (k.2, k.1))
  sign pk k m := ofDice ((C.pickRho (S := C.O) det).bind fun ρ => (C.sign' k pk m ρ).bind fun σ => .pure (σ.map Signature.toBits))
  verify pk m s := ofDice (s.elim (.pure false) (C.verifyBits' pk m))

theorem same : (scheme fair (faestAlg C det)).Same (Games.N000006.scheme C det) :=
  ⟨by simp only [scheme, faestAlg, comp_ofDice, dice_bind]; exact .refl _, fun _ _ _ => by simp only [scheme, faestAlg, comp_ofDice]; exact .refl _,
    fun _ _ s => by simp only [scheme, faestAlg, comp_ofDice]; cases s <;> exact .refl _⟩

theorem same' : (scheme fair (faestAlg' C det)).Same (scheme' C det) :=
  ⟨by simp only [scheme, faestAlg', comp_ofDice, dice_bind]; exact .refl _, fun _ _ _ => by simp only [scheme, faestAlg', comp_ofDice]; exact .refl _,
    fun _ _ s => by simp only [scheme, faestAlg', comp_ofDice]; cases s <;> exact .refl _⟩

/-- At most `q t` queries to the hash with tag `t` and `qs` signing queries, by VCVio's bound. -/
def Bound {X : Alg C} (A : X.unforgeableAdv) (q : Tag → ℕ) (qs : ℕ) : Prop := ∀ pk,
  (∀ t, (A.main pk).IsQueryBoundP (fun x => x.elim (·.elim (fun _ => false) fun x : Query => x.tag = t) fun _ => false) (q t)) ∧
    (A.main pk).IsQueryBoundP (· matches .inr _) qs

theorem bound_iff {X : Alg C} (A : X.unforgeableAdv) (q qs) : Bound C A q qs ↔
    ∀ pk, (∀ t, (dice (forger (A.main pk))).Cost (tagged t) (q t)) ∧ (dice (forger (A.main pk))).Cost signs qs := by
  refine forall_congr' fun pk => and_congr (forall_congr' fun t => ?_) ?_
  · rw [atMost_iff (Sum.elim (fun x : Query => x.tag = t) fun _ => false) _ (by simp) (by simp) (by simp), dice_cost]
    congr!; rename_i x; cases x <;> simp [tagged]; split <;> simp [*]
  · rw [atMost_iff Sum.isRight _ (by simp) (by simp) (by simp), dice_cost]
    congr!; rename_i x; cases x <;> rfl

/-- VCVio's advantage against FAEST is `advEUFWire`, with the same budgets. -/
theorem euf (A : (faestAlg C det).unforgeableAdv) (q qs) : let B := back C fun pk => forger (A.main pk)
    (A.advantage (model C)).toReal = C.advEUFWire det B ∧ (Bound C A q qs ↔ C.WBounded B q qs) :=
  ⟨by rw [euf_rom (same C det), Games.N000006.euf_eq], (bound_iff C A q qs).trans (bounded_iff C _ q qs).symm⟩

/-- For strong forgery it is `advSUFWire`. -/
theorem suf (A : (faestAlg C det).strongUnforgeableAdv) (q qs) : let B := back C fun pk => forger (A.main pk)
    (A.advantage (model C)).toReal = C.advSUFWire det B ∧ (Bound C A.toUnforgeableAdv q qs ↔ C.WBounded B q qs) :=
  ⟨by rw [suf_rom (same C det), Games.N000006.suf_eq], (euf C det A.toUnforgeableAdv q qs).2⟩

/-- Every forger of the note arises in this way. -/
theorem onto (B : C.WForger) : (∃ A : (faestAlg C det).unforgeableAdv, (back C fun pk => forger (A.main pk)) = B) ∧
    ∃ A : (faestAlg C det).strongUnforgeableAdv, (back C fun pk => forger (A.main pk)) = B := by
  constructor <;> exact ⟨⟨fun pk => ofForger (forth C B pk)⟩, by simp only [forger_ofForger]; exact back_forth C B⟩

/-- The note's bound for VCVio's advantage against FAEST. -/
theorem faest_bound (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK) (A : (faestAlg (faest s T b) det).unforgeableAdv)
    (q qs) (hA : Bound _ A q qs) (η : ℚ) (hη : 0 ≤ η) : let C := faest s T b
    (A.advantage (model C)).toReal ≤ C.eufBoundCapped (C.adapt det (back C fun pk => forger (A.main pk))) q qs η := by
  intro C; rw [euf_rom (same C det)]
  exact (faest_bounds det s T b hT _ q qs ((bound_iff _ A q qs).1 hA) η hη).1

/-- The same for strong forgery. -/
theorem faest_strong (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK)
    (A : (faestAlg (faest s T b) det).strongUnforgeableAdv) (q qs) (hA : Bound _ A.toUnforgeableAdv q qs) (η : ℚ) (hη : 0 ≤ η) :
    let C := faest s T b
    (A.advantage (model C)).toReal ≤ C.sufBoundCapped (C.adapt det (back C fun pk => forger (A.main pk))) q qs η := by
  intro C; rw [suf_rom (same C det)]
  exact (faest_bounds det s T b hT _ q qs ((bound_iff _ _ q qs).1 hA) η hη).2.2.1

/-- VCVio's advantage against FAEST′ is a chance of winning the game with presignatures and the threshold game. -/
theorem potluck (G : Group) (A : (faestAlg' G.C det).unforgeableAdv) (q qs) (hA : Bound _ A q qs) :
    let B : DiceForger G.C := fun pk => forger (A.main pk)
    (A.advantage (model G.C)).toReal = probROM (G.C.preGame false (toPre G.C det B)) ∧
    (A.advantage (model G.C)).toReal = probROM (G.game false (toGroup det G B)) ∧ G.Bounded (toGroup det G B) ⟨q, 0, qs, 0, 0, 0⟩ := by
  intro B; rw [euf_rom (same' G.C det)]
  have h := group_eq det G B q qs ((bound_iff _ A q qs).1 hA)
  exact ⟨by rw [Games.N000006.probROM_eq, pre_eq]; rfl, h.1.symm, h.2⟩

theorem all_ofCoins {α} {P : α → Prop} {p : Prog Sig.empty α} (h : p.All P) {a} (ha : a ∈ support (ofCoins p)) : P a := by
  induction p with
  | pure b => exact (show a = b by simpa [ofCoins] using ha) ▸ h
  | query q => exact nomatch q
  | unif n k ih =>
    obtain ⟨i, -, hi⟩ := (mem_support_bind_iff (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) (fun i => ofCoins (k i)) a).1 ha
    exact ih i (h i) hi

/-- The relation between public keys and valid keys, with key generation as its generator. -/
def keys : GenerableRelation (PK C.P) C.Key C.validKey := ⟨Prod.swap <$> ofCoins C.keyGen, fun pk k h => by
  rw [support_map] at h
  obtain ⟨p, hp, e⟩ := h
  cases e; exact all_ofCoins keyGen_valid hp⟩

/-- `advOW` is VCVio's experiment for this relation. -/
theorem ow (I : PK C.P → Prog Sig.empty C.Key) : (C.advOW I : ℝ) = (𝒟[hardRelationExp (keys C) fun pk => ofCoins (I pk)] {true}).toReal := by
  rw [N000008.advOW_eq, evalDist_apply_singleton, pr_law, hardRelation_eq, keys, law_map]; simp only [law_ofCoins]; rfl

/-- `prpReal` is VCVio's real experiment for the cipher as a PRF. -/
theorem prp (B : Prog PrpSig Bool) :
    (C.prpReal B : ℝ) = (𝒟[PRFScheme.prfRealExp ⟨anyOf C.Key, C.E⟩ (ofDice B)] {true}).toReal := by
  rw [N000008.prpReal_eq, evalDist_apply_singleton, pr_law, prfReal_eq, law_uniform]; erw [toDice_ofDice]

/-- For a fixed hash function, `collisionGame` is VCVio's experiment for `H₂⁰`. -/
theorem cr (H : Query → C.Ans) (B : Prog C.O (Bits × Bits)) : (probWith H (C.collisionGame B) : ℝ) =
    (CollisionResistance.crAdvantage (fun x => (H ⟨.H20, x⟩).setWidth (2 * C.P.lam))
      (ofCoins (B.lift (S := C.O) fun q => .pure (H q)))).toReal := by
  unfold CollisionResistance.crAdvantage
  rw [Games.N000006.collision_eq, evalDist_apply_singleton, pr_law]
  erw [Games.VCVio.collision_eq, law_ofCoins, ← law_fixed (S := C.O) H B]; congr

end Games.VCVio.N000006
