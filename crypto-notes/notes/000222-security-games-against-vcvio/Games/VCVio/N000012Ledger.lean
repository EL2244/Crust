import Games.N000012.Lazy
import Games.VCVio.Rolled
/-! In note 000012, the ledger with hash signatures, the reduction's forger is a VCVio adversary. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012 Games.N000012.Lazy PrunedLedger PrunedLedger.Forge
namespace Games.VCVio.N000012
variable {N U : ℕ} [NeZero N] (P : Params) (H : Hash ℕ) (S : PrunedLedger.Scheme ℕ) (A : (Fin U → ℕ × ℕ) → Adv U)

theorem scheme_exists : ∃ X : SignatureAlg (OracleComp (unifSpec + hs Void)) _ _ _ _, (VCVio.scheme fair X).Same (Lazy.scheme S N) :=
  exists_alg ⟨.sample (.unif _) fun _ => .pure _, fun _ _ _ => .pure _, fun _ _ _ => .pure _⟩

/-- `advEuf` is at most VCVio's advantage, for an adversary that acts as the note's forger does. -/
theorem advEuf_le {X} (hX : (VCVio.scheme fair X).Same (Lazy.scheme S N)) (i) : ∃ B : X.unforgeableAdv,
    (∀ pk, Same (dice (VCVio.forger (B.main pk))) (reduction P H S A N i pk)) ∧
      (advEuf P H S A N i : ℝ) ≤ (B.advantage (stateful (hs Void).randomOracle ∅)).toReal := by
  have det (B : Euf) : (tries B).Det := by induction B with
    | sign m k ih => exact .query _ _ ih
    | _ => exact .pure _
  choose d hd using fun pk => (Rolls.sample (.unif _) fun _ => .det (det _) : Rolls (reduction P H S A N i pk))
  refine ⟨⟨fun pk => ofForger (d pk)⟩, fun pk => by rw [forger_ofForger]; exact hd pk, ?_⟩
  rw [euf_rom hX]; simp only [forger_ofForger]
  exact (Lazy.advEuf_le P H S A i).trans_eq (congrArg (·  true |>.toReal) ((Scheme.Same.forge ⟨.refl _, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩ _ hd).rom _).symm)

end Games.VCVio.N000012
