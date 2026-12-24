import Games.Layer.Rolls
import Games.VCVio.Dice
/-! A scheme of the layer whose algorithms roll dice is a scheme of VCVio. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {Q M PK SK S : Type} {R : Q → Type}

theorem exists_alg {Y : Scheme Q R M PK SK S} (h : Y.Rolls) :
    ∃ X : SignatureAlg (OracleComp (unifSpec + hs R)) M PK SK S, (scheme fair X).Same Y := by
  obtain ⟨⟨a, ha⟩, hb, hc⟩ := h
  choose b hb using hb; choose c hc using hc
  have e {α} (d : Dice Q R α) : comp fair (ofDice d) = dice d := by rw [← dice_toDice, toDice_ofDice]
  exact ⟨⟨ofDice a, fun pk sk m => ofDice (b pk sk m), fun pk m s => ofDice (c pk m s)⟩,
    (e a ▸ ha :), fun _ _ _ => (e _ ▸ hb _ _ _ :), fun _ _ _ => (e _ ▸ hc _ _ _ :)⟩

/-- At most `n` signing queries, by VCVio's bound. -/
abbrev Signs {α} (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (n : ℕ) : Prop := oa.IsQueryBoundP (·.isRight) n
/-- At most `n` queries to the oracle. -/
abbrev Hashes {α} (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (n : ℕ) : Prop := oa.IsQueryBoundP (·.elim Sum.isRight fun _ => false) n

theorem signs_iff {α} (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (n : ℕ) : Signs oa n ↔ (dice (forger oa)).Cost signs n := by
  rw [Signs, atMost_iff Sum.isRight _ (by simp) (by simp) (by simp), dice_cost]
  congr!; rename_i q; cases q <;> rfl

theorem hashes_iff {α} (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (n : ℕ) : Hashes oa n ↔ (dice (forger oa)).Cost hashes n := by
  rw [Hashes, atMost_iff Sum.isLeft _ (by simp) (by simp) (by simp), dice_cost]
  congr!; rename_i q; cases q <;> rfl

end Games.VCVio
