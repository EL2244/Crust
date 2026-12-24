import ShallowCiphers.Imported.Formulas
import BlockCiphers.AnyShallowCipher

/-! # The two learners

Lemmas 8.9 and 8.10 are proved in `BlockCiphers.AnyShallowCipher`, for exponents that are fractions. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter
open BlockCiphers.AnyShallowCipher (HardToLearn evaluate)

variable {σ σ' : ℝ}

private theorem hardToLearn_of_learningIsHard {g h : ℕ} (hard : LearningIsHard σ) (h_pos : 0 < h) (le : (g : ℝ) / h ≤ σ) :
    HardToLearn g h := by
  obtain ⟨c, hard⟩ := hard
  refine ⟨c, eventually_atTop.1 ?_⟩
  filter_upwards [hard, eventually_ge_atTop 1] with v ⟨p, short, F, shallow, hard⟩ pos
  obtain ⟨φ, depth, computes⟩ := hasDepth_iff_formula.1 <|
    shallow.comp_proj (f := fun z : Fin v ⊕ Fin p → F2 => (fun i => z (.inl i), fun i => z (.inr i))) (by fun_prop)
  obtain rfl : F = fun z => evaluate φ z.1 z.2 := funext fun z => computes (Sum.elim z.1 z.2)
  refine ⟨p, short, φ, depth, fun k small ⟨A, size, learns⟩ => hard ?_⟩
  have learner := ((Bridges.hasCircuit_unit_iff fun y => A y ()).1 size).comp_proj
    (f := fun z : Table p × Str p => Sum.elim (fun j => z.1 (ThreeXors.bits p)[j]) z.2)
    (.sumElim (.pi fun _ => (IsProj.apply _).comp IsProj.id.fst) IsProj.id.snd)
  have fits : 2 ^ k ≤ expSize σ v :=
    (Nat.pow_le_pow_right two_pos ((le_floor_rpow_iff h_pos).2 small)).trans (expSize_mono pos le)
  exact ⟨_, learner.mono fits, fun key =>
    (((Bridges.describes_bits p).prob_le_iff _ _).1 (learns key)).trans_eq (by push_cast; rfl)⟩

/-- **Lemma 8.9.** A natural property would give a learner. -/
theorem LearningIsHard.not_natural (hard : LearningIsHard σ) (pos : 0 < σ) : ¬NaturalPropertiesExist := fun natural =>
  let ⟨_, _, g_pos, h_pos, _, below⟩ := exists_fraction_between le_rfl pos
  BlockCiphers.AnyShallowCipher.no_natural_properties g_pos (hardToLearn_of_learningIsHard hard h_pos below.le)
    natural.existAgainstNC1

/-- **Lemma 8.10.** So would a circuit that decides whether a short witness exists. -/
theorem LearningIsHard.shortWitnesses (hard : LearningIsHard σ) (nonneg : 0 ≤ σ') (lt : σ' < σ) :
    ShortWitnessesAreHard σ' := by
  obtain ⟨g', h', g'_pos, h'_pos, above, between⟩ := exists_fraction_between nonneg lt
  obtain ⟨g, h, -, h_pos, smaller, below⟩ := exists_fraction_between (nonneg.trans above.le) between
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 h'_pos) (Nat.cast_pos.2 h_pos)] at smaller
  obtain ⟨c, witnesses⟩ := shortWitnessesAreHard_of_fraction h'_pos <|
    BlockCiphers.AnyShallowCipher.short_witnesses_are_hard h_pos h'_pos g'_pos (by exact_mod_cast smaller)
      (hardToLearn_of_learningIsHard hard h_pos below.le)
  refine ⟨c, ?_⟩
  filter_upwards [witnesses, eventually_ge_atTop 1] with v ⟨p, short, Ver, shallow, hard⟩ pos
  exact ⟨p, short, Ver, shallow, fun easy => hard (easy.mono (expSize_mono pos above.le))⟩

end ShallowCiphers
