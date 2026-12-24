import Premises.TheftDigits
/-! Frz's hypothesis in words, and the figures for theft. -/
namespace WitnessLedger
open Par
/-- Under t seats are not held, and no entry of a held key on the input z has a mined txid: then Frz's condition on moved seats holds. -/
theorem Par.frz_words {W : Type} {P : Par W} (V : View P) (Hon) (φ : P.File) (z : P.Opening)
    (few : ∀ S : Finset ℕ, (∀ p ∈ S, p < φ.N ∧ ¬ (φ.raw p = none ∧ Hon (φ.Y p))) → S.card < φ.t)
    (no : ∀ e ∈ V.lg, Hon e.1 → (∃ j, e.2.c j = some z.cm) → ∀ x ∈ V.ch, P.tid e.2.sd ≠ P.tid x.f.sd) :
    ∀ x ∈ V.ch, ∀ j, ∀ S : Finset ℕ, (∀ p ∈ S, p < φ.N ∧ V.Moved Hon φ x.f j z p) → S.card < φ.t :=
  fun x hx j S h => few S fun p hp => ⟨(h p hp).1, fun c => (h p hp).2.elim (· c) fun ⟨_, a, b, d⟩ => no _ a c.2 ⟨j, d⟩ x hx b⟩
end WitnessLedger
namespace LoggedLedger
/-- The rows for theft with ideal oracles: tenths of bits, level and work factors. -/
theorem theft_figures : ∀ z ∈ [(1142, (1 / 2 : ℝ)), (1045, 1 / 2 ^ 20)],
    ∃ c ∈ trows, (c.bits, c.level) = z ∧ c.ch = 1 ∧ c.W 60 = 0.7071 * 2 ^ 240 ∧ c.W 62 = 0.7071 * 2 ^ 240 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨_, .head _, ?_⟩, _, .tail _ (.head _), ?_⟩ <;> norm_num [CRow.W, wf]
end LoggedLedger
#print axioms WitnessLedger.Par.frz_words
#print axioms LoggedLedger.theft_figures
