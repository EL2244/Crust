import QuantumLubyRackoff.Statements
import QuantumLubyRackoff.TwoRounds.Worlds
import QuantumLubyRackoff.Method
import QuantumLubyRackoff.TwoRounds.PublicQuery
import QuantumLubyRackoff.TwoRounds.CipherQuery
import QuantumLubyRackoff.TwoRounds.Constants
import Shared.Quantum.Permutation.Families

/-! # Two Even–Mansour rounds (Theorem 1.1)

An encryption leaves two entries that are joined by a hidden word, and a query to a public permutation leaves a lone entry.
So anyone with the key can read the attacker's queries from the real database (`Graph`), and the map Ψ that replaces each
ideal encryption by such a pair is a contraction (`Map`). It nearly commutes with a query unless the query meets an old
entry (`PublicQuery`, `CipherQuery`). That is rare, because the ideal state does not depend on the key (`Key`). -/

namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum

namespace EvenMansour
variable {G : Type} [Fintype G] [DecidableEq G] {p : Endpoint G} {t : ℕ} {h : Ket (Graph G)}

local notation "N" => Fintype.card G

/-- For a fixed key, Ψ nearly intertwines the two decompressions, except where the query meets an entry. -/
theorem one_query_fixed_key (ideal : IdealState (triangle G) p t h) (small : 4 * t ≤ N) :
    normSq (decompress p *ᵥ Ψ G *ᵥ h - Ψ G *ᵥ (triangle G).compress p *ᵥ h) ≤
      4 * meeting p h + 120 * (t / N * normSq h) := by
  obtain ⟨_ | s, d, x⟩ := p
  · rw [decompress, ← mulVec_mulVec]
    exact cipher_query ideal small
  · have : 0 ≤ meeting (some s, d, x) h := outcomeProb_nonneg _ _
    have : 0 ≤ t / N * normSq h := mul_nonneg (by positivity) (normSq_nonneg h)
    exact (public_query ideal small).trans (by linarith)

variable [AddCommGroup G] [Module (ZMod 2) G] {keys : Law (Fin 3 → G)} (uniform : ∀ i, keys.map (· i) = unif G)
include uniform

/-- **Lemma 9.1.** On average over the key, the error is O(√(t / N)). -/
theorem one_query (ideal : IdealState (triangle G) p t h) (small : 4 * t ≤ N) :
    (rms keys fun k => decompress (masked k p) *ᵥ (Ψ G * rename k) *ᵥ h - (Ψ G * rename k) *ᵥ (triangle G).compress p *ᵥ h) ≤
      √(124 * (t / N)) * ‖h‖₂ := by
  simp only [← mulVec_mulVec, rename_compress]
  refine rms_le_sqrt_mul ((keys.ex_mono fun k => one_query_fixed_key (ideal_rename k ideal) small).trans ?_)
  simp only [(isUnitary_rename _).normSq_mulVec, Law.ex_add, Law.ex_const_mul, Law.ex_const]
  linarith [meeting_is_rare uniform ideal.card_le p]

/-- So the translation Ψ W of the ideal world nearly commutes with a query. -/
theorem error_translation {W : (triangle G).Embedding} {q : ℕ} {δ : ℝ} (close : W.Close q δ) (nonneg : 0 ≤ δ)
    (small : 4 * q ≤ N) : ErrorAtMost keys (translation · W) q fun t => √(124 * (t / N)) + δ := by
  unfold translation
  refine .of_intertwines ((isEmbedding_embed close nonneg).wrap orient fun _ y => y) (opNorm_Ψ_rename_le ·)
    (fun _ => Real.sqrt_nonneg _) fun t le z ψ degree => ?_
  have degree : DegreeLE (triangle G).answer t ψ := .of_wrap (pre := orient) (post := fun _ y => y) degree
  dsimp only [DatabaseOracle.wrap, Translation.wrap, realOracle, databases, embed]
  exact one_query uniform (degree.ideal W (orient z)) (by omega)

/-- The hybrid argument (Section 9.3). The terms with 2 / √N are the errors of Kim's embedding in the two worlds. -/
theorem all_queries (A : Attacker (Point 2 G) G) {M} (effect : ∀ k, IsEffect (M k)) (small : 4 * (2 * A.queries + 1) ≤ N) :
    advantageGivenKey A M keys evenMansourReal evenMansourIdeal ≤
      2 * (2 * A.queries * (3 * (2 / √N)) + totalError (fun t => √(124 * (t / N)) + 2 / √N) A.queries) := by
  obtain ⟨W, close, -⟩ := IdealOracle.exists_family_embedding (Option Bool) G
  have real (k : Fin 3 → G) :=
    (isEmbedding_embedReal (close _ small) (by positivity)).wrap (fun z => masked k (orient z)) (unmask k)
  have error := error_translation uniform (close A.queries (by omega)) (by positivity) (by omega)
  simpa only [law_real, law_ideal] using advantage_le_of_contraction real error (opNorm_translation_le · W) effect

/-- **Theorem 1.1**, with the constant 80. -/
theorem advantage_le (A : Attacker (Point 2 G) G) {M} (effect : ∀ k, IsEffect (M k)) :
    advantageGivenKey A M keys evenMansourReal evenMansourIdeal ≤ 80 * √(A.queries ^ 3 / N) := by
  rcases Nat.eq_zero_or_pos A.queries with zero | pos
  · rw [advantageGivenKey_of_no_queries zero]
    positivity
  rcases le_or_gt (4 * (2 * A.queries + 1)) N with few | many
  · exact (all_queries uniform A effect few).trans (errors_le pos)
  · exact (advantageGivenKey_le_one A effect _ _ _).trans (one_le_bound pos Fintype.card_pos many)

end EvenMansour

set_option synthInstance.maxSize 256

theorem two_rounds_given_key : TwoRoundsGivenKey :=
  ⟨80, fun n _ uniform A _ effect => card_word n ▸ EvenMansour.advantage_le uniform A effect⟩

theorem two_rounds : TwoRounds := two_rounds_given_key.imp fun _ bound n keys uniform A => by
  obtain ⟨M, effect, same⟩ := exists_effect (K := Fin 3 → Word n) A
  exact (same keys _ _).trans_le (bound n keys uniform A _ fun _ => effect)

end QuantumLubyRackoff
