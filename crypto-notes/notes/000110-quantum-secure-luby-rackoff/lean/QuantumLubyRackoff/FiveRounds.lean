import QuantumLubyRackoff.Statements
import QuantumLubyRackoff.Method
import QuantumLubyRackoff.FiveRounds.BadPart
import QuantumLubyRackoff.FiveRounds.Constants
import QuantumLubyRackoff.FiveRounds.LastCell
import QuantumLubyRackoff.FiveRounds.Network
import QuantumLubyRackoff.FiveRounds.NewEntry
import Shared.Quantum.Permutation.Kim

/-! # Five rounds against queries in both directions (Section 11)

Once the outer functions are fixed, a plaintext (ℓ, r) and its ciphertext (u, d) determine every word in (1.1) except the
middle word b. The map Ψ replaces each ideal entry by f₂(a) = r + b, f₃(b) = a + c and f₄(c) = b + d, in uniform superposition
over b. Each term of the result is a *triple* of databases, one for each of these three functions.

The middle entry points to its partners, because its output is the XOR of their inputs. The attacker can make it point to a
wrong pair as well. We allow such false links, and only exclude a *rematching*, in which the whole database fits together in a
second way. An ideal database is *good* if it has no rematching, no word a or c occurs twice, and the graph with an edge (r, d)
for each entry is a forest. The attacker can arrange a false link only at an edge with neighbors at both ends, so at a leaf it
has to hope for an accident.

The proof applies `Method.lean` to Ψ on the good databases, in four steps.

1. A good database can be read back from any of its triples, so Ψ is an isometry on the good databases (`normSq_Ψ_good`).
2. A new entry is unlikely to make a good database bad, because a rematching of a forest needs an accident at its leaves
   (`Universal.ex_risk_le`). So the bad part of the ideal state stays small (`bad_databases`, `small_loss`).
3. Ψ nearly intertwines the decompressions of the two worlds (`new_entry`, `old_entry`), and after decompression both worlds
   read the same answer (`keepsAnswers`). So Ψ nearly commutes with a query (`small_error`).
4. The errors of the queries add up to the stated bound (`errors_le_bound`).

This is the paper's proof, with small changes. Some lemmas assume from the start that there are few entries (`Few`), so that
their constants are numbers. And of the extended queries of Section 10.1 we allow only those that Corollary 13.3 needs. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Matrix Finset Shared.Quantum

namespace Five
variable {G X Y : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G] {keys : Law (Key G)} {s : Bool}
  {x : G × G} {t : ℕ} {ψ : Ket (Finset (Entry G))}
local notation "N" => Fintype.card G

omit [Module (ZMod 2) G] in
/-- Kim's embedding (Lemma 8.4), for a permutation of the N² blocks. -/
theorem Few.exists_embedding (few : Few G t) {δ : ℝ} (hδ : 2 / √(N * N) ≤ δ) : ∃ W : (ideal G).Embedding, W.Close t δ := by
  obtain ⟨W, close, -⟩ := IdealOracle.exists_permutation_embedding (G × G)
  have room : (4 * t : ℝ) ≤ N := by
    linarith [(div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 few.linear, t.cast_nonneg (α := ℝ)]
  have room : 4 * t ≤ N * N := le_trans (mod_cast room) (Nat.le_mul_self N)
  rw [Fintype.card_prod, Nat.cast_mul] at close
  exact ⟨W, fun z ψ degree => (close t room z ψ degree).trans (mul_le_mul_of_nonneg_right hδ (norm₂_nonneg ψ))⟩

/-- Inequality (11.8): on average over the outer functions, Ψ nearly intertwines the two decompressions. -/
theorem one_query (universal : Universal keys) (few : Few G t) (h : IdealState (ideal G) (s, x) t ψ) :
    (rms keys fun k =>
      decompress k s x *ᵥ Ψ k *ᵥ proj (Good k) *ᵥ ψ - Ψ k *ᵥ proj (Good k) *ᵥ (ideal G).compress (s, x) *ᵥ ψ) ≤
      (3.75 * √(t / N) + 2.83 * √(1 / N)) * ‖ψ‖₂ := by
  have new := new_entry universal few (absent_of_ideal h)
  have old := old_entry universal (present_of_ideal h)
  refine (rms_le_add fun k => ?_).trans ((add_le_add new old).trans
    (combine_errors (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm₂_nonneg _) ?_))
  · refine le_of_eq_of_le (congrArg _ ?_) (norm₂_add_le _ _)
    rw [sub_add_sub_comm, compress_ideal h]
    simp only [← mulVec_add, (add_comm _ _).trans (proj_mulVec_add_not _ ψ)]
  · rw [norm₂_sq, norm₂_sq, norm₂_sq, ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq, add_comm, outcomeProb_add_not]

/-- Equation (11.3): the network reads from Ψ|I⟩ the answers that `I` records. -/
theorem keepsAnswers (k : Key G) (pre : X → Bool × G × G) (post : X → G × G → Y) :
    KeepsAnswers ((databases (ideal G)).wrap pre post) (((innerOracle G).wrap (enter k) (leave k)).wrap pre post)
      (Ψ k * proj (Good k)) where
  empty := by
    refine Eq.trans ?_ (spread_mulVec_ket (triples_empty (k := k)))
    simp [proj, good_empty, Ψ]
  lookup D I ne z _ found := by
    obtain ⟨y, recorded, rfl⟩ := Option.map_eq_some_iff.1 found
    rw [proj, mul_diagonal] at ne
    obtain ⟨b, triple⟩ := mem_triples.1 (mem_of_spread_ne_zero (left_ne_zero_of_mul ne))
    have inner := triple.lookup (IdealOracle.entry_mem_of_lookup (z := ((pre z).1, (pre z).2)) recorded) (pre z).1
    simp only [word, half, pick_entry, pick_not_entry] at inner
    simp [innerOracle, enter, inner, leave, mix_mix k _ y.1 y.2]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {W : (ideal G).Embedding} {q : ℕ} {δ : ℝ}

/-- The translation Γ = Ψ Π_good W, from the state of the ideal permutation to triples. -/
def Γ (W : (ideal G).Embedding) (pre : X → Bool × G × G) (post : X → G × G → Y) (k : Key G) :=
  ((embed W).wrap pre post).followedBy (Ψ k * proj (Good k)) (keepsAnswers k pre post)

/-- Step 1 of Proposition 11.8: Γ nearly commutes with a query. -/
theorem small_error (universal : Universal keys) (few : Few G q) (hW : (embed W).IsEmbedding q δ) (pre : X → Bool × G × G)
    (post : X → G × G → Y) : ErrorAtMost keys (Γ W pre post) q fun t => 3.75 * √(t / N) + 2.83 * √(1 / N) + δ :=
  .of_intertwines (hW.wrap pre post) opNorm_Ψ_good_le (fun _ => by positivity) fun t le x ψ degree => by
    simp only [← mulVec_mulVec]
    exact one_query universal (few.mono le) (degree.of_wrap.ideal W (pre x))

/-- Step 2 of Proposition 11.8: Γ loses only the bad part of the ideal state, which is small. -/
theorem small_loss {A : Attacker X Y} (universal : Universal keys) (few : Few G q) (hW : (embed W).IsEmbedding q δ)
    (pre : X → Bool × G × G) (post : X → G × G → Y) :
    1 - totalError (fun t => 2.47 * √(t / N) + δ) q ^ 2 ≤ (rms keys fun k =>
      onMemory (Γ W pre post k).map *ᵥ purified A (fun π x => post x ((ideal G).answer π (pre x))) q) ^ 2 := by
  have reachable := reachable_purified A (fun π x => post x ((ideal G).answer π (pre x))) q
  generalize purified A (fun π x => post x ((ideal G).answer π (pre x))) q = ζ at reachable ⊢
  have bad := bad_part_le (keys := keys) (Bad := (¬Good · ·)) (η := fun t => 2.47 * √(t / N)) (hW.wrap pre post)
    (fun _ bad => bad good_empty) (fun _ => by positivity)
    (fun t le x ψ degree => bad_databases universal (few.mono le) (degree.of_wrap.ideal W (pre x))) reachable le_rfl
  refine (sub_le_sub reachable.isState.normSq_eq.ge (pow_le_pow_left₀ (rms_nonneg _ _) bad 2)).trans_eq ?_
  rw [rms_sq, rms_sq, ← keys.ex_const (normSq ζ), ← Law.ex_sub]
  refine keys.ex_congr fun k => ?_
  rw [normSq_eq_sum_fst, normSq_eq_sum_fst, normSq_eq_sum_fst, ← sum_sub_distrib]
  simp only [Γ, Translation.followedBy, Translation.wrap, atQuery_mulVec, ← mulVec_mulVec, normSq_Ψ_good,
    hW.isIsometry.normSq_mulVec]

/-- **Theorem 1.2**, with two additions. The outer functions may be revealed after the last query (Remark 11.9). And a query
`x` may ask for any function `post x` of the cipher's value at any point `pre x`, which is what Corollary 13.3 needs from the
paper's extended queries. -/
theorem advantageGivenKey_le (universal : Universal keys) (pre : X → Bool × G × G) (post : X → G × G → Y) (A : Attacker X Y)
    {E} (effect : ∀ k, IsEffect (E k)) :
    advantageGivenKey A E keys (fun k => law fun f x => post x (bothWays (cipher k f) (pre x)))
      (law fun π x => post x (bothWays π (pre x))) ≤ 6 * (√(A.queries ^ 3) + A.queries) / √N := by
  -- We may assume that there is a query and that the bound is below 1.
  by_cases none : A.queries = 0
  · exact (advantageGivenKey_of_no_queries none ..).trans_le (by positivity)
  rcases le_or_gt 1 (6 * (√(A.queries ^ 3) + A.queries) / √N) with vacuous | small
  · exact (advantageGivenKey_le_one A effect ..).trans vacuous
  obtain ⟨linear, cubic, negligible⟩ := small_of_bound_lt_one (Nat.cast_pos.2 Fintype.card_pos) none small
  have few : Few G A.queries := ⟨linear, cubic⟩
  -- Kim's embedding writes the ideal world in terms of databases, and compression does so exactly for the real world.
  obtain ⟨W, close⟩ := few.exists_embedding negligible
  have idealWorld := isEmbedding_embed close (by positivity)
  have realWorld (k : Key G) := ((innerEmbedding_exact G A.queries).wrap (enter k) (leave k)).wrap pre post
  -- Γ compares the two worlds.
  have bound := advantage_le_of_small_loss realWorld (small_error universal few idealWorld pre post)
    (fun k => opNorm_mul_le_one (opNorm_Ψ_good_le k) (opNorm_le_one_of_isometry W.isIsometry))
    (small_loss universal few idealWorld pre post) effect
  rw [mul_zero, zero_add] at bound
  simp only [bothWays_cipher]
  exact bound.trans (errors_le_bound N A.queries)

/-- The same for an attacker who does not see the outer functions. -/
theorem advantage_le {f₁ f₅ : Law (G → G)} (h₁ : XorUniversal f₁) (h₅ : XorUniversal f₅) (pre : X → Bool × G × G)
    (post : X → G × G → Y) (A : Attacker X Y) :
    advantage A ((network ![f₁, random, random, random, f₅]).map fun π x => post x (bothWays π (pre x)))
      (law fun π x => post x (bothWays π (pre x))) ≤ 6 * (√(A.queries ^ 3) + A.queries) / √N := by
  obtain ⟨E, effect, same⟩ := exists_effect (K := Key G) A
  rw [network_eq]
  exact (same _ _ _).trans_le (advantageGivenKey_le (universal_prod h₁ h₅) pre post A fun _ => effect)

end Five

theorem five_rounds : FiveRounds := fun n _ _ h₁ h₅ A =>
  (Five.advantage_le h₁ h₅ id (fun _ => id) A).trans_eq (by rw [card_word, fiveRoundBound])

theorem five_rounds_given_outer_rounds : FiveRoundsGivenOuterRounds := fun n _ _ h₁ h₅ A _ effect => by
  have bound := Five.advantageGivenKey_le (Five.universal_prod h₁ h₅) id (fun _ => id) A effect
  rw [card_word] at bound
  simp only [Five.network_eq]
  exact bound

/-- For fixed π₁ and π₂, a query to π₂ ∘ π ∘ π₁ is one query to π, and if π is uniform then so is π₂ ∘ π ∘ π₁. -/
theorem five_rounds_surrounded : FiveRoundsSurrounded := fun n f₁ f₅ h₁ h₅ outer A => by
  refine outer.abs_ex_sub_const_le fun (π₁, π₂) => ?_
  let pre (z : Bool × Block n) := (z.1, if z.1 then π₂.symm z.2 else π₁ z.2)
  let post (z : Bool × Block n) (y : Block n) := if z.1 then π₁.symm y else π₂ y
  have query : (fun π z => post z (bothWays π (pre z))) = fun π => bothWays (π₂ * π * π₁) := by
    funext π ⟨s, x⟩
    cases s <;> rfl
  have uniform : (law fun π => bothWays (π₂ * π * π₁)) = law bothWays :=
    law_equiv ((Equiv.mulLeft π₂).trans (Equiv.mulRight π₁)) bothWays
  have bound := Five.advantage_le h₁ h₅ pre post A
  rw [query, uniform, card_word] at bound
  exact bound

end QuantumLubyRackoff
