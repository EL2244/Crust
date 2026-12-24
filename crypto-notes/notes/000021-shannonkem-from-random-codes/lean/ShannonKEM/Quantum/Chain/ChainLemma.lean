import ShannonKEM.Quantum.Chain.RareChanges
import ShannonKEM.Quantum.Games.ChainWork
/-!
# A value at the end of a chain

The paper's lemma "a value at the end of a path". Replacing the stream of a point `x` is noticed only
in proportion to the number of queries with that point in the game *without* the replacement. A
classical query counts with a factor of the order 1/κ, and a query in superposition with q/κ².
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Chain
open Classical Params Reprogramming
variable {L : QuantumLevel} {n : ℕ} {In : Type} {r : Resources} (seed : Seed) (x : L.params.Point)

/-- The oracles `O₁` result from `O₀ H` by replacing the stream of `x`, and by arbitrary changes on the
set `hidden`. Decapsulation depends on the stream of `x` only for ciphertexts with its tag. -/
structure Replaces (H : L.params.Hash) (O₁ : (L.queries.flagged n).Oracles)
    (O₀ : L.params.Hash → (L.queries.flagged n).Oracles) (hidden : L.queries.QuerySet) : Prop where
  hash : ∀ H', SameOff x H H' → ∀ q : Bits L.params.HashInput,
    H' q = H q → ¬ InStream seed x H q → ¬ hidden .hash q → O₀ H' .hash q = O₁ .hash q
  decaps : ∀ ct : L.params.Ciphertext, ¬ hidden .decaps ct → ∃ tag, ∀ H', SameOff x H H' →
    H' (tagInput seed x H') ≠ tag → O₀ H' .decaps ct = O₁ .decaps ct

/-- What a query reveals about the stream of `x`. -/
def pointWeight : L.queries.Weight
  | .hash, q => 2001 / 1000 * (1 / L.params.κ) * oneIf (pointOf (P := L.params) q = x)
  | .decaps, _ => 2 / 2 ^ 544

theorem pointWeight_nonneg : ∀ k q, 0 ≤ pointWeight x k q
  | .hash, _ => mul_nonneg (by positivity) (oneIf_nonneg _)
  | .decaps, _ => div_nonneg zero_le_two (by positivity)

/-- The factor with which a query in superposition counts. -/
def layerFactor (r : Resources) (κ : ℕ) : ℝ := 8 + 344 * min r.queries (r.depth / 194) * (1 / κ)

private def σ (hidden : L.queries.QuerySet) : L.queries.Weight
  | .hash, q => fixedWeight x (hidden .hash) q
  | .decaps, ct => 1 / 2 ^ 544 + oneIf (hidden .decaps ct)

private def w (hidden : L.queries.QuerySet) (H : L.params.Hash) (ω : Move L.params) : L.queries.Weight
  | .hash, q => movingWeight seed x (hidden .hash) H ω q
  | .decaps, ct => 1 / 2 ^ 544 + oneIf (hidden .decaps ct)

variable {seed x} [NeZero L.params.κ]

theorem pr_tag (H : L.params.Hash) (tag : Block) : (unif (Move L.params)).pr
    (fun ω => neighbor seed x ω H (tagInput seed x (neighbor seed x ω H)) = tag) ≤ 1 / 2 ^ 1088 := by
  simp only [pr_unif_prod]
  refine Law.ex_le_const _ fun i => Law.ex_le_const _ fun Δ => pr_bits_le fun a b ha hb => ?_
  rw [neighbor, tagInput_retag, retag, ite_eq_left rfl] at ha hb
  exact add_left_cancel (ha.trans hb.symm)

variable (short : L.params.κ ≤ 2 ^ 13) {O₀ : L.params.Hash → (L.queries.flagged n).Oracles}
include short

private theorem neighbors {H O₁ hidden} (h : Replaces seed x H O₁ O₀ hidden) :
    Neighbors (I := L.queries.flagged n) (unif (Move L.params)) O₁ (fun ω => O₀ (neighbor seed x ω H))
      hidden (113 / 100 * (1 / L.params.κ)) (σ x hidden)
      fun ω => w seed x hidden (neighbor seed x ω H) ω := by
  have changed (ω) (q : Bits L.params.HashInput) (ne : O₀ (neighbor seed x ω H) .hash q ≠ O₁ .hash q) :
      Changed seed x (hidden .hash) H ω q :=
    by_contra fun no => ne <| h.hash _ sameOff_neighbor q
      (by_contra fun ne => no (.inl (of_neighbor_ne short ne)))
      (fun s => no (.inl (.inr (.inr (guesses_of_inStream short s))))) fun h => no (.inr h)
  have tiny : (0 : ℝ) < 1 / 2 ^ 544 := by positivity
  have nonneg (p) : (0 : ℝ) ≤ 1 / 2 ^ 544 + oneIf p := add_nonneg tiny.le (oneIf_nonneg p)
  refine ⟨by linarith [le_inv_length short], ?_, ?_, ?_, fun _ t =>
    (rare_layer seed x (hidden .hash) short H t).mono (fun ω h => h.imp fun _ => changed ω _) le_rfl⟩
  · rintro (_ | _) q
    exacts [fixedWeight_nonneg .., nonneg _]
  · rintro ω (_ | _) q
    exacts [movingWeight_nonneg .., nonneg _]
  rintro (_ | _) q
  · have one := rare_layer seed x (hidden .hash) short H fun _ : Fin 1 => q
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at one
    exact one.mono (fun ω h => ⟨0, h.elim .inr (changed ω q)⟩) (min_le_right ..)
  · refine (Rare.or (fun _ => nonneg (hidden .decaps q))
      (A := fun ω => ¬ hidden .decaps q ∧ O₀ (neighbor seed x ω H) .decaps q ≠ O₁ .decaps q)
      (σ := 1 / 2 ^ 544) (.of_pr tiny (fun _ _ => le_add_of_nonneg_right (oneIf_nonneg _)) ?_)
      (.of_pr (A := fun _ => hidden .decaps q) one_pos
        (fun _ h => le_add_of_nonneg_of_le tiny.le (oneIf_pos h).ge)
        ((pr_le_oneIf_mul (fun _ h => h) (Law.pr_le_one _ _)).trans_eq (mul_comm ..)))).mono
      (fun _ h => or_iff_not_imp_right.2 fun no => ⟨no, h.resolve_left no⟩) le_rfl
    by_cases hq : hidden .decaps q
    · exact (Law.pr_eq_zero _ fun _ h => h.1 hq).trans_le (mul_self_nonneg _)
    obtain ⟨tag, same⟩ := h.decaps q hq
    exact (Law.pr_mono _ fun ω h => by_contra fun ne => h.2 (same _ sameOff_neighbor ne)).trans
      ((pr_tag H tag).trans (by norm_num))

variable {E : QuantumProgram (L.queries.flagged n) In Unit} (hE : E.Within r)
include hE

omit short [NeZero L.params.κ] in
theorem le_layerFactor (κ : ℕ) : 8 + 304 * E.queryDepth * (113 / 100 * (1 / κ : ℝ)) ≤ layerFactor r κ := by
  have h0 : (0 : ℝ) ≤ 1 / κ := by positivity
  rw [layerFactor]
  linarith [mul_le_mul_of_nonneg_right (hE.queryDepth_le rfl) h0,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) E.queryDepth) h0]

omit short [NeZero L.params.κ] in
theorem layerFactor_nonneg (κ : ℕ) : 0 ≤ layerFactor r κ :=
  le_trans (by positivity) (le_layerFactor hE κ)

variable {good : L.params.Hash → Prop} {input : L.params.Hash → Bits In}
  {hidden : L.params.Hash → L.queries.QuerySet}
  (blind : ∀ H H', SameOff x H H' → (good H' ↔ good H) ∧ input H' = input H ∧ hidden H' = hidden H)
include blind

/-- Seen from the neighbor, the level and the offset are still uniform. -/
private theorem mean_load :
    (unif L.params.Hash).ex (fun H => oneIf (good H) * (unif (Move L.params)).ex fun ω =>
      E.load (O₀ (neighbor seed x ω H)) (layerFactor r L.params.κ)
        (fun k q => σ x (hidden H) k q + w seed x (hidden H) (neighbor seed x ω H) ω k q) (input H)) ≤
    (unif L.params.Hash).ex fun H => oneIf (good H) * E.load (O₀ H) (layerFactor r L.params.κ)
      (fun k q => pointWeight x k q + 2 ^ 17 * oneIf (hidden H k q)) (input H) := by
  let φ (ω : Move L.params) (H) := oneIf (good H) * E.load (O₀ H) (layerFactor r L.params.κ)
    (fun k q => σ x (hidden H) k q + w seed x (hidden H) H ω k q) (input H)
  calc _ = (unif L.params.Hash).ex fun H => (unif _).ex fun ω => φ ω (neighbor seed x ω H) := by
        refine Law.ex_congr _ fun H => (Law.ex_const_mul ..).symm.trans (Law.ex_congr _ fun ω => ?_)
        simp only [φ, blind H (neighbor seed x ω H) sameOff_neighbor]
    _ = (unif L.params.Hash).ex fun H => (unif _).ex fun ω => φ ω H := by
        rw [Law.ex_comm, Law.ex_congr _ fun ω => ex_neighbor short ω (φ ω), Law.ex_comm]
    _ ≤ _ := Law.ex_mono _ fun H => by
      simp only [φ]
      rw [Law.ex_const_mul, E.ex_load]
      refine mul_le_mul_of_nonneg_left (E.load_mono _ _ (layerFactor_nonneg hE _) ?_) (oneIf_nonneg _)
      rintro (_ | _) q
      · exact mean_weight seed x (hidden H .hash) short H q
      · simp only [σ, w, pointWeight, Law.ex_const]
        linarith [oneIf_nonneg (hidden H .decaps q)]

/-- **The hidden set is seldom reached**, even if the new stream reveals it. -/
theorem reaches_hidden {O₁ : L.params.Hash → (L.queries.flagged n).Oracles}
    (h : ∀ H, Replaces seed x H (O₁ H) O₀ (hidden H)) :
    (unif L.params.Hash).ex (fun H => oneIf (good H) * E.reaches (O₁ H) (hidden H) (input H)) ≤
    2 * (unif L.params.Hash).ex fun H => oneIf (good H) * E.load (O₀ H) (layerFactor r L.params.κ)
      (fun k q => pointWeight x k q + 2 ^ 17 * oneIf (hidden H k q)) (input H) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_load (seed := seed) short hE blind) zero_le_two)
  rw [← Law.ex_const_mul]
  exact Law.ex_mono _ fun H => (mul_le_mul_of_nonneg_left
    ((neighbors short (h H)).reaches_le E _ (le_layerFactor hE _)) (oneIf_nonneg _)).trans_eq
    (mul_left_comm ..)

/-- **The replacement is hardly noticed.** Here `p H` is the probability of accepting after it. -/
theorem replacement_unnoticed {p : L.params.Hash → ℝ} (hp : ∀ H, 0 ≤ p H ∧ p H ≤ 1)
    (h : ∀ H, good H → ∃ O₁, Replaces seed x H O₁ O₀ (hidden H) ∧ p H = E.accepts O₁ (input H)) :
    Similar ((unif L.params.Hash).ex fun H => 2 * oneIf (¬ good H) +
        E.load (O₀ H) (layerFactor r L.params.κ)
          (fun k q => pointWeight x k q + 2 ^ 17 * oneIf (hidden H k q)) (input H))
      ((unif L.params.Hash).ex p) ((unif L.params.Hash).ex fun H => E.accepts (O₀ H) (input H)) := by
  have nonneg (H) : 0 ≤ E.load (O₀ H) (layerFactor r L.params.κ)
      (fun k q => pointWeight x k q + 2 ^ 17 * oneIf (hidden H k q)) (input H) :=
    E.load_nonneg _ _ (layerFactor_nonneg hE _) fun k q =>
      add_nonneg (pointWeight_nonneg x k q) (mul_nonneg (by norm_num) (oneIf_nonneg _))
  have moved : (unif L.params.Hash).ex (fun H => E.accepts (O₀ H) (input H)) = (unif L.params.Hash).ex
      fun H => (unif (Move L.params)).ex fun ω => E.accepts (O₀ (neighbor seed x ω H)) (input H) := by
    rw [Law.ex_comm]
    refine (Law.ex_const (unif (Move L.params)) _).symm.trans (Law.ex_congr _ fun ω => ?_)
    rw [← ex_neighbor (seed := seed) (x := x) short ω fun H => E.accepts (O₀ H) (input H)]
    exact Law.ex_congr _ fun H => congrArg _ (blind H _ sameOff_neighbor).2.1
  rw [Law.ex_add, moved]
  refine Similar.mono ?_ (add_le_add le_rfl ((mean_load (seed := seed) short hE blind).trans
    (Law.ex_mono _ fun H => mul_le_of_le_one_left (nonneg H) (oneIf_le_one _))))
  rw [← Law.ex_add]
  refine Similar.ex _ fun H => ?_
  by_cases g : good H
  · obtain ⟨O₁, replaces, eq⟩ := h H g
    rw [oneIf_pos g, oneIf_neg (not_not.2 g), mul_zero, zero_add, one_mul, eq]
    exact (neighbors short replaces).similar E _ (le_layerFactor hE _)
  · rw [oneIf_pos g, oneIf_neg g, zero_mul, add_zero, mul_one]
    exact .of_probabilities (hp H).1 (hp H).2 (Law.const_le_ex _ fun _ => E.accepts_nonneg ..)
      (Law.ex_le_const _ fun _ => E.accepts_le_one ..)

end ShannonKEM.KEM.Chain
