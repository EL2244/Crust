import OneHardCode.Ring.Stages

/-!
# Step 2: a short relation can be planted in a uniform list

A ring of pads makes a list that looks uniform and has a short relation, but the list depends on the relation. Garbling removes
such a dependence, and is used twice: before the ring, which needs many pads on one list, and after it.

The ring is in the files `Pass`, `Chain`, `Closing` and `Shares`, and evaluates the branching programs of `Programs` and
`Graphs`. The garbling has its own folder: `Sharings` and `Gates` garble one such program, `Wires` garbles many, and `Independent`
and `FewerShares` are the two uses.
-/

namespace OneHardCode
open Complexity Cryptography Filter Fintype Planting

/-- The condition (Sparse-pad), with noise of relative rank `2 ^ (-s)`. -/
theorem SparsePads.masks (pads : SparsePads) :
    ∃ χ, ∀ Q, ∃ A₀, ∀ A ≥ A₀, SparseMasks ((matrices (A + 1) fun s => A * s).families Q) χ := by
  refine Exists.imp (fun χ pads Q => (pads Q).imp fun A₀ pads A large => ?_) pads
  exact (pads (A + 1)).mp <| .of_forall fun s ε h => Hides.imp (h ((A + 1) * s) size_le le_rfl) fun U Ξ ⟨e, sparse, small⟩ =>
    ⟨e, sparse_iff.2 sparse, fun q => Exponent.mono (small q) (by simp only [add_mul]; omega)⟩

/-- A mask for families is a mask for single matrices, and may be allowed more noise. -/
theorem Planting.SparseMasks.single {A Q χ : ℕ} {r : ℕ → ℕ} (masks : SparseMasks ((matrices A r).families Q) χ) (more : ℕ → ℕ) :
    SparseMasks (matrices A fun s => r s + more s) χ := by
  refine Negligibly.mp masks <| .of_forall fun s ε h => ?_
  refine Hides.map (P := Fin (2 ^ (χ * s)) → Fin (2 ^ (Q * s)) → Square (A * s)) h (fun U _ => U) (fun Ξ d => Ξ d 0) ?_
  rintro U Ξ ⟨e, sparse, small⟩
  refine ⟨e, sparse, ?_⟩
  rw [← codeword_at Ξ e 0]
  exact Exponent.mono (small 0) (Nat.le_add_right _ _)

/-- An independent pad on a uniform list is a planted list. Further uniform entries do no harm. -/
theorem Planting.IndependentPad.plantedList {l r r' a c c' : ℕ} {ε : ℝ} (pad : IndependentPad (lowRank (2 ^ l) r) True a c ε)
    (le : c ≤ c') (rank : 2 ^ c * r ≤ r') : PlantedList l (2 ^ a) (2 ^ c') r' ε := by
  classical
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ a)) (pad.card_le.trans (card_fin _).ge)
  refine ⟨pad.relation.map fun F => (codeword (fun i => unit (place i)) F.1, F.2), fun _ drawn => ?_, ?_⟩
  · obtain ⟨F, hF, rfl⟩ := Law.mem_support_map.1 drawn
    exact ⟨Exponent.mono ((sparse_iff.1 ((pad.short F hF).1.combination fun _ => sparse_unit _)).trans_eq (mul_one _)) le,
      ((pad.short F hF).2.size_le Matrix.rank Matrix.rank_zero Matrix.rank_add_le fun _ h => h).trans rank⟩
  -- A uniform list is a uniform list in which the places of the pad's entries have been drawn again.
  let fill (x : (Fin (2 ^ a) → Square l) × (pad.Entry → Square l)) := Function.extend place x.2 x.1
  have linear : Affine fill := .pi fun j => by
    simp only [fill, Function.extend_def]
    split_ifs <;> affine
  have onto : Function.Surjective fill := fun Λ => ⟨(Λ, fun i => Λ (place i)), funext fun j => by
    simp only [fill, Function.extend_def]
    split_ifs with h
    exacts [congrArg Λ h.choose_spec, rfl]⟩
  rw [← law_onto onto linear, law_prod]
  have hidden := pad.hidden.near.process (unif _) fun others x => (fill (others, x.1), x.2)
  rw [pad.ideal_eq trivial] at hidden
  refine hidden.congr ?_ (by reorder)
  reorder using simp only [codeword_codeword, codeword_unit, fill, place.injective.extend_apply]

/-- **Step 2** (Proposition 15.4, before the noise is removed). -/
theorem plantedLists (minRank : MinRankIsHard) (codes : LongCodes) (pads : SparsePads) (keys : ShortKeys) : PlantedLists := by
  have ciphers := sparseCiphers codes keys
  have labels := selectedLabels minRank
  -- The lengths of all lists are fixed before the size of the matrices.
  obtain ⟨χ, masks⟩ := pads.masks
  obtain ⟨C₀, lines⟩ := sharing_along_lines χ
  obtain ⟨C₁, garble⟩ := garbling ciphers labels χ C₀
  obtain ⟨C₂, pos, close⟩ := ring_of_pads ciphers C₁
  obtain ⟨C₃, regroup⟩ := fewer_shares ciphers χ (C := 3 * C₂) (by omega)
  obtain ⟨C₄, garble_again⟩ := garbling ciphers labels χ C₃
  obtain ⟨A₀, masks⟩ := masks (C₁ + 3)
  refine ⟨C₄, A₀, fun A large M positive => ?_⟩
  have families := masks A large
  have single := families.single (cost (3 * C₂))
  -- 1. Garbling, with a sharing along lines, gives any number of pads on one structured list.
  have structured : IndependentPads _ False C₁ := garble families (lines families)
  -- 2. A ring of these pads looks uniform. Each position of its relation is a share.
  have manyShares : Sharings _ True _ (3 * C₂) := (close structured).sharings pos
  -- 3. Short keys reduce the number of shares.
  have fewShares : Sharings _ True gateInputs C₃ := regroup single manyShares
  -- 4. A second garbling makes the uniform list independent of the whole relation.
  have independent : IndependentPads _ True C₄ := garble_again single fewShares
  refine Negligibly.mp independent ?_
  filter_upwards [eventually_cost_le C₄ positive, eventually_cost_le (3 * C₂) positive] with s short quiet ε ⟨pad⟩
  exact IndependentPad.plantedList (r := 2 ^ (A * s + cost (3 * C₂) s)) (c := cost C₄ s) pad (by omega) (by count_bits)

end OneHardCode
