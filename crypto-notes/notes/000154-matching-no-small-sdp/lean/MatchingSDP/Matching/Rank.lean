import MatchingSDP.Matching.Embedding
import MatchingSDP.Statements

/-!
# The psd rank of the slack matrix (Theorem 5.4 and Remark 5.12)

The three parts of the argument meet here. Grigoriev's pseudo-expectation believes that no Tseitin equation is violated.
The slack of a set that encodes `z` is `viol z - 1`, which it therefore believes to be negative. And the gadgets hide
`z`, so the lifting theorem applies. -/

namespace MatchingSDP

open Finset

/-- With enough decoys, a round raises the norm by at most `2^d`, however large `Λ` is. -/
theorem roundCost_matchingGadget {d : ℕ} {Λ L : ℝ} (hd : 3 ≤ d) (L₀ : 0 < L)
    (hL : 2 ^ (d + 4) * (d + 4) ^ 2 * Λ ^ 4 ≤ L) :
    roundCost d (2 ^ (d + 1)) (2 ^ (d + 2) * (d + 4) ^ 2 / L) Λ ≤ 2 ^ d := by
  have eight : (2 : ℝ) ^ 3 ≤ 2 ^ d := pow_le_pow_right₀ one_le_two hd
  have base : √(2 ^ (d + 1)) ≤ 2 ^ d / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [pow_succ]; nlinarith only [eight]⟩
  have decoys := sq_mul_sqrt_le_half (Λ := Λ) (γ := 2 ^ (d + 2) * (d + 4) ^ 2 / L)
    (by rw [← mul_div_assoc, div_le_one L₀]; exact hL.trans_eq' (by ring))
  rw [roundCost]
  nlinarith only [eight, base, decoys]

/-- The choice of `Λ` makes the gain `Λ^(k+1)` exceed the loss `8^(dv)` by a factor `4^v`. -/
theorem gain_exceeds_loss {d v : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    (4 : ℝ) ^ v * (4 ^ d * 2 ^ d) ^ v ≤ ((2 : ℝ) ^ (16 * d * (3 * d + 2) / h : ℝ)) ^ (⌊h * v / 16 / d⌋₊ + 1) :=
  calc (4 : ℝ) ^ v * (4 ^ d * 2 ^ d) ^ v = 2 ^ (((3 * d + 2) * v : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num]
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
    _ = 2 ^ (16 * d * (3 * d + 2) / h * (h * v / 16 / d) : ℝ) := by congr 1; push_cast; field_simp
    _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_succ]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity))

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {d L : ℕ} {h ε θ : ℝ}

theorem slackMatrix_le {Γ : SimpleGraph V} (U M) : slackMatrix Γ ε U M ≤ Fintype.card V - 1 + ε := by
  classical
  obtain ⟨m, pairing, same⟩ := exists_pairing M.2
  rw [slackMatrix_apply, same, pairing.sum_cut]
  gcongr
  exact card_le_univ _

/-- Lemma 5.6 as it is used: the pseudo-expectation has the value `-1 + ε` on `viol - 1 + ε`, and not much more on any
function close to it. -/
theorem exists_fooled_pseudoExpectation (h₀ : 0 < h) (expander : G.IsEdgeExpander h) (v₃ : 3 ≤ Fintype.card V)
    (τ : V → ZMod 2) (d₀ : 0 < d) :
    ∃ pE, IsPseudoExpectation pE (d * ⌊h * Fintype.card V / 16 / d⌋₊) ∧ (∀ S, |pE (Cube.chi S)| ≤ 1) ∧
      ∀ f ε θ, (∀ z, |f z - (viol G τ z - 1 + ε)| ≤ θ) → pE f ≤ -(1 - ε - 2 ^ (Fintype.card V / 2 : ℝ) * θ) := by
  obtain ⟨pE, pseudo, satisfied, bounded, stable⟩ := exists_tseitin_pseudoExpectation h₀ expander v₃ τ
    (k := d * ⌊h * Fintype.card V / 16 / d⌋₊)
    (by push_cast; exact (le_div_iff₀' (by positivity)).1 (Nat.floor_le (by positivity)))
  refine ⟨pE, pseudo, bounded, fun f ε θ close => ?_⟩
  have error := stable (f - (viol G τ - 1 + ε • 1)) θ (by simpa using close)
  simp only [map_sub, map_add, map_smul, satisfied, pseudo.map_one, smul_eq_mul] at error
  linarith [le_of_abs_le error]

/-- Theorem 5.4 and Remark 5.12 in one: the bound for every matrix that is within `θ` of the slack matrix. -/
theorem Admissible.psdRankAtLeast (hG : Admissible G d h L) (θ₀ : 0 ≤ θ) {η : ℝ} (η₀ : 0 < η)
    (hη : 1 - ε - 2 ^ (Fintype.card V / 2 : ℝ) * θ = η) (S : Matrix _ _ ℝ)
    (close : ∀ U M, |S U M - slackMatrix (gadgetGraph G (d + 2 * L)) ε U M| ≤ θ) :
    PsdRankAtLeast S (η * 4 ^ Fintype.card V / (Fintype.card V * (d + 2 * L))) := by
  classical
  obtain ⟨loopless, regular, d₃, v₃, h₀, expander, enough⟩ := hG
  have d₀ : 0 < d := by omega
  have v₀ : 0 < Fintype.card V := by omega
  have L₀ : 0 < L := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) enough)
  have : Nonempty V := Fintype.card_pos_iff.1 v₀
  have : NeZero (d + 2 * L) := ⟨by omega⟩
  have : Nonempty (Fin (d + 2 * L) ≃ Role (Named d) (Fin (L - 1))) := Fintype.card_eq.1 (by simp; omega)
  -- The Tseitin contradiction with one charged node, and its pseudo-expectation.
  obtain ⟨τ, odd⟩ : ∃ τ : V → ZMod 2, ∑ u, τ u = 1 := ⟨Pi.single (Classical.arbitrary V) 1, by simp⟩
  obtain ⟨pE, pseudo, bounded, fooled⟩ := exists_fooled_pseudoExpectation h₀ expander v₃ τ d₀
  -- The gadgets, with `L - 1` decoys each, hide the variables.
  obtain ⟨N⟩ := nonempty_numbering loopless regular
  let g (u : V) : Gadget _ _ d := matchingGadget (Fin (d + 2 * L)) (Fin (L - 1)) (τ u)
  have hides (u) : (g u).Hides (2 ^ (d + 1)) (2 ^ (d + 2) * (d + 4) ^ 2 / L) := by
    simpa [Nat.cast_pred L₀] using matchingGadget_hides (D := Fin (L - 1)) d₀ (τ u)
  -- The pseudo-expectation believes that every column is negative.
  have negative (φ) : (pE fun z => (encoding g N.edge φ z).ex fun x => S (oddSet x) (N.matching φ)) ≤ -η :=
    hη ▸ fooled _ ε θ fun z => abs_ex_sub_le_of_support fun x encodes => slack_eq_viol odd ε encodes ▸ close _ _
  have entries (U M) : S U M ≤ Fintype.card V * (d + 2 * L) := by
    have bound := slackMatrix_le (ε := ε) U M
    have : θ ≤ 2 ^ (Fintype.card V / 2 : ℝ) * θ :=
      le_mul_of_one_le_left θ₀ (Real.one_le_rpow one_le_two (by positivity))
    push_cast [Fintype.card_prod, Fintype.card_fin] at bound
    linarith [le_of_abs_le (close U M)]
  have rank := lifting g N.edge (S.submatrix oddSet N.matching) hides (Real.one_le_rpow one_le_two (by positivity))
    (roundCost_matchingGadget d₃ (by positivity) enough) pseudo bounded (by positivity) (fun _ _ => entries ..) negative
  refine (rank.of_submatrix oddSet N.matching fun _ _ => rfl).mono ?_
  rw [← div_div _ (_ ^ _), mul_div_assoc η _ (_ ^ _)]
  gcongr
  exact (le_div_iff₀ (by positivity)).2 (gain_exceeds_loss d₀ h₀)

/-- **Theorem 5.4.** -/
theorem gadgetGraph_bound : GadgetGraphBound := fun _ _ _ _ _ _ _ _ hG ε _ hε =>
  hG.psdRankAtLeast (ε := ε) le_rfl (sub_pos.2 hε) (by ring) _ (by simp)

/-- **Remark 5.12.** -/
theorem perturbed_bound : PerturbedBound := by
  intro V E _ _ G d h L hG S close
  refine (hG.psdRankAtLeast (by positivity) one_half_pos ?_ S close).mono (by rw [← div_div]; exact le_of_eq (by ring))
  rw [← Real.rpow_add two_pos, show (Fintype.card V / 2 + (-Fintype.card V / 2 - 1) : ℝ) = -1 by ring]
  norm_num [Real.rpow_neg_one]

end MatchingSDP
