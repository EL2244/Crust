import LinearLength.Attacks.LowNoise.RandomDiagonal
import LinearLength.Attacks.LowNoise.Test
import LinearLength.Background.MatroidUnion

/-!
# With random coefficients, the code has rate `3 ρ` everywhere

The code `𝒞` is a sum of local codes of rate `ρ`, three at each position, so its rate is at most `3 ρ`. The inequality
(5.1) says that it has almost this rate on every set `Y` of positions. The matroid union theorem shares out `3 ρ |Y|` of
the positions among the unknowns. That gives a square matrix of codewords, whose diagonal consists of coefficients on
which no other entry depends.
-/

noncomputable section

namespace LinearLength.LowNoise
open Finset Fintype Function Hypergraph LinearCode

variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F Ω] [Algebra K Ω] {H : Triples}
  {T : LinearCode F H.Edge} {L : H.Unknown → LinearCode F H.Edge} {γ ρ : ℝ} {U : Finset H.Edge}

/-- The code has dimension at most `3 ρ M`, whatever the coefficients are. -/
theorem dim_code_le (codes : H.HasLocalCodes T L γ ρ) (c : H.Edge → Fin 3 → K) : (code Ω H L c).dim ≤ 3 * ρ * H.M := by
  choose basis _ spans using fun v => (L v).exists_linearIndependent_span_eq rfl
  let G (p : Σ v, Fin (L v).dim) := times Ω (column H c p.1) (basis p.1 p.2)
  have spanned : code Ω H L c ≤ ofGenerator G := Submodule.span_le.2 fun _ ⟨v, l, mem, same⟩ => by
    have : L v ≤ ((ofGenerator G).restrictScalars F).comap (times Ω (column H c v)) :=
      (spans v).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => row_mem_ofGenerator G ⟨v, j⟩))
    exact same ▸ this mem
  calc ((code Ω H L c).dim : ℝ) ≤ card (Σ v, Fin (L v).dim) :=
        Nat.cast_le.2 ((Submodule.finrank_mono spanned).trans (dim_ofGenerator_le G))
    _ = ρ * (∑ v, #(H.edgesAt v) : ℕ) := by simp [fun v => (codes.uniform v).1, Finset.mul_sum]
    _ = 3 * ρ * H.M := by rw [sum_card_edgesAt]; push_cast; ring

/-- The equations in `U` are **pivots** if they can be shared out as follows. Each `e` is given to one of its three
unknowns, whose local code has a word that is `1` at `e` and `0` at the other equations given to that unknown. -/
structure Pivots (L : H.Unknown → LinearCode F H.Edge) (U : Finset H.Edge) where
  place : H.Edge → Fin 3
  word : H.Edge → H.Edge → F
  word_mem : ∀ e, word e ∈ L (H.unknown e (place e))
  word_self : ∀ e ∈ U, word e e = 1
  word_other : ∀ e, ∀ e' ∈ U, e' ≠ e → H.unknown e' (place e') = H.unknown e (place e) → word e e' = 0

/-- The local codes have rate `ρ` on every set, and each equation belongs to three of them. -/
theorem radoCondition [DecidableEq H.Edge] (codes : H.HasLocalCodes T L γ ρ) (rate : ρ ≤ 1 / 3) (Y : Finset H.Edge) :
    RadoCondition L (fun v => Y ∩ H.edgesAt v) ⌈3 * ρ * #Y⌉₊ := fun D => by
  have kept : ρ * (3 * #(Y \ D) : ℕ) ≤ ∑ v, ((restricted (L v) ((Y ∩ H.edgesAt v) \ D)).dim : ℝ) := by
    rw [← sum_card_inter_edgesAt, Nat.cast_sum, Finset.mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [show (Y ∩ H.edgesAt v) \ D = (Y \ D) ∩ H.edgesAt v by grind]
    exact (codes.uniform v).2 _ inter_subset_right
  have deleted : 3 * ρ * #(Y ∩ D) ≤ #D :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans (Nat.cast_le.2 (card_le_card inter_subset_right))
  rw [Nat.ceil_le, ← card_sdiff_add_card_inter Y D]
  push_cast at kept ⊢
  linarith

/-- By the matroid union theorem, a fraction `3 ρ` of any set of equations can be pivots. -/
theorem exists_pivots (codes : H.HasLocalCodes T L γ ρ) (rate : ρ ≤ 1 / 3) (Y : Finset H.Edge) :
    ∃ U ⊆ Y, 3 * ρ * #Y ≤ #U ∧ Nonempty (Pivots L U) := by
  classical
  obtain ⟨I, allowed, disjoint, large, all⟩ := matroid_union (radoCondition codes rate Y)
  refine ⟨univ.biUnion I, biUnion_subset.2 fun v _ => (allowed v).trans inter_subset_left, ?_, ?_⟩
  · rwa [card_biUnion fun _ _ _ _ ne => disjoint ne, ← Nat.ceil_le]
  have owner (e : H.Edge) : ∃ i, e ∈ univ.biUnion I → e ∈ I (H.unknown e i) := by
    by_cases pivot : e ∈ univ.biUnion I
    · obtain ⟨v, -, given⟩ := mem_biUnion.1 pivot
      obtain ⟨i, rfl⟩ := mem_edgesAt.1 (mem_inter.1 (allowed v given)).2
      exact ⟨i, fun _ => given⟩
    · exact ⟨0, (absurd · pivot)⟩
  choose place given using owner
  choose word word_mem values using fun e => all (H.unknown e (place e)) (Pi.single e 1)
  exact ⟨place, word, word_mem, fun e pivot => (values e e (given e pivot)).trans (Pi.single_eq_same ..),
    fun e e' pivot ne same => (values e e' (same ▸ given e' pivot)).trans (Pi.single_eq_of_ne ne _)⟩

/-- In each equation, let `x` be the coefficient of the unknown to which it was given, and fix the other two. On `U`,
the code then contains the rows of a matrix that has `x` on its diagonal and fixed entries elsewhere. -/
theorem Pivots.exists_matrix [DecidableEq H.Edge] (P : Pivots L U) (c : H.Edge → Fin 3 → K) :
    ∃ B : U → U → Ω, ∀ x : H.Edge → K, ofGenerator (withDiagonal B fun e : U => x e) ≤
      (code Ω H L fun e => update (c e) (P.place e) (x e)).restrict Subtype.val := by
  refine ⟨fun e e' => times Ω (column H c (H.unknown e (P.place e))) (P.word e) e', fun x =>
    ofGenerator_le.2 fun e => mem_restrict.2 ⟨_, times_column_mem (P.word_mem e), funext fun e' => ?_⟩⟩
  obtain rfl | ne := eq_or_ne e' e
  · simp [withDiagonal, P.word_self e' e'.2]
  rw [withDiagonal, update_of_ne ne, comp_apply, times_apply, times_apply]
  by_cases same : H.unknown e' (P.place e') = H.unknown e (P.place e)
  · rw [P.word_other e e' e'.2 (Subtype.val_injective.ne ne) same, zero_smul, zero_smul]
  · rw [column_congr (c' := c) fun i here => update_of_ne (by rintro rfl; exact same here) ..]

variable (K) [Fintype K]

/-- The law of all the coefficients. -/
abbrev coefficients (H : Triples) : Law (H.Edge → Fin 3 → K) := ((nonzero K).iid (Fin 3)).iid H.Edge

/-- One coefficient of each equation may be drawn last. -/
theorem coefficients_eq_bind (place : H.Edge → Fin 3) :
    coefficients K H = (coefficients K H).bind fun c =>
      ((nonzero K).iid H.Edge).map fun x e => update (c e) (place e) (x e) := by
  have one_equation (i : Fin 3) :
      (nonzero K).iid (Fin 3) = ((nonzero K).iid (Fin 3)).bind fun c => (nonzero K).map (update c i) := by
    rw [Law.iid, ← Law.pi_update, update_eq_self i fun _ => nonzero K]
  refine (congrArg Law.pi (funext fun e => one_equation (place e))).trans ?_
  simp only [Law.pi_bind, Law.pi_map, Law.iid]

variable (Ω)

/-- On a set of pivots, the code is unlikely to fall `d` short of the whole space. -/
theorem Pivots.pr_small_le (P : Pivots L U) (d : ℝ) :
    (coefficients K H).pr (fun c => (restricted (code Ω H L c) U).dim + d ≤ #U) ≤
      2 ^ #U * (card K - 1 : ℝ) ^ (-d) := by
  classical
  rw [coefficients_eq_bind K P.place, Law.pr_bind, ← card_coe U]
  refine Law.ex_le_const _ fun c => ?_
  obtain ⟨B, rows⟩ := P.exists_matrix (Ω := Ω) c
  refine le_trans ?_ (pr_low_rank_le B d)
  rw [Law.iid, Law.iid, ← Law.pi_map_comp (fun _ => nonzero K) (Subtype.val_injective (p := (· ∈ U))), Law.pr_map,
    Law.pr_map]
  refine Law.pr_mono _ fun x small => le_trans ?_ small
  rw [dim_restricted]
  gcongr
  exact Submodule.finrank_mono (rows x)

variable {Ω} in
/-- The code `C` has rate at least `r` on every set of positions, apart from a loss of `d` dimensions. -/
def IsSpread {E : Type} (C : LinearCode Ω E) (r d : ℝ) : Prop := ∀ Y : Finset E, r * #Y ≤ (restricted C Y).dim + d

/-- **The inequality (5.1).** -/
theorem pr_not_isSpread_le (codes : H.HasLocalCodes T L γ ρ) (rate : ρ ≤ 1 / 3) (d : ℝ) :
    (coefficients K H).pr (fun c => ¬IsSpread (code Ω H L c) (3 * ρ) d) ≤ 4 ^ H.M * (card K - 1 : ℝ) ^ (-d) := by
  have two := two_le_card K
  have each (Y : Finset H.Edge) : (coefficients K H).pr (fun c => ¬3 * ρ * #Y ≤ (restricted (code Ω H L c) Y).dim + d) ≤
      2 ^ H.M * (card K - 1 : ℝ) ^ (-d) := by
    obtain ⟨U, subset, large, ⟨P⟩⟩ := exists_pivots codes rate Y
    refine ((Law.pr_mono _ fun c small => ?_).trans (P.pr_small_le K Ω d)).trans ?_
    · have fewer := dim_restricted_le_dim (restricted (code Ω H L c) Y) U
      rw [restricted_restricted subset, ← Nat.cast_le (α := ℝ)] at fewer
      linarith [not_le.1 small]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_le_univ U))
        (Real.rpow_nonneg (by linarith) _)
  simp only [IsSpread, not_forall]
  refine (Law.pr_exists_le_card_mul_const _ each).trans_eq ?_
  rw [card_finset, ← mul_assoc, Nat.cast_pow, ← M, ← mul_pow]
  norm_num

end LinearLength.LowNoise
