import MainLines.Statements
/-! The bounds at the level set for target 112 of Appendix C. -/
open Finset BigOperators Classical MeasureTheory
namespace TapeTheorems
open MainResultsModel
variable {S : Sys}

/-- The work factors hold for the finders of the game: success ≤ T · (mean number of runs) / W. -/
structure Game.Work {t : Tree S.Query S.Ans} (G : Game S t) (b : Break S t.Run) (T Wc : ℝ) (W : S.Ty → ℕ → ℝ) : Prop where
  hW : ∀ id, ∀ i ≤ (S.iop id).last, G.line.PP.real (G.line.Ev (G.line.FWin id i)) ≤
    T * (G.line.MeanU fun H tp => G.line.FRuns id i H tp).toReal / W id i
  hWc : G.line.PP.real (G.line.Ev fun H tp => b.Solved (G.line.ExtBrk b H tp)) ≤
    T * (G.line.MeanU G.line.ExtBrkTime).toReal / Wc

/-- Row 112 S: four rounds, 2^16 columns, grinding 16, 16, 16, 20, errors at most 2^-115 and, in the last round,
2^-100, ordinary collisions. -/
structure RowS (S : Sys) (id : S.Ty) : Prop where
  last : (S.iop id).last = 3
  cols : (S.iop id).ℓ ≤ 2 ^ 16
  grind : ∀ i, S.b id i = if i = 3 then 20 else 16
  err : ∀ i, (S.iop id).ε i ≤ if i = 3 then 1 / 2 ^ 100 else 1 / 2 ^ 115
  one : ∀ i, S.K id i = 1
/-- The work factors at the birthday level of digests of 53, 53, 53 and 52 bytes. -/
noncomputable def levelS (i : ℕ) : ℝ := (if i = 3 then 2 ^ 208 else 2 ^ 212) / √2

theorem sqrt_two : 1 ≤ √2 ∧ √2 ≤ (1.42 : ℝ) := ⟨Real.one_le_sqrt.mpr one_le_two, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
theorem div_level {T c : ℝ} (T0 : 0 ≤ T) (c0 : 0 < c) : T / (c / √2) ≤ 1.42 * T / c := by
  rw [div_div_eq_mul_div, mul_comm]; gcongr; exact sqrt_two.2
theorem RowS.term {id : S.Ty} (r : RowS S id) {T f : ℝ} (T0 : 0 ≤ T) (hf : f ≤ 2 ^ 18) (i : ℕ) :
    S.K id i / 2 ^ S.b id i * ((S.iop id).ε i + T / levelS i + (if i = 0 then f / 2 ^ 255 else 0) * T) ≤
      1 / 2 ^ 120 + 1.43 * T / 2 ^ 228 := by
  have e := r.err i
  have c : (if i = 0 then f / 2 ^ 255 else 0) * T ≤ 2 ^ 18 / 2 ^ 255 * T := by
    gcongr; split_ifs; exacts [by gcongr, by positivity]
  rw [r.one, r.grind, levelS]
  by_cases h : i = 3 <;> simp only [h, if_true, if_false] at e c ⊢
  · have := div_level T0 (c := 2 ^ 208) (by positivity); norm_num at *; linarith
  · have := div_level T0 (c := 2 ^ 212) (by positivity); norm_num at *; linarith
theorem kinds_le {T : ℝ} (T0 : 0 ≤ T) (types : Fintype.card S.Ty ≤ 2 ^ 32) (last : ∀ id, (S.iop id).last = 3)
    {W : S.Ty → ℕ → ℝ} (hW : ∀ id i, T / W id i ≤ 1.42 * T / 2 ^ 208) : S.sumKinds (fun id i => T / W id i) ≤ T / 2 ^ 173 := by
  refine (sum_le_sum (g := fun _ => 4 * (1.42 * T / 2 ^ 208)) fun id _ =>
    (sum_le_sum fun i _ => hW id i).trans (by simp [last])).trans ?_
  have : (Fintype.card S.Ty : ℝ) ≤ 2 ^ 32 := by exact_mod_cast types
  simp only [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num; linarith
theorem levelS_le {T : ℝ} (T0 : 0 ≤ T) (i : ℕ) : T / levelS i ≤ 1.42 * T / 2 ^ 208 := by
  unfold levelS; split_ifs
  · exact div_level T0 (by positivity)
  · exact (div_level T0 (by positivity)).trans (by gcongr <;> norm_num)
theorem levelS_pos (i : ℕ) : 0 < levelS i := by unfold levelS; split_ifs <;> positivity

/-- Row 112 A: four rounds, 6,400 columns, grinding 6, 6, 9, 10, errors at most 2^-119, 2^-119, 2^-117, 2^-109. -/
structure RowA (S : Sys) (id : S.Ty) : Prop where
  last : (S.iop id).last = 3
  cols : (S.iop id).ℓ ≤ 6400
  grind : ∀ i, S.b id i = if i = 3 then 10 else if i = 2 then 9 else 6
  err : ∀ i, (S.iop id).ε i ≤ if i = 3 then 1 / 2 ^ 109 else if i = 2 then 1 / 2 ^ 117 else 1 / 2 ^ 119
  one : ∀ i, S.K id i = 1
/-- The work factors at the birthday level of digests of 55, 55, 55 and 54 bytes. -/
noncomputable def levelA (i : ℕ) : ℝ := (if i = 3 then 2 ^ 216 else 2 ^ 220) / √2
theorem RowA.term {id : S.Ty} (r : RowA S id) {T f : ℝ} (T0 : 0 ≤ T) (hf : f ≤ 2 ^ 18) (i : ℕ) :
    S.K id i / 2 ^ S.b id i * ((S.iop id).ε i + T / levelA i + (if i = 0 then f / 2 ^ 255 else 0) * T) ≤
      1 / 2 ^ 119 + 1.43 * T / 2 ^ 226 := by
  have e := r.err i
  have c : (if i = 0 then f / 2 ^ 255 else 0) * T ≤ 2 ^ 18 / 2 ^ 255 * T := by
    gcongr; split_ifs; exacts [by gcongr, by positivity]
  have a := div_level T0 (c := 2 ^ 216) (by positivity)
  have b := div_level T0 (c := 2 ^ 220) (by positivity)
  rw [r.one, r.grind, levelA]
  generalize (if i = 0 then f / 2 ^ 255 else 0) * T = x at c
  split_ifs at e ⊢ <;> norm_num at * <;> linarith
theorem levelA_le {T : ℝ} (T0 : 0 ≤ T) (i : ℕ) : T / levelA i ≤ 1.42 * T / 2 ^ 208 := by
  unfold levelA; split_ifs <;> exact (div_level T0 (by positivity)).trans (by gcongr <;> norm_num)
theorem levelA_pos (i : ℕ) : 0 < levelA i := by unfold levelA; split_ifs <;> positivity

/-- Theorem 3 at row 112 S, with 256-bit links, W* = 2^255.5 / √2 and the error κ of the long aggregate. -/
theorem supply_112 {t : Tree S.Query S.Ans} {G : Game S t} {L : Ledger S.Hash} (P : Supply G L)
    (sel : ∀ H, ∀ π ∈ P.spends H, π ∈ G.Sel H) (row : ∀ id, RowS S id) (types : Fintype.card S.Ty ≤ 2 ^ 32)
    (link : 2 ^ 256 ≤ Fintype.card S.Link) {Q : ℕ} {T : ℝ} (hQ : ∀ H, t.nq H ≤ Q) (QT : Q ≤ T)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ T / 2 ^ 128 + 4 * T ^ 2 / 2 ^ 256)
    (work : G.Work P.toBreak T (2 ^ 255) fun _ => levelS) :
    G.line.law.P P.Sup ≤ T / 2 ^ 119 + T ^ 2 / 2 ^ 253 + 1.43 * Q * T / 2 ^ 228 := by
  have Q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Q0.trans QT
  have h := supply_bound P sel (m := 1 / 2 ^ 120 + 1.43 * T / 2 ^ 228)
    ⟨⟨hQ, hκ, T0, fun id => ((row id).one 0).ge, by positivity, fun id i _ => (row id).term T0 (by
      have : ((S.iop id).ℓ : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (row id).cols
      linarith) i⟩, fun _ => levelS_pos, by positivity, work.hW, work.hWc⟩
  have k := kinds_le T0 types (fun id => (row id).last) (W := fun _ => levelS) fun _ => levelS_le T0
  have l : (Q : ℝ) / Fintype.card S.Link ≤ T / 2 ^ 256 := by
    gcongr; exact_mod_cast link
  have := sq_nonneg T
  norm_num at *; nlinarith
/-- At T = 2^113 the bound is below 1/2. -/
theorem supply_112_level {Q T : ℝ} (QT : Q ≤ T) (hT : T = 2 ^ 113) :
    T / 2 ^ 119 + T ^ 2 / 2 ^ 253 + 1.43 * Q * T / 2 ^ 228 < 1 / 2 := by
  subst hT; norm_num at *; linarith
end TapeTheorems
