import MergedToy.MergedClosedCase
/-! The toy case with a payment under a merge proof has a reader of block proofs, and also meets the premises of both_unsized. -/
open Finset Classical
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine
theorem MeanU_smul {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I) (f : X → (I → List X) → ℝ) {c : ℝ} (c0 : 0 ≤ c) :
    P.MeanU (fun ω tp => c * f ω tp) = .ofReal c * P.MeanU f := by
  unfold Space.MeanU
  rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.lintegral_congr fun ω => ?_
  simp only [ENNReal.ofReal_mul c0]
  exact (Monotone.map_liminf_of_continuousAt (f := (ENNReal.ofReal c * ·)) (fun _ _ h => by dsimp only; gcongr) _
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt).symm
/-- A finder that picks each item with a chance smaller by the factor c keeps its work factor. -/
theorem MeanU_thin {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I) {f g f' g' : X → (I → List X) → ℝ} {t : ENNReal} {c : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (hf : ∀ ω tp, f' ω tp = c * f ω tp) (hg : ∀ ω tp, g' ω tp = c * g ω tp)
    (h : P.MeanU f ≤ t * P.MeanU fun ω tp => 1 + g ω tp) : P.MeanU f' ≤ t * P.MeanU fun ω tp => 1 + g' ω tp := by
  rw [show f' = fun ω tp => c * f ω tp from funext₂ hf, MeanU_smul P f c0]
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_left_comm, ← MeanU_smul P _ c0]
  exact mul_le_mul_right (Bind.MeanU_mono P fun ω tp => by rw [hg]; linarith) _
/-- The hypotheses on the finders pass to any larger bound on the number of items. -/
theorem Use.Hyp.more {S : Sys} {B : Heads S} {M : Main S} {U : Use B M} {Q T N N' Ws Wd} (h : U.Hyp Q T N Ws Wd) (N0 : 0 < N) (le : N ≤ N') :
    U.Hyp Q T N' Ws Wd := by
  have w : 0 < S.wb := pos_of_mul_pos_right h.Z0 N0.le
  have N1 : 0 < N' := N0.trans_le le
  have c0 : 0 ≤ N / N' := by positivity
  have c1 : N / N' ≤ 1 := (div_le_one N1).2 le
  refine {h with hN := fun H => (h.hN H).trans le, Z0 := by positivity, dev := fun k => MeanU_thin _ c0 c1 ?_ ?_ (h.dev k)
                 col := MeanU_thin _ c0 c1 ?_ ?_ h.col} <;>
    exact fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by field_simp
end LoggedLedger
namespace MergedToy
open LoggedLedger
/-- The premises of both_unsized, for a reader ρ of the case's block proofs. -/
def Case.Unsized (a : Case) (ρ : a.Θ.Reader) : Prop := let Γ := (a.X.bare.reading ρ.seals a.Θ.call).game
  a.r = s35_60_1a ∧ a.n ≤ 2 ^ 111 ∧ a.X.Q ≤ a.n ∧ a.X.Fd ≤ 8 * a.n ∧
  (Γ.ledgerGame.use.Hyp a.X.Q a.n (8 * a.n) (a.r.W (cutBytes a.V)) fun k => a.r.W (a.D.w.width k)) ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ a.n / 2 ^ 127
theorem Case.Unsized.bound {a : Case} {ρ} (h : a.Unsized ρ) : a.Pr a.X.bare.Broken + 1 / 2 ^ 69 ≤ 1 / 2 := by
  obtain ⟨e, t, q, f, w, s⟩ := h
  exact WideNodeRig.Rig.both_unsized (e ▸ a.both) a.hn a.parsed a.V a.G a.X a.Θ ρ a.n t q f (fun _ => e ▸ w) s
/-- At work 2^111, a toy case that mines a payment has a reader and meets the premises of both_unsized. -/
theorem unsized_111 : ∃ (a : Case) (ρ : a.Θ.Reader), a.n = 2 ^ 111 ∧ a.Pays ∧ a.Unsized ρ := by
  obtain ⟨a, e, t, -, s⟩ := merged_met s35_60_1a (.head _) (by decide) (2 ^ 111) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide))
  have w : (0 : ℝ) < a.r.wb := by
    have k := (srows_sealed _ a.row).holds
    have := k.wb.1; exact (by positivity : (0 : ℝ) < 1 + a.r.a * 2 ^ 14).trans_le k.wb.2.2.2.2.2.2.1
  refine ⟨a, a.Θ.table, t, s, e, t.le, a.work.QT, a.fields, a.work.more (pos_of_mul_pos_left a.work.Z0 ?_) (a.hN.trans ?_), a.names.trans_eq ?_⟩
  · exact (w.trans_eq a.both.wb.1.symm).le
  · rw [t]; norm_num
  · rw [e, show s35_60_1a.ch = 1 from rfl, Nat.cast_one, one_mul]
end MergedToy
#print axioms MergedToy.Case.Unsized.bound
#print axioms MergedToy.unsized_111
