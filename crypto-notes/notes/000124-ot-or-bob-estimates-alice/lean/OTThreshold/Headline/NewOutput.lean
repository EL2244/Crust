import OTThreshold.Background.Executions
import OTThreshold.Background.Hidden
import OTThreshold.Background.Tapes
import OTThreshold.Criterion

/-! # Alice draws her new sign from spare coins

To output a random sign with the mean `f`, Alice needs coins, and so both tapes are made longer. The spare coins teach a
curious party nothing, since a predictor could have tossed them itself. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

/-- The view, with the spare coins `r` at the end of its tape. -/
def View.extend (v : View Unit) (r : Tape) : View Unit := ⟨(), v.tape ++ r, v.messages⟩

namespace ProtocolWithInputs
variable {X Y X' : Type} (π : Protocol X Y) (n : ℕ)

theorem history_withNewOutput (out : View Unit → X') {r s : Tape} (hr : r.length = π.coins) (hs : s.length = π.coins)
    (r' s' : Tape) (k : ℕ) : (π.withNewOutput n out).history () () (r ++ r') (s ++ s') k = π.history () () r s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history_succ, ih]
    simp only [history_succ, withNewOutput, Function.comp_apply, List.take_left' hr, List.take_left' hs]

/-- Alice's new output is `out` of her old view and her spare coins. -/
abbrev drawing (out : View Unit × Tape → X') : Protocol X' Y :=
  π.withNewOutput n fun v => out (⟨(), v.tape.take π.coins, v.messages⟩, v.tape.drop π.coins)

/-- An execution of the new protocol is one of the old, together with the spare coins. -/
theorem ex_drawing (out : View Unit × Tape → X') (φ : View Unit → View Unit → X' → Y → ℝ) :
    (((π.drawing n out).views () ()).ex fun v => φ v.1 v.2 ((π.drawing n out).outA v.1) ((π.drawing n out).outB v.2)) =
      (π.views () ()).ex fun v => (randomTape n).ex fun r => (randomTape n).ex fun s =>
        φ (v.1.extend r) (v.2.extend s) (out (v.1, r)) (π.outB v.2) := by
  simp only [ex_views, show (π.drawing n out).coins = π.coins + n from rfl, ex_randomTape_add]
  refine Law.ex_congr_support _ fun r hr => (Law.ex_comm ..).trans (Law.ex_congr_support _ fun s hs => ?_)
  have hr := length_of_mem_randomTape hr
  have hs := length_of_mem_randomTape hs
  simp only [π.history_withNewOutput n _ hr hs]
  simp only [withNewOutput, View.extend, Function.comp_apply, List.take_left' hr, List.drop_left' hr, List.take_left' hs]

end ProtocolWithInputs

variable {X : Type} [Coded X] {π : ℕ → Protocol X F2} {n : ℕ → ℕ}

theorem IsPPT.drawing {out : ℕ → View Unit × Tape → F2} (hπ : IsPPT π) (hn : PolyTime n) (hout : Efficient out) :
    IsPPT fun κ => (π κ).drawing (n κ) (out κ) := by
  obtain ⟨c, short⟩ := hπ.short
  refine ⟨?_, hπ.rounds, ?_, ?_, ?_, ?_, c, fun κ => ⟨fun _ => (short κ).1 _, fun _ => (short κ).2 _⟩⟩
  all_goals
    dsimp only [ProtocolWithInputs.drawing, ProtocolWithInputs.withNewOutput, Function.comp_def]
    efficient [hπ.coins.call, hn.call, hπ.sayA.call, hπ.sayB.call, hπ.outB.call, hout.call]

/-- If a random sign of Alice's would be past the threshold with Bob's output, then she can make it her output. -/
theorem PastThreshold.exists_newOutput {I : Set ℕ} {f : Predictor (View Unit)} {α a b : ℝ} (hπ : IsPPT π)
    (past : PastThreshold I (fun κ => (π κ).views () ()) f (.ofBit hπ.outB) α a b) :
    ∃ (n : ℕ → ℕ) (out : ℕ → View Unit → F2), IsPPT (fun κ => (π κ).withNewOutput (n κ) (out κ)) ∧
      IsPastThresholdOn I fun κ => (π κ).withNewOutput (n κ) (out κ) := by
  obtain ⟨n, out, hn, hout, draws⟩ := exists_tape f.ppt_toTest (ν := fun κ => ((π κ).views () ()).map fun v => v.1)
    (by efficient [hπ.generated.samplable.call])
  -- With finitely many coins, the mean of her sign is `f` up to `2 / 2 ^ κ`.
  have mean (κ) (v) (hv : v ∈ ((π κ).views () ()).support) {t : ℝ} (ht : |t| ≤ 1) :
      |((randomTape (n κ)).ex (fun r => bitSign (out κ (v.1, r))) - f.mean κ v.1) * t| ≤ 2 / 2 ^ κ := by
    have near := f.abs_ex_toTest_sub_le κ v.1
    rw [← draws κ v.1 (Law.mem_support_map.2 ⟨v, hv, rfl⟩) _ le_rfl] at near
    exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ht).trans near)
  -- A predictor for the new protocol is one for the old, which tosses the spare coins.
  let tossing (h : Predictor (View Unit)) : Predictor (View Unit) :=
    ⟨fun κ v => (randomTape (n κ)).bind fun r => h.run κ (v.extend r), by unfold View.extend; efficient [hn.call]⟩
  obtain ⟨α', margin, lt⟩ := exists_between past.margin
  refine ⟨n, _, hπ.drawing hn hout, α', a, b, margin, ?correlation, fun h => ?alice, fun h => ?bob⟩
  case correlation =>
    filter_upwards [past.correlation, (NegligibleOn.div_two_pow 2).eventually_le (sub_pos.2 lt)] with κ large small
    refine le_trans ?_ ((π κ).ex_drawing _ _ fun _ _ x y => bitSign x * bitSign y).ge
    have near := Law.ex_mono_support _ fun v hv => (abs_le.1 (mean κ v hv (abs_bitSign ((π κ).outB v.2)).le)).1
    simp only [Predictor.mean_ofBit, sub_mul, Law.ex_sub, Law.ex_const, Law.ex_mul_const] at large near ⊢
    linarith
  case alice =>
    refine (past.alice (tossing h)).mono (fun κ => le_of_eq ?_) le_rfl
    refine ((π κ).ex_drawing _ _ fun v _ _ y => (h.run κ v).ex fun t => 2 * bitSign y * t.val - t.val ^ 2).trans ?_
    simp only [tossing, Predictor.mean_ofBit, Law.ex_const, Law.ex_bind]
  case bob =>
    have rounding := (NegligibleOn.div_two_pow (I := I) 2).limsupLE.const_mul zero_le_two
    refine ((past.bob (tossing h)).add rounding).mono (fun κ => ?_) (by simp)
    refine ((π κ).ex_drawing _ _ fun _ v x _ => (h.run κ v).ex fun t => 2 * bitSign x * t.val - t.val ^ 2).trans_le ?_
    rw [← sub_le_iff_le_add', ← Law.ex_sub]
    refine (Law.ex_mono_support _ fun v hv => ?_).trans_eq (Law.ex_const _ _)
    have near := (abs_le.1 (mean κ v hv ((tossing h).abs_mean_le κ v.2))).2
    simp only [tossing, Predictor.mean, Law.ex_bind, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const] at near ⊢
    linarith

end OTThreshold
