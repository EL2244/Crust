import EKEX.Sessions.Quantum.Compile
import EKEX.Sessions.Quantum.OneWayToHiding
import EKEX.Sessions.Quantum.Unnoticed

/-! # What a quantum Eve gains from one batch

Her gain is at most a weighted sum, over 161 levels, of the probabilities of detecting a query that contains Bob's string.
For given messages, such a probability cannot be large for many strings: over all strings and levels the weighted sum is
below `20 q²`, about what Grover's search would give. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum Watching

/-- Two geometric series that meet at their largest term. -/
theorem sum_min_inv_le (k : ℕ) {x : ℝ} (pos : 0 < x) : ∑ i ∈ Finset.range k, min (x / 2 ^ i) (x / 2 ^ i)⁻¹ ≤ 3 := by
  suffices h : ∑ i ∈ Finset.range k, min (x / 2 ^ i) (x / 2 ^ i)⁻¹ ≤ if x ≤ 1 then 2 * x else 3 - x⁻¹ by
    refine h.trans ?_
    split_ifs <;> linarith [inv_pos.2 pos]
  induction k generalizing x with
  | zero =>
    rw [Finset.sum_range_zero]
    split_ifs with h
    exacts [by linarith, by linarith [inv_le_one_of_one_le₀ (not_le.1 h).le]]
  | succ k ih =>
    have halve (i : ℕ) : x / 2 ^ (i + 1) = x / 2 / 2 ^ i := by rw [div_div, pow_succ']
    rw [Finset.sum_range_succ', pow_zero, div_one]
    simp only [halve]
    refine (add_le_add (ih (half_pos pos)) le_rfl).trans ?_
    have left := min_le_left x x⁻¹
    have right := min_le_right x x⁻¹
    have double : (x / 2)⁻¹ = 2 * x⁻¹ := by rw [inv_div, div_eq_mul_inv]
    split_ifs with small tiny tiny
    · linarith
    · have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ 2 - x)) (inv_pos.2 pos).le
      have expand : (x - 1) * (2 - x) * x⁻¹ = 3 - x - 2 * x⁻¹ := by field_simp; ring
      linarith
    · linarith
    · linarith

namespace Strategy.Circuit
variable {G : EKEX.GateSet} {In : Type} [Bits In] {n q size : ℕ} {eve : Strategy In n} (E : eve.Circuit G q size)

include E in
/-- In particular she does not notice changes at inputs that she cannot guess (Bennett, Bernstein, Brassard, Vazirani). -/
theorem ordinary {asked : Finset (Fin n)} (asks : ∀ H x, Asks asked (eve H x)) : eve.Ordinary (q + 1) asked := by
  have state (H : Hash) (v : In × Keys n) := (E.program.isUnitary H).isState_mulVec (isState_ket (E.start v))
  refine ⟨fun H x keys => (outcomeProb_nonneg _ _).trans (E.accepts H (x, keys)).ge,
    fun H x keys => (E.accepts H (x, keys)).trans_le ((state _ _).outcomeProb_le_one _),
    fun H x => (asks H x).separable, fun H x => (asks H x).ignores, fun H x keys changed δ δ0 _ rare => ?_⟩
  have near := (E.program.weak_watch (μ := changed) (S := fun H' p => H' p ≠ H p) (H := H) (H' := fun H' => H') rare
    (fun _ _ => not_not.1) zero_le_one le_rfl (fun _ => ket (E.start (x, keys))) (isState_ket (E.start (x, keys))) one_pos
    (by simpa using sq_nonneg δ)).1
  simp only [damping_one, ← norm₂_sq, ← mul_pow] at near
  calc _ ≤ changed.ex fun H' => ‖E.op H' 1 *ᵥ ket (E.start (x, keys)) - E.op H 1 *ᵥ ket (E.start (x, keys))‖₂ :=
        Law.ex_mono _ fun H' => (congrArg abs (congrArg₂ (· - ·) (E.accepts H' (x, keys)) (E.accepts H (x, keys)))).trans_le
          (abs_outcomeProb_sub_le (state _ _) (state _ _) _)
    _ ≤ δ * (1 + 2 * q) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans near)
    _ ≤ _ := by linarith

variable {P : Protocol} (hW : P.runs ≤ 696) (C : Setting P In n)

/-- The probability that measurements at level `i` detect a query that contains `x`, when Eve is shown `v`. -/
def detects (i : ℕ) (x : Fin P.runs → Bool) (H : Hash) (v : In × Keys n) : ℝ :=
  detection (rewound E.op E.out H (damping (stringIn hW · = x) (level i))) (ket (E.start v))

theorem detects_nonneg (i : ℕ) (x : Fin P.runs → Bool) (H : Hash) (v : In × Keys n) : 0 ≤ E.detects hW i x H v :=
  (E.program.rewind E.out).detection_nonneg _ _ (level_nonneg i) (level_le_one i) _

theorem detects_le_one (i : ℕ) (x : Fin P.runs → Bool) (H : Hash) (v : In × Keys n) : E.detects hW i x H v ≤ 1 :=
  (sub_le_self _ (normSq_nonneg _)).trans (normSq_ket _).le

/-- The same in the game, with the tags and the key changed by `f`. -/
def detected (i : ℕ) (f : Block → Block) (m : P.Messages) (x : Fin P.runs → Bool) : ℝ :=
  (unif Hash).ex fun H => E.detects hW i x H (C.view H m (f (H (C.target x))))

theorem detected_eq (i : ℕ) (f : Block → Block) (m : P.Messages) (x : Fin P.runs → Bool) : E.detected hW C i f m x =
    (unif Hash).ex fun H => (unif Block).ex fun y => E.detects hW i x (update H (C.target x) y) (C.view H m (f y)) := by
  rw [detected, ex_reprogram (C.target x)]
  simp only [Setting.view_update, update_self]

/-- Eve gains no more than the weighted chance that a query at Bob's string is detected. -/
theorem abs_gain_le (m : P.Messages) (x : Fin P.runs → Bool) : |C.gain eve m x| ≤ (unif Key).ex fun k =>
    ∑ i ∈ Finset.range (160 + 1), levelWeight i * (E.detected hW C i (fun y => y) m x + E.detected hW C i (·.withKey k) m x) +
      2 * q / 2 ^ 160 := by
  have random (i : ℕ) : ((unif Key).ex fun k => E.detected hW C i (·.withKey k) m x) =
      (unif Hash).ex fun H => (unif Block).ex fun y => (unif Key).ex fun k =>
        E.detects hW i x (update H (C.target x) (y.withKey k)) (C.view H m y) := by
    simp only [detected_eq]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun H => (Law.ex_comm _ _ _).trans ((Block.ex_swap_key _).symm.trans ?_)
    simp only [Block.withKey_withKey_key]
  rw [C.gain_eq]
  calc _ ≤ (unif Hash).ex fun H => (unif Block).ex fun y => (unif Key).ex fun k =>
          ∑ i ∈ Finset.range (160 + 1), levelWeight i * (E.detects hW i x (update H (C.target x) y) (C.view H m y) +
            E.detects hW i x (update H (C.target x) (y.withKey k)) (C.view H m y)) + 2 * q / 2 ^ 160 := by
        refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun H => (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun y =>
          (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun k => ?_)))
        rw [E.accepts, E.accepts]
        refine E.program.one_way_to_hiding _ (stringIn hW · = x) E.out (fun p other => ?_) (isState_ket _) 160
        have ne : p ≠ C.target x := fun e => other (e ▸ stringIn_keyInput hW _ _ x)
        rw [update_of_ne ne, update_of_ne ne]
    _ = _ := by
        simp only [Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_const, random]
        simp only [detected_eq]

/-- The bound on the sum of `detected i` over all strings, for at most `Q` queries. -/
def grover (Q : ℝ) (i : ℕ) : ℝ := (1 + level i) * (93 / 10 * Q ^ 2 * min (29 / 25 * Q / 2 ^ i) (29 / 25 * Q / 2 ^ i)⁻¹)

/-- At one level, the sum over all strings is at most what Grover's search would give. -/
theorem sum_detects_le {Q : ℝ} (few : q ≤ Q) (many : 1000 ≤ Q) (i : ℕ) (H : Hash) (y : Block) (v : In × Keys n) :
    ∑ x, E.detects hW i x (update H (C.target x) y) v ≤ grover Q i := by
  have Q0 : 0 < Q := by linarith
  have N0 : (0 : ℝ) < Fintype.card (Fin P.runs → Bool) := Nat.cast_pos.2 Fintype.card_pos
  have agree (x : Fin P.runs → Bool) (p : Block) (other : ¬stringIn hW p = x) : update H (C.target x) y p = H p := by
    have ne : p ≠ C.target x := fun e => other (by rw [e, Setting.target, stringIn_keyInput])
    rw [update_of_ne ne]
  obtain ⟨strong, weak⟩ := (E.program.rewind E.out).ex_detection_le (μ := unif (Fin P.runs → Bool))
    (S := fun x p => stringIn hW p = x) (H := H) (H' := fun x => update H (C.target x) y)
    (fun p => ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq (stringIn hW p))).le)
    agree (level_nonneg i) (level_le_one i) (isState_ket (E.start v))
  rw [sum_eq_card_mul_ex_unif]
  unfold detects grover
  generalize Law.ex (unif (Fin P.runs → Bool)) _ = F at strong weak ⊢
  generalize (Fintype.card (Fin P.runs → Bool) : ℝ) = N at N0 strong weak ⊢
  have r0 : 0 ≤ 1 + level i := by linarith [level_nonneg i]
  obtain ⟨ε, ε0, hε, hx⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 - level i = ε ∧ 29 / 25 * Q / 2 ^ i = 29 / 25 * Q * ε :=
    ⟨1 / 2 ^ i, by positivity, sub_sub_cancel _ _, by ring⟩
  rw [Nat.cast_add] at strong weak
  rw [hx]
  rcases min_choice (29 / 25 * Q * ε) (29 / 25 * Q * ε)⁻¹ with h | h <;> rw [h]
  · have cube : (1 + 2 * (q + q) : ℝ) ^ 3 ≤ (4001 / 1000 * Q) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc N * F ≤ _ := mul_le_mul_of_nonneg_left weak N0.le
      _ = (1 + level i) * ε * (((1 + 2 * (q + q)) ^ 3 - 1) / 6) := by rw [← hε]; field_simp; ring
      _ ≤ (1 + level i) * ε * (93 / 10 * (29 / 25) * Q ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [cube, pow_pos Q0 3]) (by positivity)
      _ = _ := by ring
  · rw [hε, ← le_div_iff₀' ε0] at strong
    calc N * F ≤ _ := mul_le_mul_of_nonneg_left strong N0.le
      _ = (1 + level i) / ε * (4 * (q + q)) := by field_simp
      _ ≤ (1 + level i) / ε * (93 / 10 / (29 / 25) * Q) := mul_le_mul_of_nonneg_left (by linarith only [few, Q0]) (by positivity)
      _ = _ := by field_simp

/-- Suppose that every detection whose probabilities sum to `Γ` over all strings has a mean of at most `a Γ + e` at Bob's. -/
theorem gain_le {Q a e : ℝ} (few : q ≤ Q) (many : 1000 ≤ Q) (ha : 0 ≤ a) (he : 0 ≤ e)
    (unlikely : ∀ i ≤ 160, ∀ f, IsProj f → ∀ Γ, 0 ≤ Γ → Γ ≤ 20 * Q ^ 2 → (∀ m, ∑ x, E.detected hW C i f m x ≤ Γ) →
      P.onAccepted (E.detected hW C i f) ≤ a * Γ + e) :
    (P.onAccepted fun m x => |C.gain eve m x|) ≤ a * (20 * Q ^ 2) + 114 * e + 2 * Q / 2 ^ 160 := by
  have Q0 : 0 < Q := by linarith
  have each (i : ℕ) (hi : i ≤ 160) (f : Block → Block) (hf : IsProj f) :
      P.onAccepted (E.detected hW C i f) ≤ a * grover Q i + e := by
    have low : 0 ≤ min (29 / 25 * Q / 2 ^ i) (29 / 25 * Q / 2 ^ i)⁻¹ := le_min (by positivity) (by positivity)
    have high : min (29 / 25 * Q / 2 ^ i) (29 / 25 * Q / 2 ^ i)⁻¹ ≤ 1 :=
      min_le_iff.2 ((le_total _ 1).imp_right inv_le_one_of_one_le₀)
    refine unlikely i hi f hf _ (mul_nonneg (by linarith only [level_nonneg i]) (mul_nonneg (by positivity) low)) ?_ fun m => ?_
    · exact (mul_le_mul (by linarith only [level_le_one i] : 1 + level i ≤ 2) (mul_le_of_le_one_right (by positivity) high)
        (mul_nonneg (by positivity) low) (by norm_num)).trans (by linarith only [sq_nonneg Q])
    · simp only [detected_eq, ← Law.ex_sum]
      exact Law.ex_le_const _ fun H => Law.ex_le_const _ fun y => E.sum_detects_le hW C few many i H y _
  refine (P.onAccepted_mono (E.abs_gain_le hW C)).trans ((P.onAccepted_ex _ _).trans_le (Law.ex_le_const _ fun k => ?_))
  refine (P.onAccepted_linear _ levelWeight _ (by positivity)).trans (add_le_add ?_ (by linarith only [few]))
  calc _ ≤ ∑ i ∈ Finset.range (160 + 1),
          (708 / 1000 * (93 / 10) * (a * Q ^ 2) * min (29 / 25 * Q / 2 ^ i) (29 / 25 * Q / 2 ^ i)⁻¹ + 708 / 1000 * e) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ 160 := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
        rw [P.onAccepted_add]
        refine (mul_le_mul_of_nonneg_left (add_le_add (each i hi _ .id) (each i hi _ (Block.isProj_withKey k)))
          (levelWeight_nonneg i)).trans ?_
        unfold grover
        generalize min (29 / 25 * Q / 2 ^ i) _ = t
        linarith only [mul_le_mul_of_nonneg_right (levelWeight_le i) he,
          (by rw [levelWeight_mul] : levelWeight i * (1 + level i) * (a * Q ^ 2 * t) = 354 / 1000 * (a * Q ^ 2 * t))]
    _ ≤ _ := by
        have total := sum_min_inv_le (160 + 1) (by positivity : 0 < 29 / 25 * Q)
        have scale : 0 ≤ a * Q ^ 2 := by positivity
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        generalize ∑ i ∈ Finset.range (160 + 1), min (29 / 25 * Q / 2 ^ i) (29 / 25 * Q / 2 ^ i)⁻¹ = t at total ⊢
        push_cast
        linarith only [mul_le_mul_of_nonneg_left total scale, scale, he]

end Strategy.Circuit
end EKEX
