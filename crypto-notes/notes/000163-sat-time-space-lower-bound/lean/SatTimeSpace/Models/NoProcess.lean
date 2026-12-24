import SatTimeSpace.Models.SmallSpace
import SatTimeSpace.Encodings.LocalEncoding
import SatTimeSpace.Slowdown.Hypothesis
/-!
# No small-space process solves xSAT₀

Sections 7 to 10 refute every `Algorithm c`, a machine with a clock whose description is padded to the
size of its space. This file removes the clock and the padding from that result.
-/
namespace SatTimeSpace

variable {c : ℚ}

/-- A process that is left running after it has halted. -/
theorem Process.Yields.clocked {α Q A β σ : Type} [Enc σ] [Data σ] {M : Process α Q A β σ} {p : α}
    {X : Q → A} {S t : ℕ} {y : β} {C : σ} (h : M.Yields p X S y C t) {tick : Tree → Tree}
    (ticks : ∀ C C' : σ, C' = cond (M.halted p C) C (M.step p C (X (M.ask p C))) → sz C' ≤ S →
      tick (enc C) = enc C') : M.out p (Data.dec (tick^[t] (enc C))) = y := by
  induction t generalizing C with
  | zero => cases h with | halt _ _ out => rwa [Function.iterate_zero_apply, Data.dec_enc]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases h with
    | halt size halted out =>
      rw [ticks C C (by rw [halted]; rfl) size]
      exact ih (.halt size halted out)
    | step _ running rest => exact ticks C _ (by rw [running]; rfl) rest.size_le ▸ ih rest

/-- Run a process for about 2^(c λ) steps, and cut off its configurations if they grow too long. -/
theorem algorithm_of_process (hc : 0 ≤ c)
    {task : Tree × Unary → (Bool × ℕ → Clause) → Bool → ℕ → Prop} (h : SmallSpace task) :
    ∃ W : Algorithm c, ∀ g (la : ℕ) F b, ∀ T ≤ 2 ^ (⌊c * la⌋₊ + 1),
      task (g, ⟨la⟩) (Function.uncurry F) b T → W.answer g la F = b := by
  obtain ⟨σ, _, _, M, S, ⟨_, _, _, _, _⟩, hS, yields⟩ := h
  obtain ⟨K, logarithm⟩ := hS.lg
  obtain ⟨k, power⟩ := hS
  let cut (p : Tree × Unary) (C : σ) : Tree := if sz C ≤ (sz p + 2) ^ k then enc C else .nil
  have cut_le : ∀ p C, sz (cut p C) ≤ (sz p + 2) ^ k := fun p C => by
    dsimp only [cut]
    split
    · exact (Data.sz_eq C).symm.trans_le ‹_›
    · exact Nat.zero_le _
  let W : Algorithm c :=
    { start p := cut p (M.start p)
      ask p C := M.ask p (Data.dec C)
      step p C l := cut p (cond (M.halted p (Data.dec C)) (Data.dec C) (M.step p (Data.dec C) l))
      ans p C := M.out p (Data.dec C)
      clock p := ⌊c * p.2.val⌋₊ + 2 + K * lg p
      size p := (sz p + 2) ^ k
      start_pt := by dsimp only [cut]; pt
      ask_pt := by pt
      step_pt := by dsimp only [cut]; pt
      ans_pt := by pt
      clock_small := by pt
      size_small := by pt
      clock_le := LogLe.of_rat K 2 fun p => by
        push_cast
        linarith [Nat.floor_le (mul_nonneg hc p.2.val.cast_nonneg)]
      start_le _ := cut_le _ _
      step_le _ _ _ := cut_le _ _ }
  refine ⟨W, fun g la F b T fast asked => ?_⟩
  have run := (yields _ _ _ _ asked).mono (t' := 2 ^ (⌊c * la⌋₊ + 2 + K * lg (g, Unary.mk la)))
    (power _) (by
      rw [pow_add, pow_succ]
      exact Nat.mul_le_mul (by have := Nat.two_pow_pos (⌊c * la⌋₊ + 1); omega) (logarithm _).le)
  have start : W.start (g, ⟨la⟩) = enc (M.start (g, ⟨la⟩)) := ite_eq_left run.size_le
  rw [Algorithm.answer, Algorithm.run, start]
  refine run.clocked ?_
  rintro C _ rfl fits
  simp only [W, Data.dec_enc]
  exact ite_eq_left fits

/-- **No process solves xSAT₀ in time 2^(c λ) and space 2^(λ/k)**, for some `k`. The parameter of the
process consists of a program `d`, the space and λ. The number `k` does not depend on the program. -/
theorem NoAlgorithm.no_process (no : NoAlgorithm c) (hc : 0 ≤ c) {δ : Type} [Enc δ] [Data δ]
    {task : δ × Unary × Unary → (Bool × ℕ → Clause) → Bool → ℕ → Prop} (h : SmallSpace task) :
    ∃ k > 0, ∀ d, ¬ ∀ᶠ la in Filter.atTop, ∀ s, 2 ^ la ≤ s ^ k → ∀ F b, PairInstance la F b →
      ∃ T : ℕ, T ≤ (2 : ℝ) ^ (c * la : ℝ) ∧ task (d, ⟨s⟩, ⟨la⟩) (Function.uncurry F) b T := by
  -- A description consists of the program and padding, and its size is the space.
  let unpack (p : Tree × Unary) : δ × Unary × Unary := (Data.dec p.1.left, ⟨sz p.1 + 2⟩, p.2)
  obtain ⟨W, simulates⟩ := algorithm_of_process hc (h.comp unpack (by dsimp only [unpack]; pt))
  obtain ⟨K, L, errs⟩ := no W
  refine ⟨K + 1, K.succ_pos, fun d solves => ?_⟩
  obtain ⟨la₀, solves⟩ := Filter.eventually_atTop.1 solves
  obtain ⟨g, program, long⟩ : ∃ g : Tree, Data.dec g.left = d ∧ L + la₀ ≤ lg g := by
    refine ⟨enc (d, Unary.mk (2 ^ (L + la₀))), Data.dec_enc d, (Nat.le_log2 (by omega)).2 ?_⟩
    have : sz d + 2 ^ (L + la₀) + 1 = sz (enc (d, Unary.mk (2 ^ (L + la₀)))) :=
      Data.sz_eq (d, Unary.mk (2 ^ (L + la₀)))
    omega
  refine errs g (by omega) fun la small large F below b yes no => ?_
  have room : 2 ^ la ≤ (sz g + 2) ^ (K + 1) := calc
    2 ^ la ≤ (2 ^ lg g) ^ (K + 1) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_lg_le g) _
  obtain ⟨T, fast, answers⟩ := solves la (by omega) _ room F b ⟨below, yes, no⟩
  refine simulates g la F b T ?_ (by simpa only [unpack, program] using answers)
  have rounded : (c * la : ℝ) ≤ (⌊c * la⌋₊ + 1 : ℕ) := by
    exact_mod_cast (Nat.lt_floor_add_one (c * la)).le
  have := fast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two rounded)
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

end SatTimeSpace
