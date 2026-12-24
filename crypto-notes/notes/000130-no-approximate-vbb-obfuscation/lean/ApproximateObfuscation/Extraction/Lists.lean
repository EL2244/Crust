import ApproximateObfuscation.Extraction.Network
import ApproximateObfuscation.Extraction.Voting
import Shared.Probability.Concentration.Hoeffding

/-!
# No computation is too long (Lemma 4.3)

Each wire is represented by a long list. The paper's lists hold ciphertexts. Ours hold the instructions that produce them, and
an instruction is executed afresh each time that it is drawn. So the six ciphertexts of a new instruction are independent,
their nonces are nearly uniform whatever the lists are, and Hoeffding's inequality suffices where the paper uses McDiarmid's.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {n : ℕ} {K W J : Type} [Fintype W] [Fintype J] [Nonempty J]

/-- A list of instructions for each wire. The positions in a list are the elements of `J`. -/
abbrev Lists (n : ℕ) (W J : Type) : Type := W → J → Instruction n

/-- Fill the list of each wire `w` with independent samples of `μ w`. -/
def fill (J : Type) [Fintype J] (μ : W → Law (Instruction n)) : Law (Lists n W J) := Law.pi fun w => (μ w).iid J

namespace Services

/-- Draw a ciphertext from a list: execute one of its instructions, at random. -/
def draw (C : Services n K) (list : J → Instruction n) : Law (Ciphertext n) := (unif J).bind fun j => C.eval (list j)

/-- One round of the network, on encrypted bits. -/
def round (C : Services n K) (N : Network W) (B : Lists n W J) : Law (Lists n W J) :=
  fill J fun w => gateInstruction (N w).1 (C.draw (B (N w).2.1)) (C.draw (B (N w).2.2))

/-- The lists after `T` rounds, if the first ones are filled from `start`. -/
def compute (C : Services n K) (J : Type) [Fintype J] [Nonempty J] (N : Network W) (start : W → Law (Instruction n)) (T : ℕ) :
    Law (Lists n W J) :=
  (fun μ => μ.bind (C.round N))^[T] (fill J start)

/-- For some wire `w`, the list gives an encryption of the wrong bit with probability above `β`. -/
def Spoiled (C : Services n K) (s : Secrets n) (β : ℝ) (b : W → F2) (B : Lists n W J) : Prop :=
  ∃ w, β < (C.draw (B w)).pr (s.decrypt · ≠ b w)

variable {C : Services n K} {s : Secrets n} {ε β : ℝ}

/-- Long lists are about as good as the distributions that they are filled from. -/
theorem pr_fill_spoiled_le (hε : 0 ≤ ε) {μ : W → Law (Instruction n)} {b : W → F2}
    (h : ∀ w, ((μ w).bind C.eval).pr (s.decrypt · ≠ b w) + ε ≤ β) :
    (fill J μ).pr (C.Spoiled s β b) ≤ Fintype.card W * Real.exp (-(2 * Fintype.card J * ε ^ 2)) := by
  refine Law.pr_exists_le_card_mul_const _ fun w => ?_
  rw [fill, Law.pr_pi_apply (fun w => (μ w).iid J) w fun list => β < (C.draw list).pr (s.decrypt · ≠ b w)]
  have tail := Law.hoeffding_mean_upper J (μ w) (fun q => (C.eval q).pr (s.decrypt · ≠ b w))
    (fun _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩) hε
  refine ((Law.pr_mono _ fun list often => ?_).trans tail).trans_eq (by simp)
  rw [draw, Law.pr_bind, ex_unif] at often
  exact (h w).trans often.le

variable [AddCommGroup K] {k : K}

/-- The nonces that are drawn from any list are fresh. -/
theorem Accurate.carries (h : C.Accurate s k ε) {b : W → F2} {B : Lists n W J} (fine : ¬C.Spoiled s β b B) (w : W) :
    s.Carries ε β (C.draw (B w)) (b w) where
  fresh := (unif J).bind_const (unif (Str n)) ▸ Close.bind (unif J) fun j => h.close_nonce (B w j)
  right := not_lt.1 fun often => fine ⟨w, often⟩

/-- **Lemma 4.3, with its recursion solved.** Even if the first lists have a constant fraction of errors, these die out by a
factor of four in each round, and the error settles at `O(ε)`. Only the length of the lists has to grow with the
computation. -/
theorem Accurate.pr_spoiled_le (h : C.Accurate s k ε) (small : 2760 * ε ≤ 1 / 48) (N : Network W)
    {start : W → Law (Instruction n)} {b : W → F2}
    (loaded : ∀ w, ((start w).bind C.eval).pr (s.decrypt · ≠ b w) ≤ 3 * ε + 1 / 48) (T : ℕ) :
    (C.compute J N start T).pr (C.Spoiled s (2760 * ε + 1 / 48 / 4 ^ T) (N.step^[T] b)) ≤
      (T + 1) * (Fintype.card W * Real.exp (-(2 * Fintype.card J * ε ^ 2))) := by
  have hε := h.nonneg
  induction T with
  | zero => exact (pr_fill_spoiled_le hε (b := b) fun w => by rw [pow_zero]; linarith [loaded w]).trans_eq (by simp)
  | succ T ih =>
    have contract : 2069 * ε + 6 * (2760 * ε + 1 / 48 / 4 ^ T) ^ 2 + ε ≤ 2760 * ε + 1 / 48 / 4 ^ (T + 1) := by
      have pos : (0 : ℝ) ≤ 1 / 48 / 4 ^ T := by positivity
      have le : (1 / 48 / 4 ^ T : ℝ) ≤ 1 / 48 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      rw [pow_succ _ T, ← div_div]
      generalize (1 / 48 / 4 ^ T : ℝ) = old at pos le
      linarith [mul_le_mul_of_nonneg_left (add_le_add small le) (add_nonneg (by positivity : 0 ≤ 2760 * ε) pos)]
    rw [compute, Function.iterate_succ_apply', Function.iterate_succ_apply', Law.pr_bind]
    refine (Law.ex_le_add_pr _ (bad := C.Spoiled s (2760 * ε + 1 / 48 / 4 ^ T) (N.step^[T] b))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (fun _ => Law.pr_le_one _ _) fun B fine =>
        pr_fill_spoiled_le hε fun w => ?_).trans ((add_le_add le_rfl ih).trans_eq (by push_cast; ring))
    exact (add_le_add (h.pr_gate_ne_le _ (h.carries fine _) (h.carries fine _)) le_rfl).trans contract

end Services

end ApproximateObfuscation
