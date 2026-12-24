import ShannonKEM.Quantum.Solver.AllScales
import ShannonKEM.Quantum.Solver.AllSteps
/-!
# The square-root bounds for a key and for the slots

The bound for one step and the two hybrid arguments, in the terms of the scheme. A step that tests a single
guess has the size `Θ`, and all steps together the size `loss Θ`.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum
variable {P : Params} {p : SD} {c w : ℕ} {l : Layers} {scales : List (ℕ × ℚ)} {N Θ d : ℝ} {θ : ℚ}

/-- The number of secret vectors. -/
abbrev secrets (P : Params) : ℕ := (P.k + P.k).choose P.t

theorem card_secret : Fintype.card (Sparse (Fin P.k ⊕ Fin P.k) P.t) = secrets P := by
  rw [card_sparse, Fintype.card_sum, Fintype.card_fin]

theorem uniformVectors_eq [Nonempty (Sparse (Fin P.k ⊕ Fin P.k) P.t)] (ℓ : ℕ) :
    P.uniformVectors ℓ = sparseVectors (Fin P.k) (Fin ℓ) P.t := by
  simp only [Params.uniformVectors, hammingNorm_eq_card_ones]
  rw [unif_cond_eq_law]
  rfl

/-- The key steps lose at most the factor `loss`, if `Θ ≤ cap`. -/
abbrev KeyLoss (P : Params) (l : Layers) (cap loss : ℚ) : Prop :=
  0 ≤ l.K ∧ 0 ≤ l.e ∧ 0 ≤ loss ∧ 1011 / 1000 * P.ℓA * (l.k + l.K * cap) ≤ loss ∧
    P.ℓA * l.e ≤ (99 / 100 * loss) ^ 2

theorem keySteps {e : ℕ} {loss : ℚ} (sizes : p.t = P.t ∧ P.t ≤ P.k + P.k ∧ P.k + P.ℓA ≤ 2 ^ 19)
    (paid : PaysFor p P.k 0 e c P.k (secrets P) 262144 w l scales N (Θ ^ 2 * secrets P))
    (suit : l.Suit θ) (losses : KeyLoss P l θ loss) (Θ0 : 0 ≤ Θ) (small : Θ ≤ θ) (total : loss * Θ ≤ d) :
    P.KeySteps p w scales N d := by
  intro test μ mem hard dense real uniform
  obtain ⟨weight, short, few⟩ := sizes
  have : Nonempty (Sparse (Fin P.k ⊕ Fin P.k) P.t) :=
    Fintype.card_pos_iff.1 (card_secret.symm ▸ Nat.choose_pos short)
  -- The test's input as a family of columns: those of `A`, and then the vectors.
  let place : P.KeyData → (Fin P.k ⊕ Fin P.ℓA) × (Fin P.k ⊕ Fin 0) :=
    (fun x => (inl x.2, inl x.1)) ⧺ fun x => (inr x.1, inl x.2)
  let test' (M : Fin P.k ⊕ Fin P.ℓA → Bits (Fin P.k ⊕ Fin 0)) := test fun b => M (place b).1 (place b).2
  have is_real : onSyndromes test' μ = real := by
    refine (ex_of_inverse (fun (A : Table (Fin P.k) (Fin P.k)) r => (A · r) ⧺ (0 : Bits (Fin 0)))
      (fun C c r => C r (inl c)) (fun _ => rfl)
      (fun C => by funext r i; rcases i with _ | i; exacts [rfl, i.elim0])
      _).trans ((unif _).ex_congr fun A => μ.ex_congr fun e => congrArg test ?_)
    funext b
    rcases b with _ | ⟨i, r⟩
    · rfl
    · simp [place, syn, combine_apply]
  have is_uniform : (unif _).ex test' = uniform :=
    (ex_of_inverse (fun (M : Fin P.k ⊕ Fin P.ℓA → Bits (Fin P.k ⊕ Fin 0)) b => M (place b).1 (place b).2)
      (fun x l => (fun r => x (l.elim (fun j => inl (r, j)) fun i => inr (i, r))) ⧺ 0)
      (fun M => by funext l i; rcases i with _ | i; exacts [by cases l <;> rfl, i.elim0])
      (fun x => by funext b; cases b <;> rfl) test).symm
  rw [show P.keyCell = fun b => cellOf 262144 (place b).1 (finSumFinEquiv (place b).2) from
    funext fun b => by cases b <;> rfl] at hard
  have bound := stepBound (e := e) (c := c) (columns := Fintype.card (Fin P.k)) (least := secrets P)
    (most := secrets P) mem (by rwa [Fintype.card_fin]) suit
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Θ0 small 2) (Nat.cast_nonneg _))
    (by simpa using few) place hard
  rw [weight] at bound
  have density (φ : _ → ℝ) (φ0 : ∀ e, 0 ≤ φ e) :
      μ.ex φ ≤ 1011 / 1000 * (sparseVectors (Fin P.k) (Fin P.ℓA) P.t).ex φ := by
    rw [← uniformVectors_eq, μ.ex_eq_sum_mass, Law.ex_eq_sum_mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by linarith [mul_le_mul_of_nonneg_right (dense e) (φ0 e)]
  simp only [KeyLoss, ← Rat.cast_le (K := ℝ)] at losses
  push_cast at losses
  obtain ⟨K0, e0, loss0, main, second⟩ := losses
  have below := key_steps (test := test') (fun _ => mem _) card_secret bound
  have linear := key_steps_of_density (test := test') (fun _ => mem _) card_secret bound (by norm_num) density
  have count : (secrets P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos short).ne'
  simp only [is_uniform, is_real, Fintype.card_fin, mul_div_cancel_right₀ _ count, Real.sqrt_sq Θ0]
    at below linear
  replace below := below (by positivity)
  have roots := below.sqrt_le_add (g := 99 / 100 * loss * Θ) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right second (sq_nonneg Θ)])
  have size : P.ℓA * (1011 / 1000 * (l.k * Θ + l.K * Θ ^ 2)) ≤ loss * Θ := by
    linarith [mul_le_mul_of_nonneg_right main Θ0, mul_le_mul_of_nonneg_left small
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg P.ℓA) K0) Θ0)]
  -- A rare event is at most 1.011 times as likely as with uniform vectors.
  have root : √real ≤ 1006 / 1000 * √(onSyndromes test' (sparseVectors (Fin P.k) (Fin P.ℓA) P.t)) := by
    have nonneg e := (hybrid_mem (test := test') (fun _ => mem _) Finset.univ e).1
    have := density _ nonneg
    have pos := (sparseVectors (Fin P.k) (Fin P.ℓA) P.t).ex_nonneg _ nonneg
    simp only [hybrid_univ, is_real] at this pos
    exact (Real.sqrt_le_left (by positivity)).2 (by rw [mul_pow, Real.sq_sqrt pos]; linarith)
  exact ⟨linear.trans (size.trans total),
    by linarith only [root, roots, size, total, below.s_nonneg, mul_nonneg loss0 Θ0]⟩

/-- The slot steps lose at most the factor `loss`, if `Θ ≤ cap`. They test between `ρ² + 1` and `q²`
guesses, and `j / 16` bounds the logarithm of this ratio. The second terms of the steps account for `g`. -/
abbrev SlotLoss (P : Params) (l : Layers) (M ρ q j : ℕ) (cap θ g loss : ℚ) : Prop :=
  let S₁ : ℚ := 2 * (q - ρ) + (P.slots - M) / q
  let S₂ : ℚ := 1 / (ρ ^ 2 + 1) + j / 16 + (P.slots - M) / q ^ 2
  (0 ≤ l.k ∧ 0 ≤ l.K ∧ 0 ≤ l.e ∧ 0 ≤ θ ∧ 0 ≤ g ∧ 0 ≤ S₂) ∧ (q ^ 2 : ℚ) ≤ (17 / 16) ^ j * (ρ ^ 2 + 1) ∧
    cap ^ 2 ≤ θ ^ 2 * (ρ ^ 2 + 1) ∧ l.k * S₁ + l.K * cap * S₂ + g ≤ loss ∧
    3 * (l.k + l.K * θ) ^ 2 * S₂ ≤ g ^ 2 ∧ 0 ≤ loss ∧ l.e * S₂ ≤ (loss + g) ^ 2

theorem slotSteps {M ρ q j : ℕ} {cap g loss : ℚ}
    (sizes : p.t = P.t + 1 ∧ P.t ≤ P.k + P.k ∧ P.k + P.slots ≤ 2 ^ 19 ∧
      M + (ρ ^ 2 + 1) = q ^ 2 ∧ M ≤ P.slots)
    (paid : PaysFor p P.k P.ℓA (ρ ^ 2 + 1) c (P.k + (M + 1)) (q ^ 2 * secrets P) 1088 w l scales N
      (Θ ^ 2 * secrets P))
    (suit : l.Suit θ) (losses : SlotLoss P l M ρ q j cap θ g loss) (Θ0 : 0 ≤ Θ) (small : Θ ≤ cap)
    (total : loss * Θ ≤ d) : P.SlotSteps p w scales N d := by
  intro test mem hard
  obtain ⟨weight, short, few, guesses, enough⟩ := sizes
  have : Nonempty (Sparse (Fin P.k ⊕ Fin P.k) P.t) :=
    Fintype.card_pos_iff.1 (card_secret.symm ▸ Nat.choose_pos short)
  obtain ⟨L, hL⟩ : ∃ L, P.slots = L := ⟨_, rfl⟩
  simp only [SlotLoss, hL, ← Rat.cast_le (K := ℝ)] at losses
  push_cast at losses
  obtain ⟨⟨k0, K0, e0, θ0, g0, S0⟩, ratio, last, main, fall, rise⟩ := losses
  replace last := (pow_le_pow_left₀ Θ0 small 2).trans last
  -- The test's input as a family of columns: those of `Â`, and then the vectors.
  let place : P.SlotData → (Fin P.k ⊕ Fin P.slots) × (Fin P.k ⊕ Fin P.ℓA) :=
    (fun x => (inl x.2, x.1)) ⧺ fun x => (inr x.1, x.2)
  let test' (M : Fin P.k ⊕ Fin P.slots → Bits (Fin P.k ⊕ Fin P.ℓA)) :=
    test fun b => M (place b).1 (place b).2
  rw [show P.slotCell = fun b => cellOf 1088 (place b).1 (finSumFinEquiv (place b).2) from
    funext fun b => by cases b <;> rfl] at hard
  have bound := stepBound (least := (ρ ^ 2 + 1) * secrets P) mem paid suit
    (by push_cast; linarith [mul_le_mul_of_nonneg_right last (Nat.cast_nonneg (α := ℝ) (secrets P))])
    (by simpa only [Fintype.card_sum, Fintype.card_fin] using few) place hard
  have alike := slot_steps_alike (test := test') (fun _ => mem _) card_secret
    (Fintype.card_fin (ρ ^ 2 + 1)) guesses (by rwa [Fintype.card_fin]) ratio ⟨k0, K0, e0, Θ0, θ0, g0⟩ last
    (S₁ := 2 * (q - ρ) + (L - M) / q) (by rw [Fintype.card_fin, hL]) (by rw [Fintype.card_fin, hL])
    (by linarith only [main, mul_le_mul_of_nonneg_left small (mul_nonneg K0 S0)]) fall rise
    (by rw [Fintype.card_fin, Fintype.card_fin, guesses, ← weight]; exact bound)
  have is_real : onSyndromes test' (P.uniformVectors P.slots) =
      (unif (Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k))).ex fun C => (P.uniformVectors P.slots).ex fun e =>
        test ((fun (r, c) => C r c) ⧺ fun (s, r) => syndrome (.of C) (e s) r) := by
    refine (ex_of_inverse (fun (C : Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k)) j r => C r j)
      (fun C r j => C j r) (fun _ => rfl) (fun _ => rfl) _).trans
      ((unif _).ex_congr fun C => Law.ex_congr _ fun e => congrArg test ?_)
    funext b
    rcases b with _ | ⟨s, r⟩
    · rfl
    · simp [place, syn, syndrome, combine_apply, Matrix.mulVec]
  have is_uniform : (unif _).ex test' = (unif _).ex test :=
    (ex_of_inverse
      (fun (M : Fin P.k ⊕ Fin P.slots → Bits (Fin P.k ⊕ Fin P.ℓA)) b => M (place b).1 (place b).2)
      (fun x l r => x (l.elim (fun j => inl (r, j)) fun s => inr (s, r)))
      (fun M => by funext l i; cases l <;> rfl) (fun x => by funext b; cases b <;> rfl) test).symm
  rw [← uniformVectors_eq, is_real, is_uniform] at alike
  exact ⟨alike.1.trans total, by linarith only [alike.2, total], by linarith only [alike.3, total]⟩

end ShannonKEM.KEM.Solver
