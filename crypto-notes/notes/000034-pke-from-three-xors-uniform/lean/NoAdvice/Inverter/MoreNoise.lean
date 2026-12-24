import NoAdvice.Inverter.HardParities
import NoAdvice.Inverter.Solvers
import Foundations.Prob.ClosePi

/-! # Guessing the noise rate

A solver for the noise rate μ also handles a lower rate, if the right amount of noise is added first. That amount is
advice. An algorithm tries all the multiples of 1/(G + 1) below 1, and one of them is close enough. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Finset NoisyPredicate Classical

variable {k : ℕ} {D D' : Type} [Finite D] [Nonempty D] [Finite D'] [Nonempty D'] {distinct : Bool}

def noiseRate (ν : D → F2) : ℝ := (unif D).pr fun t => ν t = 1

/-- The predicate f plus the noise ν. -/
def withNoise (f : V k → F2) (ν : D → F2) (z : V k) (t : D) : F2 := f z + ν t

theorem pr_add_noise (ν : D → F2) (b : F2) :
    ((unif D).pr fun t => b + ν t = 1) = noiseRate ν + (1 - 2 * noiseRate ν) * if b = 1 then 1 else 0 := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · simp [noiseRate]
  · simp only [(by decide : ∀ b : F2, 1 + b = 1 ↔ ¬b = 1), Law.pr_not, ite_true, noiseRate]
    ring

theorem noiseRate_add (ν : D → F2) (ν' : D' → F2) :
    (noiseRate fun t : D × D' => ν t.1 + ν' t.2) = noiseRate ν + (1 - 2 * noiseRate ν) * noiseRate ν' := by
  rw [noiseRate, pr_unif_prod]
  simp only [pr_add_noise]
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, noiseRate, noiseRate]
  ring

theorem mean_withNoise_eq_iff {f : V k → F2} {ν : D → F2} (low : noiseRate ν < 1 / 2) (z z' : V k) :
    mean (withNoise f ν) z = mean (withNoise f ν) z' ↔ f z = f z' := by
  simp only [mean, withNoise, pr_add_noise]
  refine ⟨fun same => ?_, fun same => by rw [same]⟩
  rcases F2.eq_zero_or_one (f z) with h | h <;> rcases F2.eq_zero_or_one (f z') with h' | h' <;>
    simp only [h, h', zero_ne_one, ite_true, ite_false] at same ⊢ <;> exfalso <;> linarith

/-- Bits with nearly the same rate are statistically close. -/
theorem close_bits {ν : D → F2} {ν' : D' → F2} {δ : ℝ} (h : |noiseRate ν - noiseRate ν'| ≤ δ) :
    Close δ (law ν) (law ν') := fun E => by
  obtain ⟨a, s, small, affine⟩ : ∃ a s : ℝ, |s| ≤ 1 ∧ ∀ b, (if E b then 1 else 0) = a + s * if b = 1 then 1 else 0 :=
    ⟨if E 0 then 1 else 0, (if E 1 then 1 else 0) - if E 0 then 1 else 0, by split_ifs <;> simp,
      fun b => by rcases F2.eq_zero_or_one b with rfl | rfl <;> simp⟩
  have linear {D : Type} [Finite D] [Nonempty D] (ν : D → F2) : (law ν).pr E = a + s * noiseRate ν := by
    rw [pr_law, noiseRate, Law.pr_eq, Law.pr_eq]
    simp only [affine]
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
  rw [linear, linear, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) small).trans h

/-- Adding noise at one of the rates g / (G + 1) raises the rate ρ to nearly μ. -/
theorem exists_extra_noise {ρ μ : ℝ} (pos : 0 ≤ ρ) (le : ρ ≤ μ) (low : μ < 1 / 2) (G : ℕ) :
    ∃ g : Fin (G + 1), |ρ + (1 - 2 * ρ) * (g.val / (G + 1 : ℕ)) - μ| ≤ 1 / (G + 1 : ℕ) := by
  have gap : 0 < 1 - 2 * ρ := by linarith
  have steps : (0 : ℝ) < (G + 1 : ℕ) := Nat.cast_pos.2 G.succ_pos
  obtain ⟨x, x₀, x₁, rfl⟩ : ∃ x, 0 ≤ x ∧ x < 1 ∧ μ = ρ + (1 - 2 * ρ) * x := ⟨(μ - ρ) / (1 - 2 * ρ),
    div_nonneg (sub_nonneg.2 le) gap.le, (div_lt_one gap).2 (by linarith), by rw [mul_div_cancel₀ _ gap.ne']; ring⟩
  have scaled := mul_nonneg x₀ steps.le
  refine ⟨⟨⌊x * (G + 1 : ℕ)⌋₊, (Nat.floor_lt scaled).2 ((mul_lt_mul_of_pos_right x₁ steps).trans_eq (one_mul _))⟩, ?_⟩
  have below := (div_le_iff₀ steps).2 (Nat.floor_le scaled)
  have above := (le_div_iff₀ steps).2 (Nat.lt_floor_add_one (x * (G + 1 : ℕ))).le
  rw [add_div] at above
  dsimp only
  generalize (⌊x * (G + 1 : ℕ)⌋₊ / (G + 1 : ℕ) : ℝ) = y at below above
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos gap, abs_of_nonpos (sub_nonpos.2 below)]
  exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)

namespace Solver
variable (S : Solver k) {p : ℕ × ℕ} {G : ℕ} {P : V k → D → F2} {P' : V k → D' → F2} {δ : ℝ}

/-- A small change of the rates changes the success of a solver only a little. -/
theorem success_close (near : ∀ z, |mean P z - mean P' z| ≤ δ) (wins) :
    |S.success P distinct p wins - S.success P' distinct p wins| ≤ Nat.card (S.I p) * δ := by
  have := Fintype.ofFinite (S.I p)
  rw [success, success, pr_unif_prod, pr_unif_prod]
  refine Law.abs_ex_sub_le_const _ fun ξ => ?_
  rw [pr_unif_prod, pr_unif_prod]
  refine Law.abs_ex_sub_le_const _ fun x => ?_
  have one : Close δ (law (output (Edge := Edges distinct _ k) P Subtype.val x))
      (law (output (Edge := Edges distinct _ k) P' Subtype.val x)) := by
    rw [law_prod, law_prod]
    exact Close.bind _ fun a => (close_bits (near fun i => x (a.1 i))).map (a.1, ·)
  have all := Close.pi fun _ : S.I p => one
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at all
  exact all fun y => wins (S.run p (ξ, y)) x

/-- The solver, run after noise at the rate g / (G + 1) has been added to what it reads. -/
def retry (p : ℕ × ℕ) (y : (S.Ξ p × (S.I p → Fin (G + 1))) × (S.I p → (Fin k → Fin (2 ^ (p.1 + k))) × F2))
    (g : Fin (G + 1)) : Word :=
  S.run p (y.1.1, fun i => ((y.2 i).1, (y.2 i).2 + if (y.1.2 i).val < g.val then 1 else 0))

/-- The coins of all the runs, the key, and the positions and dice of the outputs. -/
abbrev Attempts (distinct : Bool) (D : Type) (G : ℕ) (p : ℕ × ℕ) : Type :=
  (S.Ξ p × (S.I p → Fin (G + 1))) × V (2 ^ (p.1 + k)) × (S.I p → Edges distinct (2 ^ (p.1 + k)) k × D)

def attempt (P : V k → D → F2) (ω : S.Attempts distinct D G p) (g : Fin (G + 1)) : Word :=
  S.retry p (ω.1, fun i => output P Subtype.val ω.2.1 (ω.2.2 i)) g

/-- An attempt is nearly a run on any predicate that has nearly the resulting rates. -/
theorem attempt_close (g : Fin (G + 1))
    (near : ∀ z, |mean P z + (1 - 2 * mean P z) * (g.val / (G + 1 : ℕ)) - mean P' z| ≤ δ) (wins : Word → _ → Prop) :
    |((unif (S.Attempts distinct D G p)).pr fun ω => wins (S.attempt P ω g) ω.2.1) - S.success P' distinct p wins| ≤
      Nat.card (S.I p) * δ := by
  have close := S.success_close (distinct := distinct) (P' := P') (δ := δ)
    (P := fun z (t : D × Fin (G + 1)) => P z t.1 + if t.2.val < g.val then 1 else 0) (fun z => by
      have total := noiseRate_add (P z) fun t : Fin (G + 1) => if t.val < g.val then 1 else 0
      rw [show (noiseRate fun t : Fin (G + 1) => _) = _ from pr_die g.2.le] at total
      exact (congrArg (|· - mean P' z|) total).trans_le (near z)) wins
  let σ : S.Attempts distinct D G p ≃
      S.Ξ p × V (2 ^ (p.1 + k)) × (S.I p → Edges distinct (2 ^ (p.1 + k)) k × D × Fin (G + 1)) :=
    ⟨fun ω => (ω.1.1, ω.2.1, fun i => ((ω.2.2 i).1, (ω.2.2 i).2, ω.1.2 i)),
      fun ω => ((ω.1, fun i => (ω.2.2 i).2.2), ω.2.1, fun i => ((ω.2.2 i).1, (ω.2.2 i).2.1)), fun _ => rfl,
      fun _ => rfl⟩
  rwa [success, ← law_bijective σ.bijective, pr_law] at close

/-- **One of the attempts is nearly a run at the rate for which the solver was made.** -/
theorem exists_good_attempt (f : V k → F2) {ν : D → F2} {ν' : D' → F2} (le : noiseRate ν ≤ noiseRate ν')
    (low : noiseRate ν' < 1 / 2) (wins : Word → _ → Prop) : ∃ g, S.success (withNoise f ν') distinct p wins ≤
      ((unif (S.Attempts distinct D G p)).pr fun ω => wins (S.attempt (withNoise f ν) ω g) ω.2.1) +
        Nat.card (S.I p) * (1 / (G + 1 : ℕ)) := by
  obtain ⟨g, near⟩ := exists_extra_noise (ρ := noiseRate ν) (Law.pr_nonneg ..) le low G
  refine ⟨g, sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (S.attempt_close g (fun z => ?_) wins)).2⟩
  simp only [mean, withNoise, pr_add_noise]
  split_ifs
  · exact (congrArg _ (by ring)).trans_le ((abs_neg _).trans_le near)
  · exact (congrArg _ (by ring)).trans_le near

end Solver

variable {d : ℕ} {T : ℕ → ℕ}

/-- Polynomially many guesses are accurate enough, and the solver can be made reliable enough for all of them. -/
theorem Achievable.exists_guesses {Goal} (h : Achievable k d T Goal) (pos : 0 < d) (c : ℕ) :
    ∃ (S : Solver k) (K : ℕ) (G : ℕ × ℕ → ℕ), PTime runCode G ∧
      ∀ u₀, ∃ u ≥ u₀, ∀ B ≥ T u, Nat.card (S.I (u, B)) ≤ K * (2 ^ u * (2 ^ (u / d)) ^ (2 * k + 5)) ∧
        ∃ ε δ : ℝ, Goal S (u, B) ε ∧ 0 ≤ δ ∧ 3 * δ ≤ 1 / 2 ^ (c * u) ∧ ε ≤ δ ∧ (G (u, B) + 1 : ℕ) * ε ≤ δ ∧
          Nat.card (S.I (u, B)) * (1 / (G (u, B) + 1 : ℕ)) ≤ δ ∧ (G (u, B) + 1 : ℕ) * (1 / 2 ^ 2 ^ (u / d)) ≤ δ := by
  obtain ⟨s, hs⟩ : ∃ s, s = c + 2 + (2 * k + 7) := ⟨_, rfl⟩
  obtain ⟨S, K, solves⟩ := h (c + 2 + s)
  obtain ⟨u₁, root⟩ := exists_linear_le_root (c + 2 + s) pos
  refine ⟨S, K, fun p => 2 ^ (s * p.1) - 1, (ptime_runLength.two_pow_mul s).subNat (.const 1), fun u₀ => ?_⟩
  obtain ⟨u, large, good⟩ := solves (u₀ + u₁ + K + 1)
  refine ⟨u, by omega, fun B enough => ?_⟩
  obtain ⟨count, wins⟩ := good B enough
  have few : Nat.card (S.I (u, B)) ≤ 2 ^ ((2 * k + 7) * u) :=
    count.trans <| (Nat.mul_le_mul (le_trans (show K ≤ u by omega) Nat.lt_two_pow_self.le)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (Nat.div_le_self u d)) _))).trans_eq
      (by rw [← pow_mul, ← pow_add, ← pow_add]; exact congrArg _ (by ring))
  refine ⟨count, _, 1 / 2 ^ ((c + 2) * u), wins, by positivity, ?_,
    one_div_two_pow_le (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  · simpa using mul_one_div_two_pow_le (X := 3) (x := 2) (a := c * u) (b := (c + 2) * u) (by decide)
      (by rw [add_mul]; omega)
  dsimp only
  rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  refine ⟨mul_one_div_two_pow_le le_rfl (add_mul ..).ge, ?_, mul_one_div_two_pow_le le_rfl
    ((add_mul ..).ge.trans ((Nat.mul_le_mul_left _ u.le_succ).trans (root u (by omega))))⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_one_div_two_pow_le few (by rw [hs, ← add_mul])

end NoAdvice
