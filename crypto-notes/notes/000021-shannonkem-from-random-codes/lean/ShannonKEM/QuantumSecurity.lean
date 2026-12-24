import ShannonKEM.Quantum.Evaluation.SmallTerms
import ShannonKEM.Quantum.Games.AdvantageToDetection
import ShannonKEM.Quantum.Games.Failures
import ShannonKEM.Quantum.Games.Guessing
import ShannonKEM.Quantum.Games.HybridSteps
import ShannonKEM.Quantum.Games.Seeds
import ShannonKEM.Quantum.Programs.Widen
import ShannonKEM.Quantum.Watching.Forward
/-!
# Security against quantum attackers: the argument

We follow an observer of the attacker through the games of `Quantum/Games/Stages.lean`. Let `t²` be the
probability that key search succeeds with her resources.

1. She cannot find the seeds of the secret key (`seeds_are_hidden`), or a ciphertext that fails to
   decrypt (`failures_are_not_found`). So decapsulation can do without the secret key.
2. If decoding is hard, she notices neither a uniform public key nor a syndrome planted in every slot
   of a challenge (`HybridSteps`).
3. The challenge now fits every message, and she has to search them through the hash chain
   (`planted_advantage`, `planted_detection`).

Each step moves a probability by a small multiple of `t`, and nearly the same holds for its square root. For
a general attacker on one ciphertext we follow her answer, and the bound is `t`. Otherwise we follow the
rare event that she is caught hashing a pre-key, whose probability stays a small multiple of `t²`. One-way
to hiding turns this into a bound on her advantage: `t` if she can only be run forwards, and `t²` if she can
be run backwards. It loses a logarithm, `0.7 y + 4.5` or `1.212 y + 7.7` for `2 ^ y` queries.

Below, `play X f focus real` is the probability that the observer `f` accepts, if the keys are real or
uniform and it is told of queries for the pre-keys in `focus`. `Quantum/Evaluation/Assumption.lean` proves
the second step from the hardness of decoding, and `Quantum/Evaluation/Comparison.lean` goes on from here
to the theorem.
-/
noncomputable section
namespace ShannonKEM.KEM
open Params Watching QuantumLevel
set_option exponentiation.threshold 600
variable {L : QuantumLevel} {X : L.params.Implementation} {S : ℕ} {r : Resources}
  {deep : Bool} {t u v δA δB : ℝ}

/-- What is known about an attacker with the resources `r`. Classical and quantum key search succeed with
the probabilities `u` and `v`. The key steps cost `δA t`, and the slot steps `δB t`. -/
structure Setting (X : L.params.Implementation) (S : ℕ) (deep : Bool) (r : Resources) (u v t δA δB : ℝ) :
    Prop where
  specified : L.IsSpecified
  facts : L.Facts
  few : S ≤ 2 ^ 20
  pos : 0 < t ∧ 0 < δA ∧ 0 < δB
  spends : L.Spends deep r u v
  total : u + v = t ^ 2
  steps : HybridSteps X S r.observed (δA * t) (δB * t)

private theorem roomier {I : QuantumInterface} {In : Type} {E : QuantumProgram I In Unit}
    (h : E.Within r) : E.Within r.watched ∧ E.Within r.halted := by
  have steps := le_trans (Nat.cast_nonneg _) h.steps
  have queries := le_trans (Nat.cast_nonneg _) h.queries
  have depth := le_trans (Nat.cast_nonneg _) h.depth
  constructor <;>
    refine ⟨h.steps.trans ?_, h.asked, h.plainGates.trans ?_, h.queries, h.depth.trans ?_⟩ <;>
    simp only [Resources.watched, Resources.halted] <;> linarith

namespace Setting
variable (h : Setting X S deep r u v t δA δB)
include h

theorem allowance : 1 / 2 ^ 212 ≤ t ^ 2 := by
  have allowance := h.total ▸ h.spends.allowance
  rcases h.specified with rfl | rfl | rfl <;>
    simp only [quantumLevel1, quantumLevel3, quantumLevel5] at allowance <;> linarith

theorem not_tiny : 1 / 2 ^ 106 ≤ t := le_of_sq_le_sq (by linarith [h.allowance]) h.pos.1.le

theorem salts : (S : ℝ) ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 216 := by
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg S) (show (S : ℝ) ≤ 2 ^ 20 by exact_mod_cast h.few) 2]

theorem attacking {E : L.Attacker S} (hE : E.Within r) : IsProgramWithin r.observed (attacking E) :=
  exists_flagged h.specified.ordinary (roomier (roomier hE).1).2

theorem detecting {D : L.Detector S} (hD : D.Within r.watched) :
    IsProgramWithin r.observed (detecting D) :=
  exists_widened h.specified.ordinary (roomier hD).2 _ (by decide)

/-- **Doing without the secret key.** -/
theorem without_secret_key {f : L.Observer S} (hf : IsProgramWithin r.observed f) (focus real) :
    Near (t / 2 ^ 39) (X.realGame (play X f focus real)) (X.freshKeyGame (play X f focus real)) ∧
      |X.freshKeyGame (play X f focus real) - simulatedGame (play X f focus real)| ≤ t ^ 2 / 7500 := by
  have hL := h.specified
  have t0 := h.pos.1
  obtain ⟨seeds, failures, -⟩ := h.spends.small_terms hL
  rw [h.total] at seeds failures
  replace seeds : √(r.observed.work / 2 ^ 370) ≤ t / 2 ^ 40 :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg t])).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨(seeds_are_hidden hL h.facts X hf focus real).mono (by linarith [h.not_tiny]),
    (failures_are_not_found hL h.facts X hf focus real).trans failures⟩

/-- The advantage is almost the same with a uniform public key. -/
theorem advantage_le (t1 : t ≤ 1) {E : L.Attacker S} (hE : E.Within r) :
    X.advantage E.accepts ≤ |uniformKeyGame (play X (KEM.attacking E) .nothing true) -
      uniformKeyGame (play X (KEM.attacking E) .nothing false)| + (2 * δA + 1 / 1000) * t := by
  have each (real) : |X.game E.accepts real - uniformKeyGame (play X (KEM.attacking E) .nothing real)| ≤
      (δA + 1 / 2000) * t := by
    obtain ⟨⟨seeds, -⟩, failures⟩ := h.without_secret_key (h.attacking hE) .nothing real
    have key := (h.steps.key (h.attacking hE) .nothing real).1
    have := mul_le_mul_of_nonneg_left t1 h.pos.1.le
    rw [game_eq_realGame]
    rw [abs_le] at seeds failures key ⊢
    constructor <;> linarith [h.pos.1]
  have one := abs_le.1 (each true)
  have two := abs_le.1 (each false)
  have own := abs_le.1 (le_refl |uniformKeyGame (play X (KEM.attacking E) .nothing true) -
    uniformKeyGame (play X (KEM.attacking E) .nothing false)|)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An event that is rare with a uniform public key is rare in the real game. -/
theorem rare_in_realGame {f : L.Observer S} (hf : IsProgramWithin r.observed f) {focus real} {b : ℝ}
    (b0 : 0 ≤ b) (rare : uniformKeyGame (play X f focus real) ≤ (b * t) ^ 2) :
    X.realGame (play X f focus real) ≤ (1001 / 1000 * (1006 / 1000 * b + 2 * δA) ^ 2 + 1 / 7000) * t ^ 2 := by
  obtain ⟨seeds, failures⟩ := h.without_secret_key hf focus real
  have square {p a : ℝ} (p0 : 0 ≤ p) (h : √p ≤ a) : p ≤ a ^ 2 :=
    (Real.sq_sqrt p0).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2)
  have uniform := (Real.sqrt_le_sqrt rare).trans_eq (Real.sqrt_sq (mul_nonneg b0 h.pos.1.le))
  have simulated := square (a := (1006 / 1000 * b + 2 * δA) * t) (by mean_nonneg hf)
    ((h.steps.key hf focus real).2.trans (by linarith))
  have fresh := Real.sq_sqrt (show 0 ≤ X.freshKeyGame (play X f focus real) by mean_nonneg hf)
  have nonneg : 0 ≤ X.realGame (play X f focus real) := by
    obtain ⟨μ, mean⟩ := (isGame_realGame (S := S) X).mean
    rw [mean]
    exact μ.ex_nonneg _ fun | none => le_rfl | some st => (play_between hf X focus real st).1
  linarith [square nonneg seeds.sqrt_le, le_of_abs_le failures, sq_nonneg t,
    sq_nonneg (√(X.freshKeyGame (play X f focus real)) - 1000 * (t / 2 ^ 39))]

/-- **She is rarely caught hashing a pre-key.** We plant the slots of one challenge at a time. The
vector of the `S` square roots moves by only `σ = √S` times as much as each of them. -/
theorem rarely_caught {D : L.Detector S} {E : L.Attacker S} {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1)
    (hD : D.Within r.watched) (watches : Watches D E z) (real : Bool) {σ k : ℝ} (t2 : t ≤ 2)
    (hσ : 0 < σ ∧ S ≤ σ ^ 2) (hk : 0 < k ∧ 107 / 100 + 280 * (σ * δB * t) ^ 2 ≤ k ^ 2) :
    uniformKeyGame (play X (KEM.detecting D) .all real) ≤ ((k * L.guess deep + σ * δB) * t) ^ 2 := by
  obtain ⟨⟨t0, -, δB0⟩, ⟨σ0, count⟩, k0, hk⟩ := And.intro h.pos (And.intro hσ hk)
  have g0 := L.guess_pos deep
  have range : 1 / 2 ^ 240 ≤ L.guess deep ^ 2 * t ^ 2 ∧ L.guess deep ^ 2 * t ^ 2 ≤ 1 / 2 ^ 13 := by
    have := h.allowance
    have := pow_le_pow_left₀ t0.le t2 2
    unfold guess; split_ifs <;> constructor <;> linarith
  have guessing : r.watched.chainWork L.params.κ / 2 ^ L.params.m ≤ L.guess deep ^ 2 * t ^ 2 := by
    refine le_trans ?_ (h.total ▸ (h.spends.small_terms h.specified).2.2)
    have := h.spends.nonneg.2.1
    simp only [Resources.chainWork, Resources.observed, Resources.watched, Resources.halted]
    gcongr (_ + 1400 * (min _ (?_ / 194) * _) / _) / _
    linarith [h.spends.depth]
  replace count := mul_le_mul_of_nonneg_right count (sq_nonneg (δB * t))
  have planted : ∑ n, plantedGame n (play X (KEM.detecting D) (.one n) real) ≤ (k * L.guess deep * t) ^ 2 := by
    refine (planted_detection h.specified X h.few D hD watches.silent (guessing.trans range.2) real
      fun g hg n seed ζ x => (h.steps.slots hg .all real n seed ζ x).sqrt_real_le).trans ?_
    have := mul_le_mul guessing (show 106 / 100 + 70 * S * (2 * (δB * t)) ^ 2 ≤ k ^ 2 - 1 / 100 by linarith)
      (by positivity) (by positivity)
    linarith [range.1]
  obtain ⟨μ, mean⟩ := (isGame_uniformKeyGame (P := L.params) (S := S)).mean
  calc _ ≤ ∑ n, uniformKeyGame (play X (KEM.detecting D) (.one n) real) := by
        simp only [mean, ← Law.ex_sum]
        exact μ.ex_mono fun o => by
          cases o; exacts [by simp, watches.play_all_le X hz real _]
    _ ≤ (k * L.guess deep * t + σ * (δB * t)) ^ 2 :=
        sum_le_of_sqrt_le (fun _ => by mean_nonneg h.detecting hD) (fun _ => by mean_nonneg h.detecting hD)
          (fun n => (h.steps.planting (h.detecting hD) (.one n) real n).sqrt_uniform_le) (by positivity)
          (by positivity) planted (by rw [Fintype.card_fin]; linarith)
    _ = _ := by ring

/-! ## The three bounds -/

variable {E : L.Attacker S} (hE : E.Within r)
include hE

/-- **General attackers, one ciphertext.** We follow her answer all the way to the planted game. -/
theorem one_ciphertext (hS : S ≤ 1) (t1 : t ≤ 1) :
    X.advantage E.accepts ≤ (2 * (δA + δB) + 1 / 100) * t := by
  have hL := h.specified
  suffices |uniformKeyGame (play X (KEM.attacking E) .nothing true) -
      uniformKeyGame (play X (KEM.attacking E) .nothing false)| ≤ (2 * δB + 9 / 1000) * t by
    linarith [h.advantage_le t1 hE]
  obtain rfl | rfl : S = 0 ∨ S = 1 := by omega
  · have same : play X (KEM.attacking E) .nothing true = play X (KEM.attacking E) .nothing false :=
      funext fun st => Law.ex_congr _ fun _ => Law.ex_congr _ fun _ =>
        congrArg (fun key => E.accepts _ (st.input X key)) (funext (·.elim0))
    obtain ⟨_, -, _⟩ := h.pos
    rw [same, sub_self, abs_zero]; positivity
  obtain ⟨-, -, guessing⟩ := h.spends.small_terms hL
  have guess : √(r.observed.chainWork L.params.κ / 2 ^ L.params.m) ≤ t / 355 := by
    rw [← Real.sqrt_sq (show 0 ≤ t / 355 by linarith [h.pos.1])]
    refine Real.sqrt_le_sqrt (guessing.trans ?_)
    rw [h.total, QuantumLevel.guess]; split_ifs <;> linarith [sq_nonneg t]
  have planting (real) := abs_le.1 (h.steps.planting (h.attacking hE) .nothing real 0).abs_le
  have last := abs_le.1 (planted_advantage hL X (h.attacking hE))
  rw [abs_le]
  constructor <;> linarith [planting true, planting false, h.not_tiny]

/-- **General attackers, 2^20 ciphertexts.** With a uniform key, she is caught with probability `(b t)²`.
By one-way to hiding in a forward run, her advantage is a logarithm times `b t`. -/
theorem many_ciphertexts (t1 : t ≤ 1) (thin : 1024 * δB * t ≤ 1 / 160) {y : ℕ} (queries : r.queries ≤ 2 ^ y) :
    X.advantage E.accepts ≤
      ((7 / 10 * y + 9 / 2) * (104 / 100 * L.guess deep + 1024 * δB) + 2 * δA + 1 / 500) * t := by
  obtain ⟨t0, -, δB0⟩ := h.pos
  have g0 := L.guess_pos deep
  have g1 : L.guess deep * t ≤ 1 / 355 := by unfold guess; split_ifs <;> linarith
  obtain ⟨μ, pairs⟩ := (isGame_uniformKeyGame (S := S)).exists_pairs X h.specified
  have rare := (pairs E).2 r _ hE fun D z real hz hD watches =>
    h.rarely_caught hz hD watches real (σ := 1024) (k := 104 / 100) (by linarith)
      ⟨by norm_num, by exact_mod_cast h.few⟩
      ⟨by norm_num, by linarith [pow_le_pow_left₀ (by positivity) thin 2]⟩
  linarith [h.advantage_le t1 hE, (pairs E).1, h.salts, h.not_tiny,
    one_way_to_hiding hE queries (by positivity) (by linarith) rare]

omit hE in
/-- In the real game she is caught with probability a small multiple of `t²`. -/
theorem rarely_caught_in_realGame {σ k : ℝ} (hσ : 0 < σ ∧ S ≤ σ ^ 2) (t2 : t ≤ 2)
    (hk : 104 / 100 + 17 * (σ * δB * t) ≤ k)
    (D : L.Detector S) (z : ℝ) (real : Bool) (hz : 0 ≤ z ∧ z ≤ 1) (hD : D.Within r.watched)
    (watches : Watches D E z) : X.realGame (play X (KEM.detecting D) .all real) ≤
      (1001 / 1000 * (1006 / 1000 * (k * L.guess deep + σ * δB) + 2 * δA) ^ 2 + 1 / 7000) * t ^ 2 := by
  obtain ⟨t0, -, δB0⟩ := h.pos
  have g0 := L.guess_pos deep
  have σ0 := hσ.1
  have moved : 0 < σ * δB * t := by positivity
  have k0 : 0 < k := by linarith
  exact h.rare_in_realGame (h.detecting hD) (by positivity) <| h.rarely_caught hz hD watches real t2 hσ
    ⟨k0, by linarith [pow_le_pow_left₀ (by positivity) hk 2, sq_nonneg (σ * δB * t)]⟩

/-- **One-circuit attackers**, on up to `σ²` ciphertexts. Her forward-backward run has four times her chance
at key search. Her advantage is a logarithm times the probability that this run is caught, and no square root
enters. -/
theorem one_circuit {u' v' σ k : ℝ} (both : Setting X S deep r.doubled u' v' (2 * t) δA δB)
    (one : E.IsOneCircuit) (hσ : 0 < σ ∧ S ≤ σ ^ 2) (t1 : t ≤ 1)
    (hk : 104 / 100 + 34 * (σ * δB * t) ≤ k) {y : ℕ} (queries : r.queries ≤ 2 ^ y) :
    X.advantage E.accepts ≤ (1212 / 1000 * y + 77 / 10) *
      ((1001 / 1000 * (1006 / 1000 * (k * L.guess deep + σ * δB) + 2 * δA) ^ 2 + 1 / 7000) * t ^ 2) +
        1 / 2 ^ 216 := by
  obtain ⟨μ, pairs⟩ := (isGame_realGame (S := S) X).exists_pairs X h.specified
  obtain ⟨echo, within, bound⟩ := exists_echo one hE queries
  have moved := mul_pos (mul_pos hσ.1 h.pos.2.2) h.pos.1
  have forward := (pairs E).2 r _ hE (h.rarely_caught_in_realGame (k := k) hσ (by linarith) (by linarith))
  simp only [Implementation.advantage, game_eq_realGame]
  refine (pairs E).1.trans (add_le_add (bound μ _ (by positivity) forward ?_) h.salts)
  exact (pairs echo).2 _ _ within fun D z real hz hD watches =>
    (both.rarely_caught_in_realGame (k := k) hσ (by linarith) (by linarith) D z real hz hD watches).trans_eq
      (by ring)

end Setting
end ShannonKEM.KEM
