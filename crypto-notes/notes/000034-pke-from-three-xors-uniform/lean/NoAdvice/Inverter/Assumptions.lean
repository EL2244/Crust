import NoAdvice.Inverter.Decision
import NoAdvice.Inverter.Training
import NoAdvice.Inverter.UnknownNoise

/-! # Each assumption on a local function makes noisy parities hard

Otherwise the solver, run as an algorithm, would refute it. These are Steps 2 and 3 in the proof of Theorem 6.1. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Filter
open NoisyPredicate (mean Reads)

variable {k d c : ℕ} {m T : ℕ → ℕ} {distinct : Bool}

/-- There are at least n^(1 + 1/d) outputs, for some d. -/
def Stretches (m : ℕ → ℕ) : Prop := ∃ d, ∀ᶠ n in atTop, n ^ (d + 1) ≤ m n ^ d

/-- There are as many outputs as the solvers read. -/
def EnoughOutputs (m : ℕ → ℕ) (k d : ℕ) : Prop :=
  ∀ K, ∃ u₀, ∀ u ≥ u₀, K * (2 ^ u * (2 ^ (u / d)) ^ (2 * k + 5)) ≤ m (2 ^ (u + k))

theorem Stretches.exists_root (h : Stretches m) (k : ℕ) : ∃ d ≥ 2, EnoughOutputs m k d := by
  obtain ⟨d, n₀, long⟩ := h.imp fun _ => eventually_atTop.1
  have pos : 0 < d := Nat.pos_of_ne_zero fun zero => by have := long (n₀ + 2) (by omega); simp [zero] at this
  unfold EnoughOutputs
  generalize 2 * k + 5 = a
  refine ⟨d * (a + 2), le_trans (by omega) (Nat.le_mul_of_pos_left _ pos),
    fun K => ⟨K * (d * (a + 2)) + n₀, fun u large => ?_⟩⟩
  have constant : K ≤ 2 ^ (u / (d * (a + 2))) :=
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by omega)).trans Nat.lt_two_pow_self.le
  have share := Nat.div_mul_le_self u (d * (a + 2))
  generalize u / (d * (a + 2)) = v at constant share
  refine (Nat.mul_le_mul_right _ constant).trans
    ((Nat.pow_le_pow_iff_left pos.ne').1 (le_trans ?_ (long _ (le_trans (by omega) Nat.lt_two_pow_self.le))))
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (k * d), Nat.zero_le (v * d)])

/-! ## The assumptions in working form

The noise comes from a die, and the bounds leave room for eight errors of size 2^(-cu). -/
section
variable {Die : ℕ → Type} [∀ u, Finite (Die u)] [∀ u, Nonempty (Die u)] {D : Type} [Finite D] [Nonempty D]

def KeyHidden (P : ∀ u, V k → Die u → F2) (distinct : Bool) (m : ℕ → ℕ) (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ A : Attack fun v => Outputs (2 ^ v) (m (2 ^ v)) k, ∀ᶠ u in atTop,
    (success (P (u + k)) distinct u (A.run (u + k, T (u + k))) fun w x => Equivalent (P (u + k)) (readBits _ w) x) ≤
      1 - 8 * (1 / 2 ^ (c * u))

def OutputsHidden (P : ∀ u, V k → Die u → F2) (Q : D → F2) (distinct : Bool) (m : ℕ → ℕ) (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ A : Attack fun v => Outputs (2 ^ v) (m (2 ^ v)) k, ∀ᶠ u in atTop,
    (success (P (u + k)) distinct u (A.run (u + k, T (u + k))) fun w _ => w = [true]) -
      (success (fun _ => Q) distinct u (A.run (u + k, T (u + k))) fun w _ => w = [true]) ≤ 1 - 8 * (1 / 2 ^ (c * u))

variable {P : ∀ u, V k → Die u → F2} (outputs : EnoughOutputs m k d) (hT : Regime T)
include outputs hT

/-- A solver that finds the key would refute the search form. -/
theorem KeyHidden.no_solver (hard : HardAgainst (KeyHidden P distinct m c) T) :
    ¬Achievable k d T fun S p => S.FindsKey (P (p.1 + k)) distinct d p := fun achievable => by
  obtain ⟨S, K, solves⟩ := achievable c
  obtain ⟨A, c', runs⟩ := S.exists_attack m c
  obtain ⟨T', hidden, u₁, coins⟩ := hard c'
  obtain ⟨u₂, fails⟩ := eventually_atTop.1 (hidden A)
  obtain ⟨u₃, many⟩ := outputs K
  obtain ⟨u, large, good⟩ := solves (u₁ + u₂ + u₃ + 1)
  obtain ⟨B, enough, imitates⟩ := runs u _ _ (coins (u + k) (by omega)) (by omega)
  obtain ⟨count, wins⟩ := good B ((hT.mono (Nat.le_add_right ..)).trans enough)
  have := ((sub_le_sub_right wins _).trans (imitates _ _ _ (count.trans (many u (by omega))))).trans
    ((Law.pr_mono _ fun _ => And.right).trans (fails u (by omega)))
  linarith [show (0 : ℝ) < 1 / 2 ^ (c * u) by positivity]

/-- A solver that distinguishes would refute the decision form. -/
theorem OutputsHidden.no_solver {Q : D → F2} (hard : HardAgainst (OutputsHidden P Q distinct m c) T) :
    ¬Achievable k d T fun S p => S.Distinguishes (P (p.1 + k)) Q distinct p := fun achievable => by
  obtain ⟨S, K, solves⟩ := achievable c
  obtain ⟨A, c', runs⟩ := S.exists_attack m c
  obtain ⟨T', hidden, u₁, coins⟩ := hard c'
  obtain ⟨u₂, fails⟩ := eventually_atTop.1 (hidden A)
  obtain ⟨u₃, many⟩ := outputs K
  obtain ⟨u, large, good⟩ := solves (u₁ + u₂ + u₃ + 1)
  obtain ⟨B, enough, imitates⟩ := runs u _ _ (coins (u + k) (by omega)) (by omega)
  obtain ⟨count, real, fair⟩ := good B ((hT.mono (Nat.le_add_right ..)).trans enough)
  have few := count.trans (many u (by omega))
  have accepts := imitates (P (u + k)) distinct (fun w _ => w = [true]) few
  have rejects := (sub_le_sub_right (Law.pr_not ..).ge _).trans
    ((imitates (fun _ => Q) distinct (fun w _ => ¬w = [true]) few).trans_eq (Law.pr_not ..))
  have combine {a a' f f' ε : ℝ} (_ : a - ε ≤ a') (_ : 1 - f - ε ≤ 1 - f') (_ : a' - f' ≤ 1 - 8 * ε) (_ : 1 - ε ≤ a)
    (_ : f ≤ ε) (_ : 0 < ε) : False := by linarith
  exact combine accepts rejects (fails u (by omega)) real fair (by positivity)
end

/-! ## The assumptions, one by one -/

variable {D D' : Type} [Finite D] [Nonempty D] [Finite D'] [Nonempty D'] {P : V k → D → F2}

/-- An assumption makes noisy parities hard if it forbids finding the key of some noisy predicate. -/
theorem GivesParities.of_no_solver {Hard} (reads : Reads P) (stretch : Stretches m)
    (forbids : ∀ d T, 2 ≤ d → EnoughOutputs m k d → Regime T → HardAgainst Hard T →
      ¬Achievable k d T (·.FindsKey P distinct d)) : GivesParities Hard := by
  obtain ⟨r, N, _, _, ν, noise, solver⟩ := exists_solver reads
  obtain ⟨d, two, outputs⟩ := stretch.exists_root k
  exact ⟨r, N, inferInstance, inferInstance, ν, d, by omega, noise, fun T hT hard =>
    Classical.byContradiction fun easy => forbids d T two outputs hT hard (solver distinct d T two hT easy)⟩

theorem KeyHidden.givesParities (reads : Reads P) (stretch : Stretches m) :
    GivesParities (KeyHidden (fun _ => P) distinct m c) :=
  .of_no_solver (distinct := distinct) reads stretch fun _ _ _ => KeyHidden.no_solver (P := fun _ => P)

theorem OutputsHidden.givesParities (reads : Reads P) (Q : D' → F2) (stretch : Stretches m) :
    GivesParities (OutputsHidden (fun _ => P) Q distinct m c) :=
  .of_no_solver (distinct := distinct) reads stretch fun _ _ two outputs hT hard finds =>
    OutputsHidden.no_solver (P := fun _ => P) outputs hT hard (finds.distinguishes Q reads two)

/-- Some die has a noise rate between μ and 1/2. -/
theorem exists_die_above {μ : ℝ} (below : μ < 1 / 2) :
    ∃ (N : ℕ) (ν : Fin (N + 1) → F2), noiseRate ν < 1 / 2 ∧ μ ≤ noiseRate ν := by
  obtain ⟨N, small⟩ := exists_nat_one_div_lt (sub_pos.2 below)
  have pos : (0 : ℝ) < 1 / (N + 1) := by positivity
  have rate : (noiseRate fun t : Fin (2 * N + 1 + 1) => if t.val < N then 1 else 0) = 1 / 2 - 1 / (N + 1) / 2 :=
    (pr_die (by omega)).trans (by push_cast; field_simp; ring)
  exact ⟨_, _, rate.trans_lt (by linarith), le_of_le_of_eq (by linarith) rate.symm⟩

/-- Noise at unknown rates is filled up to one known rate. -/
theorem withNoise_givesParities {Die : ℕ → Type} [∀ u, Finite (Die u)] [∀ u, Nonempty (Die u)] {f : V k → F2}
    {ν : ∀ u, Die u → F2} {μ : ℝ} (varies : ∃ z z', f z ≠ f z') (below : μ < 1 / 2) (le : ∀ u, noiseRate (ν u) ≤ μ)
    (stretch : Stretches m) : GivesParities (KeyHidden (fun u => withNoise f (ν u)) distinct m c) ∧
      ∀ Q : D → F2, noiseRate Q = 1 / 2 →
        GivesParities (OutputsHidden (fun u => withNoise f (ν u)) Q distinct m c) := by
  obtain ⟨N, ν', low, above⟩ := exists_die_above below
  replace le (u) := (le u).trans above
  have reads : Reads (withNoise f ν') := varies.imp fun z => Exists.imp fun z' => mt (mean_withNoise_eq_iff low z z').1
  refine ⟨?_, fun Q fair => ?_⟩ <;>
    refine .of_no_solver (distinct := distinct) reads stretch fun d T two outputs hT hard finds => ?_
  · exact KeyHidden.no_solver outputs hT hard (finds.findsKey_of_less_noise reads le low two)
  · exact OutputsHidden.no_solver outputs hT hard
      ((finds.distinguishes Q reads two).distinguishes_of_less_noise fair le low (by omega))

end NoAdvice
