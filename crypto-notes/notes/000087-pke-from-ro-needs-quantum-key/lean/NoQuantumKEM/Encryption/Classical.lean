import NoQuantumKEM.Background.AaronsonAmbainis
import NoQuantumKEM.Background.Outputs
import NoQuantumKEM.Definitions.Encryption
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# A classical adversary for classical ciphertexts

If the challenge is a string, then all that matters about an adversary is how often it answers 1 on each string. That is
an acceptance probability, so a decision tree approximates it. The exceptional oracles are so rare that nearly every
oracle is good for all strings at once.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open Cryptography (QueryAlg)
open scoped ComplexOrder

/-- Answering 1 with probability `g` is no better than some deterministic rule that looks only at `g`. -/
theorem exists_rounding {Ω : Type} [Fintype Ω] (μ : Law Ω) (payoff : Ω → ℝ) {g : Ω → ℝ} (h : ∀ ω, g ω ∈ Set.Icc 0 1) :
    ∃ round : ℝ → Bool, μ.ex (fun ω => g ω * payoff ω) ≤ μ.ex fun ω => (if round (g ω) then 1 else 0) * payoff ω := by
  classical
  let round (r : ℝ) : Bool := 0 ≤ μ.ex fun ω => if g ω = r then payoff ω else 0
  have values (ω : Ω) : g ω ∈ univ.image g := mem_image_of_mem g (mem_univ ω)
  refine ⟨round, ?_⟩
  rw [μ.ex_comp_mul values (fun r => r), μ.ex_comp_mul values fun r => if round r then 1 else 0]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hr
  split_ifs with gain
  · exact mul_le_mul_of_nonneg_right (h ω).2 (of_decide_eq_true gain)
  · exact mul_le_mul_of_nonpos_right (h ω).1 (le_of_not_ge fun nonneg => gain (decide_eq_true nonneg))

/-- A state without off-diagonal entries is a mixture of basis states. -/
theorem eq_sum_of_isDiag {R : Type} [Fintype R] [DecidableEq R] {σ : Op R} (hermitian : σ.IsHermitian)
    (diagonal : σ.IsDiag) : σ = ∑ c, (σ c c).re • ketbra (ket c) (ket c) := by
  refine Matrix.ext fun c c' => ?_
  rw [Matrix.sum_apply, Fintype.sum_eq_single c fun _ ne => by simp [ketbra_apply, ket_of_ne ne.symm]]
  obtain rfl | ne := eq_or_ne c' c
  · simpa [ketbra_apply] using (Complex.conj_eq_iff_re.1 (hermitian.apply c' c')).symm
  · simp [diagonal ne.symm, ketbra_apply, ket_of_ne ne]

theorem expectation_false {σ : Op Bool} (h : IsDensity σ) :
    expectation (proj (· = false)) σ = 1 - expectation (proj (· = true)) σ := by
  have total := (isPOVM_proj fun b : Bool => b).sum_expectation σ
  rw [h.re_trace, Fintype.sum_bool] at total
  linarith

/-- A bit and a string of `m` bits are drawn from `ν H`, and the bit is to be guessed from the string. A quantum
algorithm answers 1 on the string `c` with the probability `f c H`. Then decision trees do nearly as well. -/
theorem exists_guessing_trees {X Y C : Register} [AddCommGroup Y] {m q P : ℕ} (ν : (X → Y) → Law (Bool × C))
    (short : Fintype.card C ≤ 2 ^ m) {f : C → (X → Y) → ℝ} (accepts : ∀ c, IsAcceptance (f c) q) (hq : 1 ≤ q)
    (hP : 1 ≤ P) :
    ∃ T : C → QueryAlg X Y Bool, (∀ c, (T c).AtMost (2 ^ 26 * q ^ 5 * (m + P + 2) ^ 3 * P ^ 3)) ∧
      (unif (X → Y)).ex (fun H => (ν H).ex fun z => if z.1 then f z.2 H else 1 - f z.2 H) - 2 * (1 / P) ≤
        (unif (X → Y)).ex fun H => (ν H).pr fun z => (T z.2).run H = z.1 := by
  have P_pos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  -- What is gained by answering 1 on the string `c`.
  let gain (H : X → Y) (c : C) := (ν H).mass (true, c) - (ν H).mass (false, c)
  have guess (H) (g : C → ℝ) : ((ν H).ex fun z => if z.1 then g z.2 else 1 - g z.2) =
      ∑ c, (ν H).mass (false, c) + ∑ c, g c * gain H c := by
    simp [Law.ex_eq_sum_mass, Fintype.sum_prod_type, gain, mul_sub, sum_sub_distrib, mul_comm]
    ring
  have gain_le (H) {g : C → ℝ} {δ : ℝ} (h : ∀ c, |g c| ≤ δ) : ∑ c, g c * gain H c ≤ δ := by
    calc _ = (ν H).ex fun z => if z.1 then g z.2 else -g z.2 := by
          simp [Law.ex_eq_sum_mass, Fintype.sum_prod_type, gain, mul_sub, sum_sub_distrib, mul_comm, ← sub_eq_add_neg]
      _ ≤ δ := (ν H).ex_le_const fun z => by
          split_ifs
          exacts [(le_abs_self _).trans (h _), (neg_le_abs _).trans (h _)]
  choose g depth bounded accurate using fun c => (accepts c).simulation (δ := 1 / P) (k := m + P + 2) hq (by positivity)
    ((div_le_one P_pos).2 (Nat.one_le_cast.2 hP)) (by omega)
  choose round better using fun c => exists_rounding (unif (X → Y)) (gain · c) (bounded c)
  refine ⟨fun c => (g c).map (round c),
    fun c => ((depth c).map _).mono (Nat.floor_le_of_le (le_of_eq (by push_cast; field_simp; norm_num))), ?_⟩
  have rare : (unif (X → Y)).pr (fun H => ∃ c, 1 / P < |f c H - (g c).run H|) ≤ 1 / P := by
    have : (Fintype.card C : ℝ) ≤ 2 ^ m := by exact_mod_cast short
    have : (P : ℝ) ≤ 2 ^ P := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ _ := Law.pr_exists_le_card_mul_const _ accurate
      _ ≤ (2 : ℝ) ^ m * (4 / 2 ^ (m + P + 2)) := by gcongr; norm_num
      _ = 1 / 2 ^ P := by rw [pow_add, pow_add]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have close := (unif (X → Y)).ex_le_add_pr (φ := fun H => ∑ c, (f c H - (g c).run H) * gain H c)
    (bad := fun H => ∃ c, 1 / P < |f c H - (g c).run H|) (c := 1 / P) (by positivity)
    (fun H => gain_le H fun c => Real.dist_le_of_mem_Icc_01 ((accepts c).mem_Icc H) (bounded c H))
    fun H good => gain_le H fun c => le_of_not_gt fun far => good ⟨c, far⟩
  have rounded (H) : ((ν H).pr fun z => ((g z.2).map (round z.2)).run H = z.1) =
      ∑ c, (ν H).mass (false, c) + ∑ c, (if round c ((g c).run H) then 1 else 0) * gain H c := by
    rw [← guess, Law.pr_eq]
    refine Law.ex_congr _ fun ⟨K, c⟩ => ?_
    rw [QueryAlg.run_map]
    cases K <;> cases round c ((g c).run H) <;> simp
  simp only [sub_mul, sum_sub_distrib, Law.ex_sub, Law.ex_sum] at close
  simp only [rounded, fun H => guess H (f · H), Law.ex_add, Law.ex_sum]
  linarith [sum_le_sum fun c (_ : c ∈ univ) => better c]

namespace Encryption

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (E : Encryption Q) {O : Op Q} (hO : IsUnitary O)

include hO in
theorem isDensity_challenge (m : Bool) : IsDensity (E.challenge O m) := by
  have ciphertext (pk) := ((E.enc pk m).isChannel_run hO).isDensity isDensity_unit
  refine isDensity_controlled (fun pk => (ciphertext pk).posSemidef.smul (probOf_nonneg E.gen hO pk)) ?_
  simp only [trace_smul, (ciphertext _).trace_eq_one, ← sum_smul, sum_probOf E.gen hO, one_smul]

/-- The distribution of the challenge, if it is measured. -/
def challengeLaw (m : Bool) : Law E.Challenge := (isPOVM_proj fun c : E.Challenge => c).law (E.isDensity_challenge hO m)

theorem mass_challengeLaw (m : Bool) (c : E.Challenge) : (E.challengeLaw hO m).mass c = (E.challenge O m c c).re := by
  rw [challengeLaw, IsPOVM.mass_law, expectation_proj, sum_ite_eq', ite_eq_left (mem_univ c)]

theorem classicalGuessProb_eq (A : E.Challenge → Bool) :
    E.classicalGuessProb O A = (unif Bool).ex fun m => (E.challengeLaw hO m).pr (A · = m) := by
  simp only [classicalGuessProb, expectation_proj, Law.pr_eq_sum, sum_filter, E.mass_challengeLaw hO]

theorem guessProb_eq (diagonal : E.HasClassicalCiphertexts O) {A : Op E.Challenge → Op Bool} (channel : IsChannel A) :
    E.guessProb O A = (unif Bool).ex fun m => (E.challengeLaw hO m).ex fun c =>
      if m then expectation (proj (· = true)) (A (ketbra (ket c) (ket c)))
      else 1 - expectation (proj (· = true)) (A (ketbra (ket c) (ket c))) := by
  refine Law.ex_congr _ fun m => ?_
  have isDiag : (E.challenge O m).IsDiag := fun c c' ne => show E.challenge O m c c' = 0 by
    rw [challenge, controlled_apply]
    split_ifs with same
    exacts [by simp [diagonal _ m fun h : c.2 = c'.2 => ne (Prod.ext same h)], rfl]
  rw [eq_sum_of_isDiag (E.isDensity_challenge hO m).isHermitian isDiag, channel.hasKraus.map_sum, expectation_sum_right,
    Law.ex_eq_sum_mass]
  refine sum_congr rfl fun c _ => ?_
  rw [channel.hasKraus.map_real_smul, expectation_smul_right, E.mass_challengeLaw hO]
  cases m
  exacts [congrArg _ (expectation_false (channel.isDensity (isState_ket c).isDensity)), rfl]

end

/-- Against classical challenges of `m` bits, decision trees do nearly as well as a quantum adversary. -/
theorem exists_classical_adversary {X Y : Register} [AddCommGroup Y] (E : Encryption (X × Y)) {m q P : ℕ}
    (diagonal : ∀ H, E.HasClassicalCiphertexts (standardOracle H)) (short : Fintype.card E.Challenge ≤ 2 ^ m)
    {A : (X → Y) → Op E.Challenge → Op Bool} (costs : Costs A q) (hq : 1 ≤ q) (hP : 1 ≤ P) :
    ∃ T : E.Challenge → QueryAlg X Y Bool, (∀ c, (T c).AtMost (2 ^ 26 * q ^ 5 * (m + P + 2) ^ 3 * P ^ 3)) ∧
      (unif (X → Y)).ex (fun H => E.guessProb (standardOracle H) (A H)) - 2 * (1 / P) ≤
        (unif (X → Y)).ex fun H => E.classicalGuessProb (standardOracle H) fun c => (T c).run H := by
  have unitary := isUnitary_standardOracle (X := X) (Y := Y)
  obtain ⟨T, depth, close⟩ := exists_guessing_trees
    (fun H => (unif Bool).bind fun m => (E.challengeLaw (unitary H) m).map (m, ·)) short
    (f := fun c H => expectation (proj (· = true)) (A H (ketbra (ket c) (ket c))))
    (fun c => (((StateCosts.const (isState_ket c).isDensity).andThen costs).isAcceptance _).mono (zero_add q).le) hq hP
  refine ⟨T, depth, ?_⟩
  simpa only [fun H => E.guessProb_eq (unitary H) (diagonal H) (costs.isChannel H), E.classicalGuessProb_eq (unitary _),
    Law.ex_bind, Law.ex_map, Law.pr_bind, Law.pr_map] using close

end Encryption

end NoQuantumKEM
