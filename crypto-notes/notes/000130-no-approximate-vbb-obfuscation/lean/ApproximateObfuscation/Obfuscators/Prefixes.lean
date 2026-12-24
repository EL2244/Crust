import ApproximateObfuscation.Background.Machines
import ApproximateObfuscation.Background.Strings
import ApproximateObfuscation.Obfuscators.Circuits
import Shared.Complexity.Classes.OracleCalculus

/-!
# A secret that can be guessed from the code rules out obfuscation

This is the argument that the three corollaries share. An obfuscator may often mislead the extractor, so the secret is found
only with a constant probability `c`, and an adversary may report only one bit. For each string `s` of a constant length `j`, let
an adversary report whether the extracted string begins with `s`. If this bit can be simulated, it is uncorrelated with the
secret. Then the extracted string has the right beginning with probability about `2⁻ʲ`, which is less than `c`.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Filter

/-! ## Guessing the secret -/

/-- An efficient algorithm finds the secret with constant probability, given a random circuit whose mean error is at most `ε`. -/
def Family.Guessable (F : Family) (ε : ℝ) : Prop :=
  ∃ (guess : ∀ n, Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) → Law (Str n)) (c : ℝ), PPT guess ∧ 0 < c ∧
    ∀ n (κ : F.Key n) (μ : Law (Netlist _ _)), (μ.ex fun C => distance C.run (F.eval n κ)) ≤ ε →
      c ≤ (μ.bind (guess n)).pr (· = κ.1)

variable {F : Family} {𝒜 : Attackers} {𝒞 : Set AnyCircuit} {ε δ : ℝ}

/-- By Markov's inequality, a constant fraction of the circuits are good enough for the extractor. -/
theorem Family.Extractable.guessable (h : F.Extractable fun _ => δ) (pos : 0 < δ) (lt : ε < δ) : F.Guessable ε := by
  obtain ⟨Ext, fast, finds⟩ := h
  have room : ε / δ < 1 := (div_lt_one pos).2 lt
  refine ⟨Ext, (1 - ε / δ) / 2, fast, by linarith, fun n κ μ mean => ?_⟩
  have half (C) (good : distance (Netlist.run C) (F.eval n κ) ≤ δ) : 1 / 2 ≤ (Ext n C).pr (· = κ.1) := by
    obtain rfl | large := n.eq_zero_or_pos
    · rw [Law.pr_eq_one _ fun _ => Subsingleton.elim _ _]
      norm_num
    · have : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two large)
      linarith [finds n κ C good]
  have each (C) : (1 - distance (Netlist.run C) (F.eval n κ) / δ) / 2 ≤ (Ext n C).pr (· = κ.1) := by
    rcases le_total (distance C.run (F.eval n κ)) δ with good | bad
    · have : 0 ≤ distance C.run (F.eval n κ) / δ := div_nonneg (Law.pr_nonneg _ _) pos.le
      linarith [half C good]
    · linarith [(one_le_div pos).2 bad, (Ext n C).pr_nonneg (· = κ.1)]
  refine le_trans ?_ (μ.ex_mono each)
  simp only [Law.ex_div_const, Law.ex_sub, Law.ex_const]
  linarith [div_le_div_of_nonneg_right mean pos.le]

/-! ## What can be simulated says nothing about the secret -/

/-- The indicator of an event, less its probability. -/
def centered {n : ℕ} (E : Str n → Prop) [DecidablePred E] (w : Str n) : ℝ := (if E w then 1 else 0) - (unif (Str n)).pr E

theorem abs_centered_le {n : ℕ} (E : Str n → Prop) [DecidablePred E] (w : Str n) : |centered E w| ≤ 1 := by
  have := (unif (Str n)).pr_nonneg E
  have := (unif (Str n)).pr_le_one E
  rw [centered, abs_le]
  split_ifs <;> constructor <;> linarith

section
variable {E : ∀ n, Str n → Prop} [∀ n, DecidablePred (E n)]

/-- What an attacker computes from queries is uncorrelated with every efficient property `E` of the secret. This is hiding, for
the distinguisher that accepts if its input has the property and the attacker accepts. -/
theorem Family.Hides.uncorrelated (hides : F.Hides 𝒜) (hE : Efficient fun n w => decide (E n w)) {e : ℕ → Tree} (he : 𝒜.Knows e)
    {S : ∀ n, OracleMachine Unit (Str (F.inputs n)) (Str (F.outputs n))} (hS : OracleMachine.Computed e S) :
    Negligible fun n => (unif (F.Key n)).ex fun κ => centered (E n) κ.1 * (S n).accepts () (F.eval n κ) := by
  let D (n : ℕ) : OracleMachine (Str n) (Str (F.inputs n)) (Str (F.outputs n)) :=
    ⟨(S n).coins, (S n).rounds, fun v => (S n).query ((), v.2), fun v => bif decide (E n v.1) then (S n).output ((), v.2) else 0⟩
  have hD : OracleMachine.Computed e D := by
    obtain ⟨coins, rounds, query, output⟩ := hS
    have hn := he.parameter
    refine ⟨coins, rounds, ?_, .cond (hE.call hn.weaken PTime.var.fst) ?_ (.const 0)⟩ <;> dsimp only [D] <;> ptime
  have accepts (n w O) : (D n).accepts w O = (if E n w then 1 else 0) * (S n).accepts () O := by
    by_cases h : E n w <;> simp [OracleMachine.accepts, OracleMachine.answers, D, h]
  refine (hides D (he.canRun hD)).congr fun n => Eq.symm ?_
  refine (ex_unif_pair _).trans (Law.ex_congr _ fun w => ?_)
  simp only [accepts, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  rw [centered, sub_mul, Law.pr_eq]

/-- So is every probability that can be simulated. -/
theorem Simulable.uncorrelated {p : AnyCircuit → ℝ} (hp : Simulable 𝒜 𝒞 p) (hF : F.IsEfficient) (hides : F.Hides 𝒜)
    (Γ : F.Circuits) (mem : ∀ n κ, Γ.circuit n κ ∈ 𝒞) (hE : Efficient fun n w => decide (E n w)) :
    Negligible fun n => (unif (F.Key n)).ex fun κ => centered (E n) κ.1 * p (Γ.circuit n κ) := by
  obtain ⟨S, ν, hS, small, simulates⟩ := hp
  have inputs := hF.inputs.ptime
  have outputs := hF.outputs.ptime
  have count := Γ.ptime_count
  obtain ⟨e, he, computed⟩ :=
    hS.computed (φ := fun n => (F.inputs n, F.outputs n, F.inputs n + Γ.count n + F.outputs n)) (by ptime)
  have error : Negligible fun n => ν (F.inputs n + Γ.count n + F.outputs n) :=
    small.comp (c := 1) (.of_forall fun n => by have : n ≤ F.inputs n := hF.grows.id_le n; rw [pow_one]; omega)
  have near : Negligible fun n => (unif (F.Key n)).ex fun κ => centered (E n) κ.1 *
      (p (Γ.circuit n κ) - (S (F.inputs n, F.outputs n, F.inputs n + Γ.count n + F.outputs n)).accepts () (F.eval n κ)) := by
    refine error.of_le (.of_forall fun n => Law.abs_ex_le_const _ fun κ => ?_)
    rw [abs_mul, ← Γ.run_gates]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_centered_le ..)).trans (simulates _ (mem n κ))
  refine (near.add (hides.uncorrelated hE he computed)).congr fun n => ?_
  simp only [mul_sub, Law.ex_sub, sub_add_cancel]

end

/-! ## The adversaries -/

/-- An adversary receives nothing but a circuit. It finds `n` from the number of inputs. -/
theorem Family.IsEfficient.exists_adversary (hF : F.IsEfficient)
    {B : ∀ n, Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) → Law F2} (hB : PPT B) :
    ∃ A : AnyCircuit → Law F2, Samplable A ∧ ∀ n C, A ⟨F.inputs n, F.outputs n, C⟩ = B n C := by
  let code (p : Σ n, Netlist (Fin (F.inputs n)) (Fin (F.outputs n))) : Tree := enc (⟨_, _, p.2⟩ : AnyCircuit)
  have given : PTime code fun p => F.inputs p.1 := PTree.self.fst
  have found : PTime code fun p => (⟨p.1, Nat.lt_succ_of_le (hF.grows.id_le p.1)⟩ : Fin (F.inputs p.1 + 1)) :=
    .of_unique (p := fun p i => F.inputs i.val = F.inputs p.1) (.fin given.succ)
      (.eq (hF.inputs.ptime.pull (fun q : Σ _, Fin _ => q.2.val) PTree.self.snd) given.weaken)
      fun p i => hF.grows.injective.eq_iff.trans (by simp [Fin.ext_iff])
  obtain ⟨r, g, hr, hg, eq⟩ := hB.call (e := code) (n := fun p => p.1) (x := fun p => p.2) found.finVal PTree.self.snd.snd
  -- On circuits of other shapes, the same machine is run with a clock.
  obtain ⟨coins, hcoins, same_coins⟩ := hr.exists_on_trees 0
  obtain ⟨output, houtput, same_output⟩ := hg.exists_on_trees 0
  refine ⟨fun C => law fun ρ : Str (coins (enc C)) => output (.node (enc C) (enc ρ)),
    samplable_iff.2 (.law (.cube (hcoins.pull enc .self)) (houtput.pull (ext enc _) .self)), fun n C => ?_⟩
  exact (congrArg (fun k => law fun ρ : Str k => output (.node (code ⟨n, C⟩) (enc ρ))) (same_coins ⟨n, C⟩)).trans
    ((law_congr fun ρ => same_output ⟨⟨n, C⟩, ρ⟩).trans (eq ⟨n, C⟩).symm)

/-- Summed over all beginnings `s`, the correlations say how much better than chance `μ` is at guessing the beginning of `w`. -/
theorem sum_centered_mul {j n : ℕ} (long : j ≤ n) (w : Str n) (μ : Law (Str n)) :
    ∑ s, centered (beginning j · = s) w * μ.pr (beginning j · = s) = μ.pr (beginning j · = beginning j w) - 1 / 2 ^ j := by
  have total : ∑ s, μ.pr (beginning j · = s) = 1 := (μ.map (beginning j)).sum_pr
  simp only [centered, pr_eq_of_unif (law_beginning long), sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, total]
  simp

/-- **No obfuscator handles the circuits of a family whose secret is hidden from queries but can be guessed from code.** -/
theorem Family.Guessable.no_obfuscator (guessable : F.Guessable ε) (hF : F.IsEfficient) (hides : F.Hides 𝒜) (Γ : F.Circuits)
    (mem : ∀ n κ, Γ.circuit n κ ∈ 𝒞) : ¬∃ O, IsObfuscator 𝒜 𝒞 ε O := by
  rintro ⟨O, hO⟩
  obtain ⟨guess, c, fast, pos, finds⟩ := guessable
  obtain ⟨j, chance⟩ : ∃ j : ℕ, (1 / 2 : ℝ) ^ j < c := exists_pow_lt_of_lt_one pos (by norm_num)
  let extracted (n : ℕ) (κ : F.Key n) : Law (Str n) := (O (Γ.circuit n κ)).bind (guess n)
  let correlation (s : Str j) (n : ℕ) : ℝ :=
    (unif (F.Key n)).ex fun κ => centered (beginning j · = s) κ.1 * (extracted n κ).pr (beginning j · = s)
  -- Whether the extracted string begins with `s` can be simulated.
  have small (s : Str j) : Negligible (correlation s) := by
    obtain ⟨A, hA, reports⟩ := hF.exists_adversary (B := fun n C => (guess n C).map fun w => if beginning j w = s then 1 else 0)
      (by efficient [fast.call])
    refine ((hO.blackBox A hA).uncorrelated hF hides Γ mem (E := fun _ w => beginning j w = s)
      (by efficient)).congr fun n => Law.ex_congr _ fun κ => congrArg _ ?_
    simp [extracted, AnyCircuit.inputs, AnyCircuit.outputs, reports]
  -- But the extracted string is often the secret.
  have large (n : ℕ) (long : j ≤ n) : c - (1 / 2) ^ j ≤ ∑ s, correlation s n := by
    rw [← Law.ex_sum, one_div_pow]
    refine Law.const_le_ex _ fun κ => (sub_le_sub_right ?_ _).trans (sum_centered_mul long ..).ge
    exact (finds n κ _ (Γ.run_gates n κ ▸ hO.correct _ (mem n κ))).trans (Law.pr_mono _ fun _ => congrArg _)
  have vanishes : Tendsto (fun n => ∑ s, correlation s n) atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun s _ => small s 0
  linarith [ge_of_tendsto vanishes (eventually_atTop.2 ⟨j, large⟩)]

end ApproximateObfuscation
