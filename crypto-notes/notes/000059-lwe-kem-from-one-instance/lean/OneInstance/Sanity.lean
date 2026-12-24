import OneInstance.Main
import OneInstance.Sanity.CheapQuantumSolvers
import OneInstance.Sanity.Examples
import OneInstance.Sanity.QuantumCircuits
import OneInstance.Sanity.Unbounded
import OneInstance.Scheme.Decryption
import OneInstance.Solver.Candidates
import OneInstance.Solver.Padding
import OneInstance.Gates.Residues

/-!
# Checks on the definitions

No other result depends on these. Each answers a doubt that a reader of the definitions might have.
-/

namespace OneInstance.Sanity
open Complexity Cryptography Shared.Quantum

/-! ## Can programs compute what they should? -/

/-- Every Boolean circuit is a program, and its cost is its number of gates. -/
theorem circuits_are_programs {X Y : Type} [Bits X] [Bits Y] {f : X → Y} {c : ℕ} : HasCirc f c → HasProgram f c :=
  HasProgram.of_hasCirc

/-- The memory works with computed addresses. A word that is stored at `a` is found at `b` if and only if `b = a`, at the
cost of two accesses. -/
theorem memory_remembers (k w : ℕ) :
    HasProgram (fun ((a, word, b) : Str k × Str w × Str k) => if b = a then word else 0) (2 * (1 + k + w)) :=
  hasProgram_store_load k w

/-- Every program is a quantum program of the same cost. -/
theorem programs_are_quantum_programs {X Y : Type} [Bits X] [Bits Y] {f : X → Y} {c : ℕ} (G : Set QGate) (price : ℕ) :
    HasProgram f c → HasQuantumProgram G price (fun x => .pure (f x)) c :=
  HasProgram.quantum

/-- Measurements follow Born's rule: one Hadamard gate and one measurement toss a fair coin. -/
theorem quantum_coin (price : ℕ) : HasQuantumProgram toffoliHadamard price (fun _ : Unit => unif Bool) (price + price) :=
  hasQuantumProgram_coin price

/-- Every quantum circuit `f` of the shared library is a quantum program, if NOT is among the gates. It pays the price once for
each gate, and once for each bit that goes in or comes out. Boolean circuits may prepare its input and finish its output. -/
theorem quantum_circuits_are_quantum_programs {X Y In Out : Type} [Bits X] [Bits Y] [Fintype In] [DecidableEq In]
    [Fintype Out] {G : Set QGate} (price : ℕ) (flip : QGate.not ∈ G) {f : (In → Bool) → Law (Out → Bool)}
    {prepare : X → In → Bool} {finish : (Out → Bool) → Y} {s a b : ℕ} :
    HasQCircuit G .classical f s → HasCirc prepare a → HasCirc finish b →
    (quantumPrograms G price).Computes (fun x => (f (prepare x)).map finish)
      (price * (Fintype.card In + s + Fintype.card Out) + (a + b)) := by
  intro circuit before after
  have box := (BlackBox.self.comp before).map (g := fun _ => finish) (after.comp_proj IsProj.id.snd)
  simpa only [Nat.one_mul, Nat.zero_add] using quantumPrograms_costsAdd G price (A := f) box
    ⟨.pure f, by simpa [Law.support_pure] using hasQuantumProgram_of_hasQCircuit flip circuit, fun _ => (Law.pure_bind ..).symm⟩

/-! ## Can a reduction hide work? -/

/-- A black-box circuit may encode its state in any way, but this hides no work. With a circuit of `T` gates in the box, the
whole is a distribution on ordinary Boolean circuits, each with at most `runs * T + gates` gates. -/
theorem black_box_hides_no_work {Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] {F : (Q → Law R) → X → Law Y}
    {a : Q → R} {runs gates T : ℕ} (box : BlackBox F runs gates) (inside : HasCirc a T) :
    ∃ μ : Law (X → Y), (∀ g ∈ μ.support, HasCirc g (runs * T + gates)) ∧ ∀ x, F (fun q => .pure (a q)) x = μ.map (· x) :=
  circuits_costsAdd (A := fun q => .pure (a q)) (T := T) box
    ⟨.pure a, by simpa [Law.support_pure] using inside, fun q => (Law.map_pure a (· q)).symm⟩

/-! ## Can the hypotheses be met? -/

/-- `Hard` speaks of distributions on programs, and the paper's assumption of single programs. They say the same. -/
theorem hard_iff_assumption (P : Parameters) (W : ℕ) :
    P.Hard programs W ↔ ∀ g, HasProgram g W → (P.lwe.planted.pr fun (x, s) => g x = s) < 1 / 2 :=
  P.hard_programs_iff W

/-- Nothing that is free in the model, such as wiring, advice or memory, gives the secret away. At a cost of 1000 the
assumption is a theorem. (At the costs that matter, of course, nobody can prove it.) -/
theorem hard_at_small_cost : ∀ P ∈ sets, P.Hard programs 1000 := by
  have sizes : ∀ P ∈ sets, (P.η = 2 ∨ P.η = 3) ∧ 2 * 1000 + 13 + 3 ≤ P.n₀ := by decide
  exact fun P mem => P.hard_of_cheap (sizes P mem).1 (len_Zq ▸ (sizes P mem).2)

/-- The same holds for quantum programs, with any gates at any positive price. -/
theorem quantum_hard_at_small_cost (G : Set QGate) (price : ℕ) (positive : 0 < price) :
    ∀ P ∈ sets, P.Hard (quantumPrograms G price) 1000 := by
  have sizes : ∀ P ∈ sets, (P.η = 2 ∨ P.η = 3) ∧ 2 * 1000 + 13 + 3 ≤ P.n₀ := by decide
  exact fun P mem => P.quantum_hard_of_cheap (sizes P mem).1 G positive (len_Zq ▸ (sizes P mem).2)

/-- The reduction applies to some eavesdropper: with no limit on her cost, she almost always finds the message. -/
theorem some_eavesdropper_succeeds : ∀ P ∈ sets, ∃ E : P.Eavesdropper 1, 1 - 1 / 2 ^ 202 ≤ P.finds E :=
  fun P mem => P.exists_eavesdropper fun keys honest μ => (decryption_succeeds P mem keys honest μ).le

/-- So it also applies to some test: in the smallest set, one of those made from this eavesdropper has a gap of `1 / 64`. -/
theorem some_test_has_a_gap : ∃ D : set₁.Test, √(set₁.p₀ D) + 1 / 64 ≤ √(set₁.p₁ D) := by
  obtain ⟨E, finds⟩ := some_eavesdropper_succeeds set₁ (by simp [sets])
  by_contra! none
  have bound := finds_le_of_gaps (by simp [sets]) E (ε := 1 / 64) (by norm_num) fun i => (none _).le
  have ties : √set₁.ρ ≤ √1.02 := Real.sqrt_le_sqrt (ρ₁_le.trans (by norm_num))
  have small : √1.02 ^ set₁.ℓ * (√((1 : ℕ) / 2 ^ set₁.m) + set₁.ℓ * (1 / 64 : ℝ)) < 0.9 := by numerical
  have large : 0.9 ≤ √(1 - 1 / 2 ^ 202 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  exact absurd (large.trans ((Real.sqrt_le_sqrt finds).trans (bound.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) ties _) (by positivity))))) (not_le.2 small)

/-- The assumption is about cost and not about information: at some cost, a program does find the secret half of the time. -/
theorem not_hard_at_large_cost : ∀ P ∈ sets, ∃ W, ¬P.Hard programs W := by
  intro P mem
  classical
  -- Without a limit on costs, the corollary would contradict the eavesdropper above.
  obtain ⟨E, finds⟩ := some_eavesdropper_succeeds P mem
  let everything : Algorithms := ⟨fun _ _ => True⟩
  have limit : 0 < P.Wmax ∧ P.ρ ≤ 1.06 ∧ √1.06 ^ P.ℓ * (√((1 : ℕ) / 2 ^ P.m) +
      P.ℓ * √(P.Λ * ((0 : ℕ) + 2 * P.m * (1 : ℕ) + 2 * P.G) / P.Wmax)) < √(1 / 2) := by
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    exacts [⟨by decide +kernel, ρ₁_le.trans (by norm_num), by numerical⟩,
      ⟨by decide +kernel, ρ₂_le.trans (by norm_num), by numerical⟩, ⟨by decide +kernel, ρ₃_le.trans (by norm_num), by numerical⟩]
  have easy : ¬P.Hard everything P.Wmax := fun hard => by
    have bound := finding_the_message_for (𝒜 := everything) (fun _ _ => trivial) P mem _ limit.1 le_rfl hard 1 E 0 trivial
    have ties := limit.2.1
    have half : (1 / 2 : ℝ) ≤ P.finds E := le_trans (by norm_num) finds
    exact absurd ((Real.sqrt_le_sqrt half).trans (bound.trans (by gcongr))) (not_le.2 limit.2.2)
  obtain ⟨S, solves⟩ : ∃ S, ¬P.solves S < 1 / 2 := not_forall.1 fun all => easy fun S _ => all S
  exact ⟨_, fun hard => solves (hard S
    ⟨Law.pi S, fun g _ => .of_hasCirc (.table g), fun x => (Law.pi_map_apply S x).symm⟩)⟩

/-! ## Are the distributions those of the paper? -/

/-- The small entries of the smallest instance take the values from `-3` to `3` with probabilities 1, 6, 15, 20, 15, 6 and 1
in 64. -/
theorem centred_binomial_masses (heads : Fin 7) :
    (centredBinomial 3).mass ((heads.val : Zq) - 3) = (![1, 6, 15, 20, 15, 6, 1] heads : ℝ) / 64 := by
  have same : (centredBinomial 3).mass ((heads.val : Zq) - 3) = (binomial (2 * 3) (1 / 2)).mass heads := by
    rw [centredBinomial, Law.mass_map, Law.mass_def]
    refine Law.pr_congr_support _ fun k mem => ⟨fun equal => ?_, by rintro rfl; rfl⟩
    have := le_of_mem_support_binomial mem
    have := congrArg ZMod.val (sub_left_injective equal)
    simp only [ZMod.val_natCast] at this
    omega
  rw [same, mass_binomial (by norm_num) (by norm_num)]
  fin_cases heads <;> norm_num [Nat.choose]

/-- The list `L` has exactly `2n` entries, so `pairOfList` neither drops nor invents any. -/
theorem length_of_L : ∀ P ∈ sets, P.L.length = P.n + P.n := by
  simp only [Parameters.L, List.length_flatMap, List.length_replicate]
  decide +kernel

/-- A uniform secret vector, which is defined by conditioning, is a uniform signed permutation of `L`. -/
theorem uniform_secret_is_a_shuffle (P : Parameters) : P.uniformSecret = law fun σ => shuffle σ (P.pairOfList P.L) :=
  P.uniformSecret_eq

/-! ## Are the numbers those of the paper? -/

/-- In the smallest set, there are at most 437,989 paddings of 136 entries to try. For more than 56% of the instances, one of
them completes the secret and the noise to a secret vector of the scheme (Section 2.2). -/
theorem most_instances_can_be_padded :
    ∃ (candidates : Finset (Fin 136 → Zq)) (order : Fin set₁.n ⊕ Fin set₁.n ≃ (Fin set₁.n₀ ⊕ Fin set₁.r₀) ⊕ Fin 136),
      candidates.card ≤ 437989 ∧
      (0.56 : ℝ) < (set₁.lwe.secret.prod set₁.lwe.error).pr fun (s, e) =>
        ∃ f ∈ candidates, Sum.elim (Sum.elim s e) f ∘ order ∈ set₁.Ω :=
  ⟨paddings layout₁.pad set₁.η, layout₁.columns, layout₁.card_paddings_le.trans_eq nP₁,
    lt_of_lt_of_le (by norm_num) padding_fits₁⟩

/-- The ties in Sample cost a factor below 1.06. -/
theorem ties_cost_little : ∀ P ∈ sets, P.ρ < 1.06 := by
  simp only [sets, List.forall_mem_cons]
  exact ⟨ρ₁_le.trans_lt (by norm_num), ρ₂_le.trans_lt (by norm_num), ρ₃_le.trans_lt (by norm_num), nofun⟩

/-- In the smallest set, the public key has 79,872 bytes without the matrix, and a ciphertext has 80,288. -/
theorem key_and_ciphertext_sizes :
    len (Fin set₁.ℓA → Fin set₁.n → Zq) = 8 * 79872 ∧ len set₁.Ciphertext = 8 * 80288 := by
  simp only [len_fun, len_prod, len_Zq, Fintype.card_fin]
  decide +kernel

end OneInstance.Sanity
