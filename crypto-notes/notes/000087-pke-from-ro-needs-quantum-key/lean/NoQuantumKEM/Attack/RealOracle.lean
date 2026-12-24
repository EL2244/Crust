import NoQuantumKEM.Attack.UniformOracle
import NoQuantumKEM.Reading

/-!
# The attack on the real oracle

The three steps of Section 10. Eve reads a table `D`, sets her pass mark, and decodes as if the rest of the oracle were
uniform. No algorithm with as few queries as hers can tell that it is not.
-/

noncomputable section
namespace NoQuantumKEM
open Finset Shared.Quantum

/-- A random variable has a value that it reaches with probability at least `b`, and exceeds with at most `b`. -/
theorem exists_quantile {α : Type} [Fintype α] (μ : Law α) (f : α → ℝ) {b : ℝ} (pos : 0 < b) (le_one : b ≤ 1) :
    ∃ a, b ≤ μ.pr (f a ≤ f ·) ∧ μ.pr (f a < f ·) ≤ b := by
  classical
  have := μ.nonempty
  obtain ⟨bottom, -, lowest⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨a, reached, highest⟩ := exists_max_image (univ.filter fun a => b ≤ μ.pr (f a ≤ f ·)) f
    ⟨bottom, mem_filter.2 ⟨mem_univ _, by rwa [μ.pr_eq_one fun a => lowest a (mem_univ a)]⟩⟩
  refine ⟨a, (mem_filter.1 reached).2, le_of_not_gt fun often => ?_⟩
  obtain ⟨above, higher⟩ := μ.exists_of_pr_pos (pos.trans often)
  obtain ⟨next, exceeds, least⟩ := exists_min_image (univ.filter (f a < f ·)) f ⟨above, by simpa using higher⟩
  exact not_le.2 (mem_filter.1 exceeds).2 <| highest next <| mem_filter.2
    ⟨mem_univ _, often.le.trans (μ.pr_mono fun z hz => least z (by simpa using hz))⟩

variable {X Y PublicKey Key Ciphertext : Register} {publicKey : (X → Y) → Law PublicKey} {S : ℕ}

/-- **Step 1: the pass mark.** Let `honest pk H` be Alice's own chance of decrypting. For each public key and table
there is a mark that she reaches for a fraction `2⁻ᵏ` of the extensions. It is hardly below her real chance, because a
public key of `S` bits cannot single out the still rarer oracles with which she does better. -/
theorem exists_pass_mark (reveals : RevealsAtMost publicKey S) (T : PublicKey → DecisionTree X Y) (k : ℕ)
    {honest : PublicKey → (X → Y) → ℝ} (bounded : ∀ pk H, honest pk H ∈ Set.Icc 0 1) :
    ∃ mark : PublicKey → Table X Y → ℝ, (∀ pk D, mark pk D ≤ 1) ∧
      (∀ pk D, 1 / 2 ^ k ≤ (unif (X → Y)).pr fun U => mark pk D ≤ honest pk (reprogram D U)) ∧
      (joint publicKey).ex (fun ω => honest ω.1 ω.2) - 2 ^ S / 2 ^ k ≤
        (joint publicKey).ex fun ω => mark ω.1 (leaf (T ω.1) ω.2) := by
  choose G reached exceeded using fun pk D => exists_quantile (unif (X → Y)) (fun U => honest pk (reprogram D U))
    (b := 1 / 2 ^ k) (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))
  let mark (pk : PublicKey) (D : Table X Y) := honest pk (reprogram D (G pk D))
  refine ⟨mark, fun _ _ => (bounded _ _).2, reached, ?_⟩
  have rare := reveals.pr_le_of_rare_in_leaves T (E := fun pk D H => mark pk D < honest pk H) exceeded
  have gap := (joint publicKey).ex_le_add_pr (φ := fun ω => honest ω.1 ω.2 - mark ω.1 (leaf (T ω.1) ω.2))
    (bad := fun ω => mark ω.1 (leaf (T ω.1) ω.2) < honest ω.1 ω.2) le_rfl
    (fun ω => (sub_le_self _ (bounded _ _).1).trans (bounded _ _).2) fun _ h => sub_nonpos.2 (not_lt.1 h)
  rw [Law.ex_sub] at gap
  rw [mul_one_div] at rare
  linarith

/-- **The attack.** After classical queries along the trees `T`, Eve decrypts nearly as often as Alice's secret key. -/
theorem exists_attack [AddCommGroup Y] (p : Parameters) {Witness : PublicKey → Register}
    (E : ∀ pk, Exchange X Y (Witness pk) Key Ciphertext p.n) {secretKey : ∀ pk, (X → Y) → Op (Witness pk)}
    (density : ∀ pk H, IsDensity (secretKey pk H)) (reveals : RevealsAtMost publicKey S)
    (short : ∀ pk, Fintype.card (Witness pk) ≤ 2 ^ S) (hS : 1 ≤ S) (hk : S ≤ p.k) (margin : 6 * 2 ^ S / 2 ^ p.k ≤ p.δ) :
    ∃ (T : PublicKey → DecisionTree X Y) (eve : PublicKey → Table X Y → (X → Y) → Op Ciphertext → Op Key),
      (∀ pk, (T pk).AtMost ⌊p.classicalQueries⌋₊) ∧ (∀ pk D, Costs (eve pk D) p.quantumQueries) ∧
      (joint publicKey).ex (fun ω => (E ω.1).decrypts ω.2 ω.2 (secretKey ω.1 ω.2)) - 8 * p.δ ≤
        (joint publicKey).ex fun ω => agreement ((E ω.1).bob ω.2) (eve ω.1 (leaf (T ω.1) ω.2) ω.2) := by
  -- Eve reads Bob's heavy points, and enough others that the rest of the oracle looks uniform.
  obtain ⟨T, depth, atMost, shallow, mostlyLight, looksUniform⟩ :=
    exists_reading (Q := p.Q) reveals (fun pk => (E pk).areQueryWeights) hS (p.one_le_n.trans (Nat.le_add_right _ _))
      p.δ_pos p.δ_le_one p.θ_pos margin
  -- Step 1: the pass mark.
  obtain ⟨mark, mark_le_one, reached, step₁⟩ :=
    exists_pass_mark reveals T p.k fun pk H => (E pk).decrypts_mem_Icc (density pk H) H H
  -- Step 2: a uniform extension of the table. If a heavy point is left, Eve gives up.
  classical
  have decoder (pk D) : ∃ eve : (X → Y) → Op Ciphertext → Op Key, Costs eve p.quantumQueries ∧
      mark pk D - 2 * p.δ - (if ¬IsLight (E pk).weight p.θ D then 1 else 0) ≤
        (unif (X → Y)).ex fun U => agreement ((E pk).bob (reprogram D U)) (eve (reprogram D U)) := by
    by_cases light : IsLight (E pk).weight p.θ D
    · simpa only [light, not_true_eq_false, ite_false, sub_zero] using
        (E pk).exists_decoder_given ((short pk).trans (Nat.pow_le_pow_right two_pos hk)) light
          ((reached pk D).trans (Law.pr_mono _ fun U h => ⟨_, density _ _, h⟩))
    · have guess := (E pk).isChannel_withKey (density pk 0) 0
      refine ⟨_, (Costs.const guess).mono (Nat.zero_le _), Law.const_le_ex _ fun U => ?_⟩
      rw [ite_eq_left light]
      linarith [(agreement_mem_Icc ((E pk).stateCosts_bob.isDensity (reprogram D U)) guess).1,
        mark_le_one pk D, p.δ_pos]
  choose eve costs success using decoder
  have step₂ := (joint publicKey).ex_mono fun ω => success ω.1 (leaf (T ω.1) ω.2)
  simp only [Law.ex_sub, Law.ex_const, ← Law.pr_eq] at step₂
  -- Step 3: the real oracle. Eve's success is the acceptance probability of an algorithm that plays both Bob and her.
  have step₃ := (abs_le.1 <| looksUniform (fun pk D H => agreement ((E pk).bob H) (eve pk D H))
    fun pk D => isAcceptance_agreement (E pk).stateCosts_bob (costs pk D)).1
  refine ⟨T, eve, fun pk => (atMost pk).mono (Nat.le_floor (shallow.trans ?_)), costs, ?_⟩
  · have := p.δ_pos
    have := p.θ_pos
    rw [Parameters.classicalQueries]
    gcongr
  · rw [mul_div_assoc] at margin
    linarith [p.δ_pos]

end NoQuantumKEM
