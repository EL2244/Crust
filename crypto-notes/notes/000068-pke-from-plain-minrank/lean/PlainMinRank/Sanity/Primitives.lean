import PlainMinRank.Equivalences
import PlainMinRank.SingleMatrices.Equivalence
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Rank

/-!
# The primitives at their extremes

The three primitives are tied to MinRank in both directions (`Equivalences`), so they can neither hold nor fail for a trivial
reason. This file tests them at their extremes, and the hypotheses of Theorem 24.1, which has no converse.
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter

/-- The constants of the primitives can be chosen so that a planted solution may have a rank above 1. -/
theorem constants_exist : ∃ κ : Constants, 0 < κ.μ - 1 - 2 * κ.γ := ⟨⟨1, 1, 2, 1.6, 0.25, by norm_num⟩, by norm_num⟩

/-- A gate reads the values of the earlier gates: two gates multiply three bits. -/
theorem two_gates_multiply_three_bits (u : Str 3) :
    (⟨fun v => if v = 0 then ((0, ![1, 0, 0], 0), (0, ![0, 1, 0], 0)) else ((0, 0, 1), (0, ![0, 0, 1], 0)), 0, 0⟩ :
      XorAndCircuit 3 2 0).value u 1 = u 0 * u 1 * u 2 := by
  rw [XorAndCircuit.value]
  simp only [Form.eval, dotProduct, Fin.sum_univ_succ]
  simp [XorAndCircuit.value.eq_1 _ u 0, Form.eval, dotProduct, Fin.sum_univ_succ]

/-- The attacker's bits determine the circuit. -/
theorem circuit_is_shown {M g k : ℕ} : Faithful (XorAndCircuit M g k) := ⟨fun C C' same => by
  have : (C.gate, C.hidden, C.label) = (C'.gate, C'.hidden, C'.label) := Faithful.inj same
  cases C; cases C'
  simpa using this⟩

variable (𝒞 : Circuits)

/-- Each kind of circuit can run a Boolean circuit. -/
theorem boolean_of_indist {X : Type} [Bits X] {μ ν : Law X} (s : ℕ) {ε : ℝ} (h : 𝒞.Indist μ ν (9 * s + 2) ε) : μ ≈[s, ε] ν := by
  rcases 𝒞 with _ | ⟨G, hG, advice⟩
  exacts [Cryptography.Indist.mono h (by omega) le_rfl, Shared.Quantum.QIndist.indist hG.contains h le_rfl]

/-- With as many public elements as the space has dimensions, there is a pad without noise. -/
theorem pad_of_full_dimension (K S : ℕ) : 𝒞.HasPad (V := Str K) K {0} S 0 := by
  refine ⟨law fun s : Str K => (fun k => Pi.single k 1, s, 0), fun x hx => ?_, .of_close (.of_eq ?_ le_rfl)⟩
  · obtain ⟨s, rfl⟩ := mem_support_law.1 hx
    rfl
  · have (s : Str K) : codeword (fun k : Fin K => (Pi.single k 1 : Str K)) s = s := by
      ext i
      simp [codeword, Pi.single_apply]
    same_law
    simp [this]

/-- Without public elements and without noise, there is none. -/
theorem no_pad_from_nothing {ε : ℝ} (small : ε < 1 / 2) : ¬𝒞.HasPad (V := F2) 0 {0} 2 ε := by
  rintro ⟨P, noise, h⟩
  have advantage := boolean_of_indist 𝒞 0 h Prod.snd (IsProj.hasCirc (by fun_prop))
  have never : (P.map fun (A, s, E) => (A, codeword A s + E)).pr (·.2 = 1) = 0 :=
    Law.pr_eq_zero_iff.2 fun x hx => by
      obtain ⟨⟨A, s, E⟩, mem, rfl⟩ := Law.mem_support_map.1 hx
      obtain rfl : E = 0 := noise _ mem
      simp [codeword]
  have half : ((P.map fun (A, _, _) => A).prod (unif F2)).pr (·.2 = 1) = 1 / 2 := by
    simp [Law.prod, pr_unif_eq]
  rw [never, half] at advantage
  norm_num at advantage
  linarith

/-- A planted solution is not zero, so the bound on its rank cannot be below 1. -/
theorem no_planted_system_of_rank_zero {μ γ ε : ℝ} {l S : ℕ} (low : μ - 1 - 2 * γ < 0) (pos : 0 < l) :
    ¬𝒞.HasPlantedSystem μ γ l S ε := by
  rintro ⟨P, -, planted⟩
  obtain ⟨H, mem⟩ := P.support_nonempty
  obtain ⟨W, -, corner, rank⟩ := planted H mem
  have one : 0 < W.rank := Matrix.rank_pos_iff.2 fun zero => by simp [zero] at corner
  exact (rank.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos low (Nat.cast_pos.2 pos)))).not_ge
    (Nat.one_le_cast.2 one)

/-- With empty labels, a bit of the key stays hidden outright. -/
theorem hint_without_labels (c S : ℕ) : 𝒞.HasHintingCircuit c 1 0 S 0 := by
  refine ⟨fun τ => .pure (fun _ => τ, ⟨0, (0, 1, 0), 0⟩), fun τ u C mem => ?_, .of_close (.of_eq ?_ le_rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 (Law.support_pure _ ▸ mem))
    simp [Form.eval, dotProduct]
  · exact Law.ext' fun _ => congrArg (Law.ex · _) (law_congr fun _ => Prod.ext rfl (Subsingleton.elim _ _))

/-- Without a key, the circuit shows the bit. -/
theorem no_hint_without_key {c k : ℕ} {ε : ℝ} (pos : 0 < c) (small : ε < 1) : ¬𝒞.HasHintingCircuit c 0 k 2 ε := by
  rintro ⟨P, hides, h⟩
  have advantage := boolean_of_indist 𝒞 0 h (·.1.hidden.1) (IsProj.hasCirc fun _ => .inl ⟨.inl (.inr (.inl (.inl ()))), rfl⟩)
  have shown (τ x) (mem : x ∈ ((P τ).bind fun (u, C) => C.withLabels u).support) : x.1.hidden.1 = τ := by
    obtain ⟨⟨u, C⟩, drawn, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨_, rfl⟩ := mem_support_law.1 mem
    have : IsEmpty (Fin ((0 * k) ^ c / 2)) := ⟨fun v => by simpa [pos.ne'] using v.2⟩
    simpa [Form.eval, dotProduct] using hides τ u C drawn
  rw [Law.pr_eq_zero_iff.2 fun x mem => by simp [shown 0 x mem], Law.pr_eq_one_iff.2 (shown 1)] at advantage
  norm_num at advantage
  linarith

/-- A program that prints a seed as long as its output is a generator outright. -/
theorem generator_of_long_seed (dmin S : ℕ) : 𝒞.HasProgramGenerator dmin 2 (2 ^ dmin) S 0 := by
  have fits : 2 ^ dmin ≤ 2 ^ 2 ^ dmin := Nat.lt_two_pow_self.le
  refine ⟨fits, 1, 1, id, law fun y : Str (2 ^ dmin) =>
    (fun _ y => .of fun _ j => if h : j.1 < 2 ^ dmin then y ⟨j, h⟩ else 0, fun _ => y), by simp, le_rfl,
    Nat.one_le_two_pow, .of_close (.of_eq ?_ le_rfl)⟩
  same_law
  simp

/-- Without a seed, the program shows its output. -/
theorem no_generator_without_seed {L : ℕ} {ε : ℝ} (small : ε < 1 / 2) : ¬𝒞.HasProgramGenerator 0 L 0 11 ε := by
  rintro ⟨fits, m, Q, read, P, -, one, few, h⟩
  obtain rfl : Q = 1 := by omega
  have advantage := boolean_of_indist 𝒞 1 h (fun w => w.1 0 0 0 0 + w.2 0) ⟨1, le_rfl, _, .gate (· + ·) .start
    (.inl ⟨.inl ⟨0, 0, 0, 0, ()⟩, rfl⟩) (.inl ⟨.inr ⟨0, ()⟩, rfl⟩), fun _ => Set.mem_insert _ _⟩
  rw [Law.pr_eq_zero_iff.2, Law.prod, Law.pr_bind, Law.ex_congr _ (ψ := fun _ => 1 / 2), Law.ex_const] at advantage
  · norm_num at advantage
    linarith
  · intro W
    rw [Law.pr_map]
    dsimp only
    generalize W 0 0 0 0 = c
    rw [pr_unif]
    have : (Finset.univ.filter fun y : Str (2 ^ 0) => c + y 0 = 1).card = 1 := by revert c; decide
    rw [this]
    simp
  · intro w mem
    obtain ⟨⟨W, x⟩, -, rfl⟩ := Law.mem_support_map.1 mem
    have : x (read 0) = 0 := Subsingleton.elim _ _
    simp [this, ZModModule.add_self]

/-- The numerical conditions of Theorem 24.1 can be met together, with `dmin = 4ρ (N / B')`. -/
theorem generator_parameters_exist (B C₀ ξ c : ℕ) (hB : 0 < B) (hξ : 0 < ξ) (hc : 0 < c) :
    ∃ L B', 3 ≤ L ∧ 0 < B' ∧ ∀ᶠ N : ℕ in atTop, ∃ d, B * (ξ ^ 48 * L ^ 4 * d) ≤ N ∧ 4 * (48 * c * ξ ^ 2) * (N / B') ≤ d ∧
      (20 * (48 * c * ξ ^ 2)) ^ 2 * N ≤ (4 * (48 * c * ξ ^ 2) * (N / B')) ^ 2 ∧ 1 ≤ N / B' ∧ C₀ * N ≤ (2 ^ (L - 1) - 1) * d := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 48 * c * ξ ^ 2 := ⟨_, rfl⟩
  have ρ_pos : 0 < ρ := hρ ▸ by positivity
  have long : ∀ᶠ L : ℕ in atTop, 3 ≤ L ∧ 4 * (C₀ * (B * ξ ^ 48)) * L ^ 4 + 2 ≤ 2 ^ L := by growth
  obtain ⟨L, three, long⟩ := long.exists
  obtain ⟨T, hT⟩ : ∃ T, T = B * ξ ^ 48 * L ^ 4 := ⟨_, rfl⟩
  have T_pos : 0 < T := hT ▸ by positivity
  -- Take `B' = 4ρT` and `d = N / T`.
  have large : ∀ᶠ u : ℕ in atTop, 25 * (4 * ρ * T * (u + 1)) ≤ u ^ 2 ∧ 1 ≤ u := by growth
  refine ⟨L, 4 * ρ * T, three, by positivity,
    ((Nat.tendsto_div_const_atTop (Nat.mul_pos (Nat.mul_pos four_pos ρ_pos) T_pos).ne').eventually large).mono
      fun N ⟨square, one⟩ => ⟨N / T, ?_, ?_, ?_, one, ?_⟩⟩
  all_goals
    have upper := (Nat.lt_mul_div_succ N (Nat.mul_pos (Nat.mul_pos four_pos ρ_pos) T_pos)).le
    have lower := Nat.mul_div_le N (4 * ρ * T)
    generalize N / (4 * ρ * T) = u at *
  · linarith only [Nat.mul_div_le N T, show B * (ξ ^ 48 * L ^ 4 * (N / T)) = T * (N / T) by rw [hT]; ring]
  · exact hρ ▸ (Nat.le_div_iff_mul_le T_pos).2 (by linarith only [lower])
  · rw [← hρ]
    calc (20 * ρ) ^ 2 * N = 16 * ρ ^ 2 * (25 * N) := by ring
      _ ≤ 16 * ρ ^ 2 * u ^ 2 := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 25 upper).trans square)
      _ = _ := by ring
  · have seed : 2 * (C₀ * T) ≤ 2 ^ (L - 1) - 1 := by
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
      rw [pow_succ 2 L] at long
      rw [Nat.add_sub_cancel, hT]
      exact Nat.le_sub_one_of_lt (by linarith only [long])
    have pos : 1 ≤ N / T := (Nat.le_div_iff_mul_le T_pos).2
      (by linarith only [lower, Nat.mul_le_mul_right T (Nat.mul_le_mul ρ_pos one), Nat.zero_le (ρ * u * T)])
    have := (Nat.lt_mul_div_succ N T_pos).le
    calc C₀ * N ≤ C₀ * (T * (2 * (N / T))) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 2 * (C₀ * T) * (N / T) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ seed

/-- **If the region is hard, only the generator is left to assume in Theorem 24.1,** whatever its constants `B` and `C₀` are. The
parameters leave room for a seed of `C₀ log t` bits, which is too long to guess at that loss. -/
theorem only_the_generator_is_left {level : Growth} (region : RegionIsHard 𝒞 level) :
    ∃ ξ c, 2 ≤ ξ ∧ 2 ≤ c ∧ ∀ B C₀, 0 < B → ∃ L, 3 ≤ L ∧ level.holds fun t S ε => ∃ dmin M d,
      B * (ξ ^ 48 * L ^ 4 * d) ≤ Nat.log 2 t ∧ 𝒞.HasPadsAndHints ξ c (Nat.log 2 t) dmin M S ε ∧
      dmin ≤ d ∧ C₀ * Nat.log 2 t ≤ (2 ^ (L - 1) - 1) * d := by
  obtain ⟨ξ, κ, hξ, given⟩ := region.primitives.singleMatrices
  have hc := κ.valid.2.2.1
  refine ⟨ξ, κ.c, hξ, hc, fun B C₀ hB => ?_⟩
  obtain ⟨L, B', hL, hB', numbers⟩ := generator_parameters_exist B C₀ ξ κ.c hB (by omega) (by omega)
  obtain ⟨N₀, numbers⟩ := eventually_atTop.1 numbers
  have pos : 0 < 48 * κ.c * ξ ^ 2 := by positivity
  refine ⟨L, hL, Level.imp (L := level.holds) (P := fun t S ε => 𝒞.HasMatrixPads ξ κ.c (Nat.log 2 t) (Nat.log 2 t / B') S ε ∧ _)
    (given B' hB') (fun _ _ _ _ _ h hS hε => ⟨fun l a h₁ h₂ h₃ h₄ => (h.1 l a h₁ h₂ h₃ h₄).mono hS hε,
      fun l low high => (h.2.1 l low high).imp fun _ h => ⟨Circuits.Indist.mono h.1 hS hε, h.2⟩,
      h.2.2.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩⟩) ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ N₀)] with t large S ε ⟨pads, _, M, few, hints⟩
  obtain ⟨d, short, fits, square, one, seed⟩ := numbers _ (Nat.le_log_of_pow_le one_lt_two large)
  refine ⟨_, M, d, short, ⟨dvd_mul_right _ _, square, ?_, fun l a low => pads l a (le_trans ?_ low), hints⟩, fits, seed⟩
  · rw [mul_comm 4, mul_assoc, Nat.mul_div_cancel_left _ pos]
    exact (Nat.mul_le_mul_left 2 few).trans ((pow_succ' 2 _).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · exact Nat.le_mul_of_pos_left _ (by omega)

end PlainMinRank.Sanity
