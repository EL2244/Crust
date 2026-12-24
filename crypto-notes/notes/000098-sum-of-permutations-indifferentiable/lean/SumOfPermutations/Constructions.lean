import SumOfPermutations.Constructions.Transfer
import SumOfPermutations.Constructions.Permutations
import SumOfPermutations.Estimates

/-! # Each construction is a presentation of random matchings, so Theorem 8.1 applies to it (Section 13) -/

noncomputable section
namespace SumOfPermutations
open Cryptography Matching
open Real (logb)

/-- Independent uniform matchings give independent uniform permutations. -/
theorem law_for_each_key {K M P α : Type} [Finite K] [Finite M] [Nonempty M] [Finite P] [Nonempty P] {f : M → P}
    (h : law f = unif P) (g : (K → P) → α) : law g = law fun π : K → M => g fun k => f (π k) :=
  (law_comp (by rw [law_pi_eq_pi fun _ => f, h, unif_pi]) g).symm

theorem law_for_one_key {M P α : Type} [Finite M] [Nonempty M] [Finite P] [Nonempty P] {f : M → P} (h : law f = unif P)
    (g : P → α) : law g = law fun π : Unit → M => g (f (π ())) :=
  ((law_equiv (Equiv.funUnique Unit M) _).trans (law_comp h g)).symm

section TwoPermutations
variable (G K : Type) [AddGroup G] [Fintype G] [Finite K]

theorem presents_sumOfTwo : (Translation.sumOfTwo G).Presents (sumOfTwo G) where
  bijective := ⟨fun _ _ h => Prod.ext rfl h, fun x => ⟨((), x), rfl⟩⟩
  primitive := (law_for_one_key law_sides _).trans <| law_congr fun π => funext fun
    | (i, true, x) => congrArg (Translation.side · i) ((π ()).answer_forward_eq x).symm
    | (i, false, y) => congrArg Entry.input ((π ()).answer_sides i y).symm
  function π i := (side_add_side (G := G) _).trans (congrArg Entry.color ((π ()).answer_forward_eq i.2))

theorem presents_keyedSumOfTwo : (Translation.keyedSumOfTwo G K).Presents (keyedSumOfTwo G K) where
  bijective := Function.bijective_id
  primitive :=
    let byKey : (K → Fin 2 → Equiv.Perm G) ≃ (Fin 2 × K → Equiv.Perm G) :=
      ⟨fun E p => E p.2 p.1, fun E k i => E (i, k), fun _ => rfl, fun _ => rfl⟩
    (law_equiv byKey _).symm.trans <| (law_for_each_key law_sides _).trans <| law_congr fun π => funext fun
      | ((i, k), true, x) => congrArg (Translation.side · i) ((π k).answer_forward_eq x).symm
      | ((i, k), false, y) => congrArg Entry.input ((π k).answer_sides i y).symm
  function π i := (side_add_side (G := G) _).trans (congrArg Entry.color ((π i.1).answer_forward_eq i.2))

theorem presents_edmd : (Translation.edmd G).Presents (edmd G) := by
  -- The two sides of the matching are `P₀` and `P₁ ∘ P₀`.
  let unchain (S : Fin 2 → Equiv.Perm G) (i : Fin 2) : Equiv.Perm G := if i = 0 then S 0 else S 1 * (S 0)⁻¹
  have uniform : law unchain = unif _ := law_bijective <| Finite.injective_iff_bijective.1 fun S S' h => by
    have first : S 0 = S' 0 := congrFun h 0
    have second : S 1 = S' 1 := by simpa [unchain, first] using congrFun h 1
    exact funext fun i => by fin_cases i <;> assumption
  have primitive (π : Unit → Matching (bipartite G)) :
      (fun q => bothWays (unchain (π ()).sides q.1) q.2) = (Translation.edmd G).primitive π := funext fun
    | (0, true, x) => congrArg (Translation.side · 0) ((π ()).answer_forward_eq x).symm
    | (0, false, y) => congrArg Entry.input ((π ()).answer_sides 0 y).symm
    | (1, true, y) => congrArg (Translation.side · 1) ((π ()).answer_sides 0 y).symm
    | (1, false, y) => congrArg (Translation.side · 0) ((π ()).answer_sides 1 y).symm
  refine ⟨(presents_sumOfTwo G).bijective,
    (law_comp uniform _).symm.trans ((law_for_one_key law_sides _).trans (law_congr primitive)), fun π i => ?_⟩
  rw [← primitive]
  exact (congrArg (_ + (π ()).sides 1 ·) (((π ()).sides 0).symm_apply_apply i.2)).trans (side_add_side ((π ()).entry i.2))

variable {G K}

theorem bipartite_N : (bipartite G).N = Fintype.card G := show ((1 : ℕ) : ℝ) * Fintype.card G = _ by simp

theorem bipartite_n : (bipartite G).n = logb 2 (Fintype.card G) := congrArg _ bipartite_N

omit [AddGroup G] in
theorem le_logb_card (large : 2 ^ 32 ≤ Fintype.card G) : 32 ≤ logb 2 (Fintype.card G) :=
  (Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast large)

/-- Theorem 8.1 in the bipartite case, where `L = d = N`. -/
theorem Translation.Presents.simulates_bipartite {X Q R : Type} [Finite X] {T : Translation (bipartite G) K X Q R} {C}
    (hT : T.Presents C) (large : 2 ^ 32 ≤ Fintype.card G) {q μ : ℕ} (q_pos : 1 ≤ q) (q_le : (q : ℝ) ≤ Fintype.card G / 128)
    (μ_ge : 2 ≤ μ) (μ_le : μ ≤ logb 2 (Fintype.card G)) : T.simulator.Simulates C q (bound 3 39 (Fintype.card G) q μ) := by
  let P : Params (bipartite G) := ⟨q, μ, (le_logb_card large).trans bipartite_n.ge, q_pos, q_le, μ_ge, μ_le.trans bipartite_n.ge⟩
  have h := hT.simulates (simulator_simulates P)
  have pos : (0 : ℝ) < Fintype.card G := (bipartite G).L_pos
  rw [Params.bound, bipartite_n, bipartite_N, show (bipartite G).d = Fintype.card G from rfl, div_self pos.ne', sub_self,
    mul_zero, add_zero] at h
  rwa [bound_eq pos]

variable (G) in
theorem sumOfTwo_simulates (large : 2 ^ 32 ≤ Fintype.card G) {q μ : ℕ} (q_pos : 1 ≤ q) (q_le : (q : ℝ) ≤ Fintype.card G / 128)
    (μ_ge : 2 ≤ μ) (μ_le : μ ≤ logb 2 (Fintype.card G)) :
    (Translation.sumOfTwo G).simulator.Simulates (sumOfTwo G) q (bound 3 39 (Fintype.card G) q μ) :=
  (presents_sumOfTwo G).simulates_bipartite large q_pos q_le μ_ge μ_le

theorem sumOfTwo_isPrompt (large : 2 ^ 32 ≤ Fintype.card G) {q : ℕ} (hq : 128 * (q + 1) ≤ Fintype.card G) :
    (Translation.sumOfTwo G).simulator.IsPrompt q 20 :=
  Translation.isPrompt (presents_sumOfTwo G).bijective <| simulator_isPrompt ((le_logb_card large).trans bipartite_n.ge)
    ((le_div_iff₀' (by norm_num)).2 (show _ ≤ (Fintype.card G : ℝ) by exact_mod_cast hq)) law_id

end TwoPermutations

section OnePermutation
variable (K : Type) [Finite K] (m : ℕ)

omit [Finite K] in
theorem primitive_keyedSumOfOne (π : K → Matching (complete m)) :
    ∀ q, bothWays (π q.1).tips q.2 = (Translation.keyedSumOfOne K m).primitive π q
  | (k, true, b, x) => congrArg (Translation.tip · b) ((π k).answer_forward_eq x).symm
  | (k, false, y) =>
    ((congrArg ((Translation.keyedSumOfOne K m).read (k, false, y)) ((π k).answer_tips y)).trans
      (Prod.ext ((π k).first_bit y) rfl)).symm

theorem presents_keyedSumOfOne : (Translation.keyedSumOfOne K m).Presents (keyedSumOfOne K m) where
  bijective := Function.bijective_id
  primitive := (law_for_each_key law_tips _).trans (law_congr fun π => funext (primitive_keyedSumOfOne K m π))
  function π i := (tip_add_tip _).trans (congrArg (·.color.1) ((π i.1).answer_forward_eq i.2))

theorem presents_sumOfOne : (Translation.sumOfOne m).Presents (sumOfOne m) where
  bijective := ⟨fun _ _ h => Prod.ext rfl h, fun x => ⟨((), x), rfl⟩⟩
  primitive := (law_for_one_key law_tips _).trans (law_congr fun π => funext fun q => primitive_keyedSumOfOne Unit m π ((), q))
  function := (presents_keyedSumOfOne Unit m).function

variable {K m}

theorem complete_L : (complete m).L = 2 ^ m := by
  show (Fintype.card (Bits m) : ℝ) = _
  simp

theorem complete_N : (complete m).N = 2 ^ (m + 1) := by rw [Graph.N, complete_L, pow_succ']; rfl

theorem complete_n : (complete m).n = (m + 1 : ℕ) := by rw [Graph.n, complete_N, Real.logb_two_two_pow]

/-- Theorem 8.1 in the complete case, where `L = N / 2` and `d = N - 1`. -/
theorem Translation.Presents.simulates_complete {X Q R : Type} [Finite X] {T : Translation (complete m) K X Q R} {C}
    (hT : T.Presents C) (large : 32 ≤ m + 1) {q μ : ℕ} (q_pos : 1 ≤ q) (q_le : (q : ℝ) ≤ 2 ^ (m + 1) / 256) (μ_ge : 2 ≤ μ)
    (μ_le : μ ≤ m + 1) : T.simulator.Simulates C q (bound 9 80 (2 ^ (m + 1)) q μ + 2 * q / 2 ^ (m + 1)) := fun D hD => by
  refine (hT.simulates (simulator_simulates ⟨q, μ, by rw [complete_n]; exact_mod_cast large, q_pos,
    by rw [complete_L]; linarith [pow_succ (2 : ℝ) m], μ_ge, by rw [complete_n]; exact_mod_cast μ_le⟩) D hD).trans ?_
  have L : (complete m).L = 2 ^ (m + 1) / 2 := by rw [complete_L]; ring
  have d : (complete m).d = 2 ^ (m + 1) - 1 := by rw [Graph.d_eq, L, show (complete m).t = 2 from rfl]; push_cast; ring
  have pos : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  simp only [Params.bound, Params.σ, Graph.n, complete_N, L, d, bound_eq pos]
  generalize (2 : ℝ) ^ (m + 1) = N at pos
  rw [show q / (N / 2) = 2 * (q / N) by field_simp, Real.sqrt_mul zero_le_two, show 1 - (N - 1) / N = N⁻¹ by field_simp; ring,
    div_div_eq_mul_div]
  have first := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩ : √2 ≤ 3 / 2)
    (by positivity : 0 ≤ √(μ * logb 2 N) * (q / N * √(q / N)))
  have second : 0 ≤ μ * √μ * √q * N⁻¹ := by positivity
  have last : 0 ≤ q * N⁻¹ := by positivity
  simp only [div_eq_mul_inv _ N] at first ⊢
  linarith

end OnePermutation
end SumOfPermutations
