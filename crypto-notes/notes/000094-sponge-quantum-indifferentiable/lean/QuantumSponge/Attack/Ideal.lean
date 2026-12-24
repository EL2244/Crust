import QuantumSponge.Attack.Distinguisher
import QuantumSponge.Parties.Substitution
import QuantumSponge.Parties.Mean
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Compressed.Collisions

/-! # In the ideal world the test fails

The bits that the test compares are a random function of the stem. The search and the simulator together query it only as often as
the simulator makes hash queries, so by Zhandry's bound they rarely find a collision. -/

noncomputable section
namespace QuantumSponge.Attack
open Matrix Finset Shared.Quantum
variable {F Msg V I : Type} {msg : V × I → Msg}

/-- The first bits of the hashes of the messages that belong to `v`. -/
def fingerprint (msg : V × I → Msg) (H : Hash Msg) (v : V) (i : I) : Bit := H (msg (v, i), 0)

/-- `H`, changed so that its fingerprints are `G`. -/
def plant (msg : V × I → Msg) (G : V → I → Bit) (H : Hash Msg) : Hash Msg := Function.extend (msg ·, 0) (fun x => G x.1 x.2) H

theorem plant_msg (inj : msg.Injective) (G : V → I → Bit) (H : Hash Msg) (x : V × I) : plant msg G H (msg x, 0) = G x.1 x.2 :=
  Function.Injective.extend_apply (f := (msg ·, 0)) (fun _ _ h => inj (congrArg Prod.fst h)) _ _ x

theorem plant_other {y : Msg × ℕ} (h : ¬∃ x, (msg x, 0) = y) (G : V → I → Bit) (H : Hash Msg) : plant msg G H y = H y :=
  Function.extend_apply' _ _ y h

variable [DecidableEq Msg] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The fingerprints of a random oracle are uniform, whatever its other bits are. -/
theorem integral_le_of_plant (inj : msg.Injective) {g : Hash Msg → ℝ} {s : Finset (Msg × ℕ)} (finite : DependsOn g s) {ε : ℝ}
    (h : ∀ H, (unif (V → I → Bit)).ex (fun G => g (plant msg G H)) ≤ ε) : ∫ H, g H ∂randomOracle Msg ≤ ε := by
  obtain ⟨s, finite, covers⟩ : ∃ s : Finset (Msg × ℕ), DependsOn g s ∧ ∀ x, (msg x, 0) ∈ s :=
    ⟨s ∪ univ.image (msg ·, 0), finite.mono (coe_subset.2 subset_union_left), fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x))⟩
  let hash (H : s → Bit) : Hash Msg := Function.updateFinset 0 s H
  have shift (H : s → Bit) (G : V → I → Bit) :
      hash (H + fun i => plant msg G 0 i.1) = plant msg (fingerprint msg (hash H) + G) (hash H) := by
    funext y
    by_cases planted : ∃ x, (msg x, 0) = y
    · obtain ⟨x, rfl⟩ := planted
      simp [hash, Function.updateFinset, plant_msg inj, fingerprint, covers x]
    · simp [hash, Function.updateFinset, plant_other planted]
  calc ∫ H, g H ∂randomOracle Msg
    _ = (unif (s → Bit)).ex fun H => g (hash H) := integral_randomOracle finite
    _ = (unif (V → I → Bit)).ex fun G => (unif (s → Bit)).ex fun H => g (hash (H + fun i => plant msg G 0 i.1)) := by
      rw [Law.ex_congr _ fun G => ex_unif_comp (law_add_right _) fun H => g (hash H), Law.ex_const]
    _ ≤ ε := by
      rw [Law.ex_comm]
      refine Law.ex_le_const _ fun H => ?_
      simp only [shift]
      exact (ex_unif_comp (law_add_left _) fun G => g (plant msg G (hash H))).trans_le (h _)

variable [Fintype F] [DecidableEq F] [Nonempty V] {length : Msg → ℕ∞}

/-- A hash query needs the fingerprint of only one stem. -/
theorem hashQuery_plant (inj : msg.Injective) (H : Hash Msg) (T : Finset (Msg × ℕ)) :
    QueryImplements (fun G : V → I → Bit => standardOracle G) (fun G => hashQuery length (plant msg G H) T) 2 := by
  have owner (M : Msg) : ∃ v, ∀ (G : V → I → Bit) i, plant msg (fun _ => G v) H (M, i) = plant msg G H (M, i) := by
    refine ⟨Classical.epsilon fun v => ∃ i, msg (v, i) = M, fun G i => ?_⟩
    by_cases planted : ∃ x, (msg x, 0) = (M, i)
    · obtain ⟨x, e⟩ := planted
      obtain ⟨i', same⟩ := Classical.epsilon_spec (p := fun v => ∃ i, msg (v, i) = M) ⟨x.1, x.2, congrArg Prod.fst e⟩
      rw [← e, plant_msg inj, plant_msg inj]
      exact congrArg (G ·.1 x.2) (inj (same.trans (congrArg Prod.fst e).symm))
    · rw [plant_other planted, plant_other planted]
  choose stem only using owner
  refine (QueryImplements.standardOracle_of_value (fun G : V → I → Bit => G) (fun u : T => stem u.1.1)
    fun u y (i : Fin (T.sup Prod.snd)) =>
      if i.val < u.1.2 ∧ i.val < length u.1.1 then plant msg (fun _ => y) H (u.1.1, i) else 0).congr fun G => ?_
  simp only [only, hashQuery]

/-- If `D` accepts exactly when `A` finds two stems with the same fingerprint, it rarely accepts in the ideal world. -/
theorem pIdeal_le (inj : msg.Injective) (S : Simulator F length) (A : QueryAlgorithm F (V × V)) {n : ℕ}
    (few : ∀ t < A.queries, S.queries t ≤ n) {D : HashDistinguisher F Msg}
    (accepts : ∀ H, D.acceptance S.toParty H (hashQuery length H) =
      probWith A S.toParty H fun o => o.1 ≠ o.2 ∧ fingerprint msg H o.1 = fingerprint msg H o.2) :
    pIdeal S D ≤ 8 * ((2 * n * A.queries : ℕ) + 1) ^ 3 / Fintype.card (I → Bit) := by
  obtain ⟨s, finite⟩ := S.exists_bits D
  refine integral_le_of_plant inj finite fun H => ?_
  have run := (scriptOf A).queryImplements_run (S := S.toParty) (k := (plant msg · H)) 0 fun t ht =>
    S.call_of_oracle (few t (by rwa [Script.after_eq, queries_scriptOf, zero_add] at ht)) (hashQuery_plant inj H _)
  have start := A.start_isState.tensor (isState_ket S.start)
  have := ((run.isIsometry (k := 0) (isUnitary_standardOracle _)).isState_mulVec start).nonempty
  obtain ⟨B, queries, same⟩ := run.exists_algorithm start fun x => A.output x.1
  rw [← queries_scriptOf, ← queries]
  refine le_of_eq_of_le (Law.ex_congr _ fun G => ?_) B.prob_collision_le
  rw [accepts, same, show fingerprint msg (plant msg G H) = G from funext₂ fun v i => plant_msg inj G H (v, i)]
  rfl

end QuantumSponge.Attack
