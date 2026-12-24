import ThresholdCircuits.Regions.Rerouting
import ThresholdCircuits.Regions.Chart
import ThresholdCircuits.Explicit.Common

/-!
# Reroutings for all clusters of a tower

A tower has finitely many kinds of cluster, and each has finitely many rerouting loads. So all their schemes can be
given the same rounds and the same budget. We then make the two families of reroutings: for formulas that read bits
(`Schemes.bits`), and for formulas that read whole tokens (`Reroutings.words`).
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared Stage

namespace Tower

variable (𝒯 : Tower)

/-- The edges of a cluster. -/
abbrev clusterStep (i : 𝒯.Colour) (g : Rest (𝒯.Keeps i)) : 𝒯.Cluster i → 𝒯.Cluster i := 𝒯.step i g

theorem poincare_clusterStep (i : 𝒯.Colour) : Poincare (𝒯.clusterStep i) 1 := by
  refine fun f => (𝒯.poincare i f).trans_eq (congrArg _ ?_)
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun g hg => ?_) fun _ => rfl).symm
  simp [𝒯.step_removed i g _ (not_not.1 fun h => hg ⟨⟨g, h⟩, rfl⟩)]

/-- Rerouting loads for each kind of cluster, with the loss `C₀`. -/
structure Loads (C₀ : ℕ) where
  Index : 𝒯.Colour → Type
  [fintype : ∀ i, Fintype (Index i)]
  load : ∀ i, Index i → 𝒯.Cluster i × 𝒯.Cluster i → ℕ
  traffic : ∀ i, Index i → ℕ
  covers : ∀ i, ∃ C, Covers (load i) (traffic i) C₀ C
  /-- A bound on the number of tokens in any outcome. -/
  M : ℕ

attribute [instance] Loads.fintype

/-- Schemes for all rerouting loads, with the same rounds and the same budget. -/
structure Schemes (C₀ : ℕ) extends 𝒯.Loads C₀ where
  outcomes : ∀ i, Index i → Finset (Load (𝒯.Cluster i) × ℕ)
  γ : ℝ
  rounds : Rounds
  budget : Budget
  total_le : M * rounds.total ≤ 1 / 4
  /-- An outcome lies on the edges, and only failures can raise its traffic. -/
  on_edges : ∀ i a, ∀ o ∈ outcomes i a, ∃ n, o.1 = loadOn (edgeEnds (𝒯.clusterStep i)) n ∧ ∑ e, n e ≤ M ∧
    (∑ e, n e ^ 2 : ℕ) - traffic i a ≤ M * (o.2 - γ)
  scheme : ∀ᶠ p in wide, ∀ i a, IsScheme univ (loadOn id (load i a)) (outcomes i a) γ rounds budget p.1 p.2

/-- Reroutings of all multiples `t` of the rerouting loads, at all precisions `K`, for tokens that are wide enough. -/
structure Reroutings (C₀ : ℕ) (code : ∀ N, Code (Bits N)) (size degree count : ℕ → ℕ) extends 𝒯.Loads C₀ where
  rounds : Rounds
  height : ℕ
  (few width : ℕ → ℕ)
  total_le : rounds.total ≤ 1 / 4
  few_le : QuasiPolyBounded few
  width_le : PolyBounded width
  letter : ∀ N, (code N).CostsAtMost (size N) (degree N)
  reroute : ∀ i a, ∀ t ≥ 1, ∀ K ≥ 1, ∀ N ≥ width (t * K),
    IsRerouting (code N) (𝒯.clusterStep i) rounds (load i a) (traffic i a) M t (K * N)
      ⟨height * K * N * t ^ 2, size N, degree N * t⟩ (count N) (few N)

end Tower

/-- If loads can be rerouted, then every tower has schemes, and their loss does not depend on the tower. -/
theorem System.Reroutes.exists_schemes {identity : CrossingIdentity} (h : (explicit identity).Reroutes) :
    ∃ C₀, ∀ 𝒯 : Tower, Nonempty (𝒯.Schemes C₀) := by
  obtain ⟨C₀, h⟩ := h.exists_loads
  refine ⟨C₀, fun 𝒯 => ?_⟩
  choose Index _ load traffic covers achieves using fun i => h (𝒯.poincare_clusterStep i) fun _ => 𝒯.step_step i _
  choose S B outcomes schemes using fun a : Σ i, Index i => achieves a.1 a.2
  choose n on_edges good using fun (a : Σ i, Index i) (o : B a) => outcomes a o o.2
  obtain ⟨M, large, pos⟩ := ((eventually_all.2 fun a => eventually_all.2 fun o =>
    eventually_gt_atTop (∑ e, n a o e + ∑ e, n a o e ^ 2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨R, total, schemes⟩ := exists_common_rounds (γ := 1 / 4 / M) schemes univ (by positivity)
  choose b schemes using fun a => schemes a (mem_univ a)
  obtain ⟨budget, enough⟩ := exists_common_budget univ b
  have failures (a o) : ((∑ e, n a o e ^ 2 : ℕ) : ℝ) - traffic a.1 a.2 ≤ M * (o.1.2 - 1 / 4 / M) := by
    have le : ∑ e, n a o e ^ 2 + 1 ≤ traffic a.1 a.2 + M * o.1.2 := by
      obtain none | some := Nat.eq_zero_or_pos o.1.2
      · exact le_add_right (good a o none)
      · exact le_add_left ((le_add_self.trans_lt (large a o)).trans_le (Nat.le_mul_of_pos_right M some))
    rw [← Nat.cast_le (α := ℝ)] at le
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
    push_cast at le ⊢
    linarith only [le]
  exact ⟨{
    Index, load, traffic, covers, M, budget
    outcomes i a := B ⟨i, a⟩
    γ := 1 / 4 / M
    rounds := R
    total_le := by rwa [← le_div_iff₀' (by positivity)]
    on_edges i a o ho :=
      ⟨_, on_edges ⟨i, a⟩ ⟨o, ho⟩, le_self_add.trans (large ⟨i, a⟩ ⟨o, ho⟩).le, failures ⟨i, a⟩ ⟨o, ho⟩⟩
    scheme := (eventually_all.2 schemes).mono fun _ h i a =>
      ((h ⟨i, a⟩).mono (subset_univ _)).mono_budget (enough _ (mem_univ _) _ _) }⟩

namespace Tower

variable {𝒯 : Tower} {C₀ : ℕ}

/-- **For formulas that read bits,** one scheme of width `t N ≤ N²` does the work. -/
theorem Schemes.bits (𝒮 : 𝒯.Schemes C₀) :
    ∃ s m, QuasiPolyBounded s ∧ PolyBounded m ∧ Nonempty (𝒯.Reroutings C₀ bitCode s m s) := by
  obtain ⟨w, hw, schemes⟩ := eventually_wide.1 𝒮.scheme
  obtain ⟨b, square⟩ := 𝒮.budget.exists_square
  have size_le := b.size_le
  have degree_le := b.degree_le
  obtain ⟨s, hs, es⟩ : ∃ s, QuasiPolyBounded s ∧ ∀ N, b.size N + (N * 𝒮.M * N + 1) + (11 * N + 1) = s N :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, PolyBounded m ∧ ∀ N, b.degree N + (N * 𝒮.M * N + 1) + (N * 2 + 1) = m N :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨s, m, hs, hm, ⟨{
    𝒮.toLoads with
    rounds := 𝒮.rounds.scale 𝒮.M 𝒮.M.cast_nonneg
    height := 𝒮.budget.height
    few := s
    width K := w K + K
    total_le := (Rounds.scale_total ..).trans_le 𝒮.total_le
    few_le := hs
    width_le := hw.add .id
    letter N := ⟨by simp only [Code.compare, bitCode, ← es]; omega, by simp only [bitCode, ← em]; omega⟩
    reroute i a t ht K hK N hN := ?_ }⟩⟩
  have scheme :=
    schemes (t * K) (Nat.mul_pos ht hK) (t * N) ((le_self_add.trans hN).trans (Nat.le_mul_of_pos_left _ ht))
  have copies : t ≤ N := (Nat.le_mul_of_pos_right t hK).trans (le_add_self.trans hN)
  have wires : t * 𝒮.M * N ≤ N * 𝒮.M * N := by gcongr
  have budget := square N _ (Nat.mul_le_mul_right N copies)
  have degree := Nat.le_mul_of_pos_right (m N) ht
  replace es := es N
  replace em := em N
  refine (IsRerouting.of_scheme (scheme i a) (𝒮.on_edges i a)).mono ⟨?_, ?_, ?_⟩ (by omega) (by omega) <;>
    simp only [Cost.add_height, Cost.add_size, Cost.add_degree, Budget.cost, Cost.times]
  exacts [le_of_eq (by ring), by omega, by omega]

theorem wordCode_costsAtMost (D N : ℕ) : (wordCode N).CostsAtMost (2 ^ ((D + 3) * (N + 1))) (D + 3) := by
  refine ⟨le_trans (b := 2 ^ (N + N + 3)) ?_ (Nat.pow_le_pow_right two_pos ?_), le_add_self⟩
  · simp only [Code.compare, wordCode, pow_add]
    linarith only [(2 ^ N).le_mul_self, N.two_pow_pos]
  · linarith only [Nat.zero_le (D * (N + 1) + N)]

/-- **For formulas that read tokens,** we put `t ≤ √N` reroutings side by side, whose nodes are tables. -/
theorem Reroutings.words {code : ∀ N, Code (Bits N)} {s m count : ℕ → ℕ} (𝓡 : 𝒯.Reroutings C₀ code s m count)
    (count_le : QuasiPolyBounded count) :
    ∃ D e, PolylogBounded e ∧
      Nonempty (𝒯.Reroutings C₀ wordCode (fun N => 2 ^ (D * (N + 1))) (fun _ => D) fun N => 2 ^ (e N * N.sqrt)) := by
  obtain ⟨D, hD⟩ := (eventually_all.2 fun i => eventually_all.2 fun a =>
    eventually_ge_atTop (2 * ∑ e, 𝓡.load i a e + 𝓡.M + Fintype.card (𝒯.Cluster i))).exists
  obtain ⟨e, he, outcomes⟩ := quasiPolyBounded_iff.1
    (show QuasiPolyBounded fun N => count N * (𝓡.height * N * N + 1) ^ D by fun_prop)
  have few_le := 𝓡.few_le
  refine ⟨D + 3, e, he, ⟨{
    𝓡.toLoads with
    rounds := 𝓡.rounds.append (.free 1)
    height := 0
    few N := N * (𝓡.few N + (D * (𝓡.height * N * N) + (N * 𝓡.M + 𝓡.height * N * N * D) + count N))
    width K := 𝓡.width K + K * K
    total_le := by simpa using 𝓡.total_le
    few_le := by fun_prop
    width_le := 𝓡.width_le.add (by fun_prop)
    letter := wordCode_costsAtMost D
    reroute i a t ht K hK N hN := ?_ }⟩⟩
  have root : t * K ≤ N.sqrt := Nat.le_sqrt.2 (le_add_self.trans hN)
  have precision : t * K ≤ N := root.trans N.sqrt_le_self
  have copies : t ≤ N := (Nat.le_mul_of_pos_right t hK).trans precision
  have cluster : Fintype.card (𝒯.Cluster i) ≤ D := le_add_self.trans (hD i a)
  have single := 𝓡.reroute i a 1 le_rfl (t * K) (Nat.mul_pos ht hK) N (by rw [one_mul]; exact le_self_add.trans hN)
  rw [mul_assoc t, one_pow, mul_one] at single
  refine (single.digits (le_self_add.trans (hD i a))).parallel.mono ⟨by simp, ?_, ?_⟩ ?_ (by dsimp only; gcongr)
  · show t * 2 ^ ((D + 2) * (N + 1)) < 2 ^ ((D + 3) * (N + 1))
    calc _ < 2 ^ (N + 1) * 2 ^ ((D + 2) * (N + 1)) :=
          Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_of_le copies).trans Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      _ = _ := by ring
  · show t * (D + 2) + 1 ≤ (D + 3) * t
    linarith only [ht]
  · rw [pow_mul]
    refine (Nat.pow_le_pow_left (le_trans ?_ (outcomes N)) t).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) ((Nat.le_mul_of_pos_right t hK).trans root))
    dsimp only
    gcongr
    omega

end Tower

end ThresholdCircuits
