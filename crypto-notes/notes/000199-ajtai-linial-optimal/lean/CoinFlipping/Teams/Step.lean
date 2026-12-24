import CoinFlipping.Teams.Flow
import CoinFlipping.Teams.Moves
import CoinFlipping.Teams.Truncation

/-!
# One step of the walk (Lemma 8.7)

As long as `g` is correlated with `f`, some coupling with a short list lowers the norm of `g`. The step draws a list
from the spectral sample of `f`. The listed players steer to a point at which one more bit matters to `g`, and that bit
is resampled.

Step 1 (`exists_targets`) finds the points, Step 2 (`exists_steering`) steers to them, Step 3 (here) resamples, and
Step 4 (`Moves.exists_coupling`) restores the uniform distribution.
-/

noncomputable section

namespace CoinFlipping

open Cube Finset

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

variable {C : Finset (Fin n) → Finset (Fin n)}

namespace Step

variable {good : Finset (Finset (Fin n))}

/-- The paper's `L(S)`: the list of a good set, together with the set's least element. -/
def movers (C : Finset (Fin n) → Finset (Fin n)) (good : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  if S ∈ good then C S ∪ univ.filter (S ∈ startingAt ·) else ∅

theorem card_movers_le {m : ℝ} (hm : 0 ≤ m) (short : ∀ S ∈ good, #(C S) ≤ m) (S : Finset (Fin n)) :
    #(movers C good S) ≤ m + 1 := by
  unfold movers
  split_ifs with h
  · have one : #{i | S ∈ startingAt i} ≤ 1 := card_le_one.2 fun i hi j hj => by
      simp only [mem_filter, mem_startingAt] at hi hj
      exact le_antisymm (hi.2.2 j hj.2.1) (hj.2.2 i hi.2.1)
    exact le_trans (by exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left one _))
      (add_le_add (short S h) le_rfl)
  · rw [card_empty, Nat.cast_zero]; linarith

/-- Resampling a bit that matters to `g` changes `g`, wherever the move came from. -/
theorem increment_sq_le (i : Fin n) (g : Ω → ℝ) (y z : Ω) : increment i g z ^ 2 ≤ 𝔼 fun u =>
    ((g (splice i u y) - g (splice i u z)) ^ 2 + (g (splice i u y) - g (flipAt i (splice i u z))) ^ 2) / 2 := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_increment_le i g z) 2).trans <|
    (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun u => ?_)
  rw [sq_abs]
  linarith [sq_nonneg (2 * g (splice i u y) - g (splice i u z) - g (flipAt i (splice i u z)))]

/-- **Step 3.** Give both ends of each move in the `i`th flow the same fresh bits up to coordinate `i`, and flip bit `i`
of the target half of the time. The flows then fit together, and each move changes `g` by about `κ`, as in (8.5). -/
theorem exists_moves {f : Ω → Bool} {φ : Fin n → Ω → ℝ} {g : Ω → ℝ} {κ θ l : ℝ} (τ : Targets φ g κ θ) (hl : 0 ≤ l)
    (fits : l * (4 / θ ^ 2) ≤ 1)
    (ρ : ∀ i, Steering C {S ∈ startingAt i | S ∈ good} (coeff (fun x => bitSign (f x)) · ^ 2)
      fun z => l * (τ.W i).indicator (fun x => φ i x ^ 2) z) :
    ∃ (T : Type) (_ : Fintype T) (M : Moves ((spectralSample f).map (movers C good)) T),
      κ ^ 2 * ∑ i, (ρ i).value ≤ ∑ t, M.weight t * (g (M.source t) - g (M.target t)) ^ 2 := by
  let T := Fin n × Ω × (Finset (Fin n) × Ω) × Ω × Bool
  let weight : T → ℝ := fun (i, z, p, coins) => (ρ i).flow z p * (unif (Ω × Bool)).mass coins
  have sum_weight (ψ : T → ℝ) : ∑ t, weight t * ψ t =
      ∑ i, ∑ z, ∑ p, (ρ i).flow z p * 𝔼 fun u => (ψ (i, z, p, u, false) + ψ (i, z, p, u, true)) / 2 := by
    refine (Fintype.sum_prod_type _).trans <| sum_congr rfl fun i _ => (Fintype.sum_prod_type _).trans <|
      sum_congr rfl fun z _ => (Fintype.sum_prod_type _).trans <| sum_congr rfl fun p _ => ?_
    simp only [weight, mul_assoc, ← mul_sum, ← Law.ex_eq_sum_mass, ex_unif_pair, ex_unif_bool]
  refine ⟨T, inferInstance, {
    weight
    list := fun (_, _, p, _) => movers C good p.1
    source := fun (i, _, p, u, _) => splice i u p.2
    target := fun (i, z, _, u, flip) => bif flip then flipAt i (splice i u z) else splice i u z
    nonneg := fun (i, z, p, _) => mul_nonneg ((ρ i).nonneg z p) (Law.mass_nonneg _ _)
    close := ?close, source_le := fun ψ hψ => ?source, target_le := fun ψ hψ => ?target }, ?change⟩
  case close =>
    rintro ⟨i, z, p, u, flip⟩ h j hj
    obtain ⟨hS, edge⟩ := (ρ i).edge z p (left_ne_zero_of_mul h)
    rw [mem_filter] at hS
    obtain ⟨unlisted, later⟩ : j ∉ C p.1 ∧ p.1 ∉ startingAt j := by simpa [movers, hS.2] using hj
    have ne : j ≠ i := fun e => later (e ▸ hS.1)
    cases flip <;> simp [flipAt_of_ne ne, splice, Set.piecewise, edge j unlisted]
  case source =>
    simp only [sum_weight, add_self_div_two]
    refine (sum_le_sum fun i _ => (ρ i).sum_source_le (ψ := fun S y => 𝔼 fun u => ψ (movers C good S) (splice i u y))
      fun _ _ => Law.ex_nonneg _ _ fun _ => hψ _ _).trans ?_
    have nonneg (S : Finset (Fin n)) : 0 ≤ coeff (fun x => bitSign (f x)) S ^ 2 * 𝔼 (ψ (movers C good S)) :=
      mul_nonneg (sq_nonneg _) (Law.ex_nonneg _ _ (hψ _))
    simp only [ex_ex_splice]
    refine (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => nonneg S).trans ?_
    rw [sum_sum_startingAt, Law.ex_map, ex_spectralSample]
    exact sub_le_self _ (nonneg ∅)
  case target =>
    have each (i : Fin n) :
        ∑ z, ∑ p, (ρ i).flow z p * (𝔼 fun u => (ψ (splice i u z) + ψ (flipAt i (splice i u z))) / 2) ≤
        𝔼 fun z => l * (τ.W i).indicator (fun x => φ i x ^ 2) z * ψ z := by
      have known : DependsOn (fun z => l * (τ.W i).indicator (fun x => φ i x ^ 2) z) (Set.Ioi i) :=
        fun _ _ h => congrArg (l * ·) (τ.known i h)
      have flip (z : Ω) : (𝔼 fun u => ψ (flipAt i (splice i u z))) = 𝔼 fun u => ψ (splice i u z) := by
        simpa only [splice_flipAt le_rfl] using ex_unif_comp (law_flipAt i) fun u => ψ (splice i u z)
      simp only [Law.ex_div_const, Law.ex_add, flip, add_self_div_two]
      exact ((ρ i).sum_sink_le fun _ => Law.ex_nonneg _ _ fun _ => hψ _).trans_eq (ex_mul_ex_splice known ψ)
    refine (sum_weight _).trans_le ((sum_le_sum fun i _ => each i).trans ?_)
    simp only [← Law.ex_sum, ← sum_mul, ← mul_sum]
    exact Law.ex_mono _ fun z => mul_le_of_le_one_left (hψ z) ((mul_le_mul_of_nonneg_left (τ.spread z) hl).trans fits)
  case change =>
    refine le_trans ?_ (sum_weight _).ge
    simp only [Steering.value, mul_comm (κ ^ 2), sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun z _ => sum_le_sum fun p _ => ?_
    by_cases hz : z ∈ τ.W i
    · exact mul_le_mul_of_nonneg_left ((τ.matters i z hz).trans (increment_sq_le i g p.2 z)) ((ρ i).nonneg z p)
    · simp only [(ρ i).flow_eq_zero (z := z) (by simp [hz]), zero_mul, le_rfl]

end Step

/-- **Lemma 8.7.** -/
theorem exists_step {K θ k m : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hk : 0 ≤ k) (hm : 0 ≤ m) {f : Ω → Bool}
    (hf : totalInfluence (unif _) f ≤ K) (hC : Predictable C)
    (predicts : 1 - θ ^ 2 / 4 ≤ (spectralSample f).pr fun S => #(S \ C S) ≤ k ∧ #(C S) ≤ m) {g : Ω → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (correlated : θ ≤ |(unif Ω).covariance (fun x => bitSign (f x)) g|) :
    ∃ c : Coupling n (m + 1), (𝔼 fun x => c.markov g x ^ 2) ≤ (𝔼 fun x => g x ^ 2) - θ ^ 6 / (2048 * 9 ^ k * K ^ 2) := by
  have K0 : 0 < K := by linarith
  obtain ⟨good, mem_good⟩ : ∃ good : Finset (Finset (Fin n)), ∀ S, S ∈ good ↔ #(S \ C S) ≤ k ∧ #(C S) ≤ m :=
    ⟨univ.filter fun S => #(S \ C S) ≤ k ∧ #(C S) ≤ m, by simp⟩
  obtain ⟨t, t1, nine, few⟩ : ∃ t : ℝ, 1 ≤ t ∧ 9 ^ k = t ^ 2 ∧ ∀ S ∈ good, 3 ^ #(S \ C S) ≤ t :=
    ⟨3 ^ k, Real.one_le_rpow (by norm_num) hk, by rw [sq, ← Real.mul_rpow] <;> norm_num, fun S hS =>
      (Real.rpow_natCast 3 _).ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((mem_good S).1 hS).1)⟩
  have t0 : 0 < t := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = θ ^ 2 / (4 * t ^ 2) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have fits : l * (4 / θ ^ 2) ≤ 1 :=
    le_of_eq_of_le (by rw [hl]; field_simp) (inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) t1))
  -- The four steps.
  obtain ⟨τ⟩ := Step.exists_targets K0 hθ hf (good := good) (by simpa only [mem_good] using predicts) hg correlated
  choose ρ large using fun i => Step.exists_steering (F := {S ∈ Step.startingAt i | S ∈ good}) hC l0
    (fun S hS => few S (mem_filter.1 hS).2) (fun x => bitSign (f x)) (τ.W i)
  obtain ⟨T, _, M, changes⟩ := Step.exists_moves τ l0 fits ρ
  obtain ⟨c, lowers⟩ := M.exists_coupling (s := m + 1) (fun L hL => by
    obtain ⟨S, -, rfl⟩ := Law.mem_support_map.1 hL
    exact Step.card_movers_le hm (fun S hS => ((mem_good S).1 hS).2) S) g
  -- The flows have total value at least `λ θ² / 8`.
  have value : l * θ ^ 2 / 8 ≤ ∑ i, (ρ i).value := by
    refine le_trans ?_ (sum_le_sum fun i _ => large i)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, show (l * t) ^ 2 / 4 = l * θ ^ 2 / 16 by rw [hl]; field_simp; norm_num]
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left τ.heavy l0)
      (mul_le_mul_of_nonneg_left ((Step.sum_sum_coeff_sq_le f _).trans (Law.pr_le_one _ _)) (by positivity)))
    linarith [mul_nonneg l0 (sq_nonneg θ)]
  have constant : θ ^ 6 / (2048 * 9 ^ k * K ^ 2) = (θ / (4 * K)) ^ 2 * (l * θ ^ 2 / 8) / 4 := by
    rw [nine, hl]; field_simp; norm_num
  refine ⟨c, lowers.trans (sub_le_sub_left (constant.trans_le (div_le_div_of_nonneg_right ?_ (by norm_num))) _)⟩
  exact (mul_le_mul_of_nonneg_left value (sq_nonneg _)).trans changes

end CoinFlipping
