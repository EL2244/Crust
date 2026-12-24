import ThresholdCircuits.Explicit.System
import ThresholdCircuits.Explicit.Common
import ThresholdCircuits.Geometry.Statements

/-!
# A network of constant size becomes thin

We put the nodes around a circle and uncross the wires until few of them cross any gap, as in the bounded case of the
paper's section "Partitioning a region". If an uncrossing fails, we stop. The network is then not thin, but its nodes
still have few wires, and the term has a large excess.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared Counters

variable {V : Type}

/-- A wire has no direction. -/
theorem Achieves.flip (u v : V) : Achieves {(u, v)} {({(v, u)}, 0)} := by
  refine (Achieves.subdivide u v v).trans ?_
  rintro _ rfl
  rw [show (({(v, u), (v, v)} : Load V), 0).1 = {(v, v)} + {(v, u)} from Multiset.pair_comm ..]
  exact (Achieves.loop v).add _ (by rintro _ rfl; simp)

/-- A scheme for `r` copies of `σ` rewires every network with the load `N • σ`. We can choose the prices so that each
failure adds `M N` to the excess. -/
theorem Achieves.rewires [Fintype V] {σ : Load V} {r : ℕ} {B : Set (Load V × ℕ)} (achieves : Achieves (r • σ) B)
    (r0 : 0 < r) {M : ℕ} (M0 : 0 < M) (h : ℕ) :
    ∃ (R : Rounds) (s : ℕ → ℕ), QuasiPolyBounded s ∧ R.total ≤ 1 ∧ ∀ᶠ N in atTop, ∀ {ι : Type} {loc : ι → V} {c T},
      Net univ loc (N • σ) c T → c.height ≤ h * N → ExpandsInto R.count T 1 (s N) fun κ G => κ.Bounded (s N) ∧
        ∃ o ∈ B, ∃ n c', r * n ≤ 2 * N ∧ Net univ loc (n • o.1) c' G ∧ c'.height ≤ s N ∧
          (o.2 * M - 3 : ℝ) * N ≤ R.excess κ := by
  obtain ⟨S, B, good, schemes⟩ := achieves
  obtain ⟨a, ha⟩ : ∃ a, (r • σ).card = a := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, 4 * a + Fintype.card V * h + 1 = H := ⟨_, rfl⟩
  have H0 : 0 < H := by omega
  obtain ⟨_, _, schemes⟩ := schemes ((M * r : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨R, b, price, schemes⟩ := exists_low_price schemes (δ := 1 / ((M * r : ℕ) * H)) (by positivity)
  rw [le_div_iff₀ (by positivity)] at price
  obtain ⟨width, -, schemes⟩ := eventually_wide.1 schemes
  obtain ⟨b', hb'⟩ := b.exists_square
  have := b'.size_le
  refine ⟨R.scale (M * r : ℕ) (by positivity),
    fun N => b'.size N + H * N + (h * N + b.height * (2 * N) + (3 * (2 * N * a) + 1)), by fun_prop, ?_, ?_⟩
  · rw [Rounds.scale_total, mul_comm]
    exact (mul_le_mul_of_nonneg_left (mod_cast Nat.le_mul_of_pos_right _ H0) R.total_nonneg).trans price
  filter_upwards [eventually_ge_atTop (r * width 1 + r + 2)] with N hN ι loc c T net height
  -- Round the width up to a multiple of `r`, and substitute the scheme into the network.
  obtain ⟨n, ge, le⟩ : ∃ n, N ≤ r * n ∧ r * n ≤ 2 * N :=
    ⟨_, (Nat.lt_mul_div_succ N r0).le, by have := Nat.mul_div_le N r; rw [mul_add_one]; omega⟩
  have hn := (Nat.le_mul_of_pos_left n r0).trans le
  have size := (hb' N n (hn.trans (Nat.mul_le_mul_right N (by omega)))).1
  have scheme := (schemes 1 le_rfl n (Nat.le_of_mul_le_mul_left (by omega) r0)).mono (subset_univ _)
  have padded : N • σ ≤ n • r • σ + 0 := by
    rw [add_zero, smul_smul, mul_comm]
    exact nsmul_le_nsmul_left (Multiset.zero_le _) ge
  have expands := scheme.substitute (H := H * N) (net.mono subset_rfl padded le_rfl) (by simp [Within]) <| by
    rw [ha, ← hH, card_univ, Multiset.card_zero]
    linarith only [Nat.mul_le_mul_right a hn, Nat.mul_le_mul_left (Fintype.card V) height, Nat.zero_le N]
  refine .shift (H * N) (expands.mono le_rfl (by dsimp only; omega) ?_)
  rintro κ G ⟨bounded, o, ho, net, excess⟩
  refine ⟨(bounded.add (bounded_only (by rw [abs_neg, Nat.abs_cast]))).mono (by dsimp only; omega), o, good o ho, n, _,
    le, net.mono subset_rfl (zero_add _).le le_rfl, le_add_left ?_, ?_⟩
  · simp only [Cost.add_height, Budget.cost, Cost.bits, ha, one_mul, Multiset.card_zero, add_zero]
    gcongr
  have failures := mul_le_mul_of_nonneg_left excess (M * r).cast_nonneg
  rw [← mul_assoc, mul_sub, mul_inv_cancel₀ (by positivity)] at failures
  have lowered := mul_le_mul_of_nonneg_right price N.cast_nonneg
  have rounded := (Nat.cast_le (α := ℝ)).2 (add_le_add (Nat.mul_le_mul_left (o.2 * M) ge) hn)
  rw [Rounds.scale_excess, Rounds.excess_add, Rounds.excess_only_weight]
  push_cast at failures lowered rounded ⊢
  linarith only [failures, lowered, rounded]

variable [DecidableEq V]

/-- A winning strategy in the uncrossing game gives a scheme, which stops at the first failure. -/
theorem CanThin.achieves {ε : ℝ} {w Δ k M : ℕ} {y : Load V} (h : CanThin ε w Δ k y)
    (uncross : Achieves (w • {(0, 2), (1, 3)}) {o | 2 * o.1.card ≤ M ∧ (o.2 = 0 → o.1 ∈ uncrossed ε w)}) :
    Achieves y {o | (∀ v, degree o.1 v ≤ Δ + M) ∧ (o.2 = 0 → IsThin k o.1)} := by
  induction h with
  | done low thin => exact .refl ⟨fun v => le_add_right (low v), fun _ => thin⟩
  | flip τ u v _ ih =>
    rw [add_comm τ]
    exact ((Achieves.flip u v).add (B' := {(τ + {(v, u)}, 0)}) τ (by rintro _ rfl; rfl)).trans
      (by rintro _ rfl; simpa using ih)
  | step τ π low _ ih =>
    have moved := uncross.push (B' := (fun o => (push π o.1, o.2)) '' _) π
      fun o ho => ⟨π, fun _ _ => ⟨rfl, rfl⟩, o, ho, rfl⟩
    rw [add_comm τ]
    refine (moved.add (B' := (fun o => (τ + o.1, o.2)) '' _) τ fun o ho => ⟨o, ho, rfl⟩).trans ?_
    rintro _ ⟨_, ⟨o, ⟨few, good⟩, rfl⟩, rfl⟩
    by_cases e : o.2 = 0
    · simpa [e] using ih _ (good e)
    refine .refl ⟨fun v => ?_, fun h => absurd h e⟩
    have before := low v
    have starts := (push π o.1).countP_le_card (·.1 = v)
    have stops := (push π o.1).countP_le_card (·.2 = v)
    simp only [degree, Multiset.countP_add, card_push] at before starts stops ⊢
    omega

/-- **Every load of bounded degree has a scheme that makes it thin,** unless it fails. -/
theorem System.Uncrosses.achieves_thin {identity : CrossingIdentity} (uncross : (explicit identity).Uncrosses)
    (game : UncrossingMakesThin) (Δ : ℕ) :
    ∃ C, ∀ (V : Type) [Fintype V] [DecidableEq V] (σ : Load V), (∀ v, degree σ v ≤ Δ) → ∃ r > 0, Achieves (r • σ)
      {o | (∀ v, degree o.1 v ≤ r * (C + 1)) ∧
        (o.2 = 0 → IsThin (r * (C * (Nat.log 2 (Fintype.card V) + 1))) o.1)} := by
  obtain ⟨C, game⟩ := game
  refine ⟨C * Δ, fun V _ _ σ low => ?_⟩
  obtain ⟨ε, ε0, game⟩ := game V σ Δ low
  obtain ⟨w, w1, S, B, good, schemes⟩ := uncross ε ε0
  obtain ⟨r, game, hr⟩ :=
    ((eventually_atTop.2 (game w w1)).and (eventually_gt_atTop (B.sup fun o => 2 * o.1.card))).exists
  refine ⟨r, by omega, ?_⟩
  rw [show r * (C * Δ + 1) = C * r * Δ + r by ring]
  exact game.achieves ⟨S, B, fun o ho => ⟨(le_sup (f := fun o => 2 * o.1.card) ho).trans hr.le, good o ho⟩, schemes⟩

end ThresholdCircuits
