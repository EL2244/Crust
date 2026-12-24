import RingLPN.Noise.Basic
import RingLPN.Programs.Arithmetic
import RingLPN.Programs.Compile
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Noise.Sampling

/-! # Drawing ring elements, positions and errors from fair coins -/

noncomputable section
namespace RingLPN
open Complexity Cryptography

/-! ## A grid of error levels -/

/-- The level at which each position has an error with probability `2 ^ (-t - 2)`. Its multiples can be sampled. -/
def grain (n t : ℕ) : ℝ := level n (n / 2 ^ (t + 2))

section
variable (n t : ℕ) [NeZero n]

private theorem div_two_pow_le : (n : ℝ) / 2 ^ (t + 2) ≤ n / 4 :=
  div_le_div_of_nonneg_left cast_pos.le (by norm_num)
    (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (Nat.le_add_left 2 t)))

private theorem div_two_pow_lt : (n : ℝ) / 2 ^ (t + 2) < n / 2 := by linarith [div_two_pow_le n t, cast_pos (n := n)]

theorem le_grain : n / 2 ^ (t + 2) ≤ grain n t := le_level (div_two_pow_lt n t)

theorem grain_pos : 0 < grain n t := (div_pos cast_pos (by positivity)).trans_le (le_grain n t)

theorem grain_le : grain n t ≤ n / 2 ^ (t + 1) := by
  have double {w : ℝ} (h0 : 0 ≤ w) (h : w ≤ n / 4) : level n w ≤ 2 * w := by
    have : 4 * w ^ 2 / n ≤ w := (div_le_iff₀ cast_pos).2 (by nlinarith)
    linarith [level_le h0 h]
  exact (double (by positivity) (div_two_pow_le n t)).trans_eq (by rw [pow_succ _ (t + 1)]; field_simp)

end

theorem poisson_mul_eq_sum {n : ℕ} [NeZero n] {μ : ℝ} (h : 0 ≤ μ) (k : ℕ) :
    poisson n (k * μ) = ((poisson n μ).iid (Fin k)).map fun x => ∑ i, x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * μ = μ + k * μ by push_cast; ring, poisson_add h (by positivity), ih, Law.iid, Law.iid,
      Law.pi_finCons]
    simp [conv, Fin.sum_univ_succ]

theorem coin_div_eq_law (u v : ℕ) : coin (u / v) = law fun i : Fin (v - 1 + 1) => decide (i.val < min u v) := by
  rcases v with _ | v
  · simp
  have pos : (0 : ℝ) < (v + 1 : ℕ) := by positivity
  change _ = (unif (Fin (v + 1))).map _
  rw [Law.map_eq_coin, Law.pr_congr _ fun _ => decide_eq_true_iff, pr_unif, Fin.card_filter_val_lt,
    min_eq_right (min_le_right u _), Fintype.card_fin, coin_eq_clamp, max_eq_right (le_min zero_le_one (by positivity))]
  rcases le_total u (v + 1) with h | h
  · rw [min_eq_left h, min_eq_right ((div_le_one pos).2 (Nat.cast_le.2 h))]
  · rw [min_eq_right h, min_eq_left ((one_le_div pos).2 (Nat.cast_le.2 h)), div_self pos.ne']

/-! ## Rules for the tactic -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {Q : α → Type} [∀ a, Coded (Q a)] {O : ∀ a, Q a → Law F2}
  {n : α → ℕ} [∀ a, NeZero (n a)] {k t u v : α → ℕ} {μ : α → ℝ}

theorem puniform_of_bijective {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (h : PUniform e X)
    (f : ∀ a, X a → Y a) (hf : PTime (ext e X) fun p => f p.1 p.2) (bijective : ∀ a, Function.Bijective (f a)) :
    PUniform e Y :=
  have ⟨_, nonempty, _⟩ := h
  have (a : α) : Finite (Y a) := .of_surjective _ (bijective a).2
  have (a : α) : Nonempty (Y a) := (nonempty a).map (f a)
  ⟨inferInstance, inferInstance, (PApprox.law h hf).congr fun a => (law_bijective (bijective a)).symm⟩

@[ptime] theorem puniform_ring (hn : PTime e n) : PUniform e fun a => AddMonoidAlgebra F2 (ZMod (n a)) :=
  puniform_of_bijective (X := fun a => ZMod (n a) → F2) (by ptime) (fun _ => R.ofTable) (by ptime)
    fun _ => R.ofTable.bijective

theorem puniform_fin (hk : PTime e k) (pos : ∀ a, 0 < k a) : PUniform e fun a => Fin (k a) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : α → ℕ, PTime e m ∧ k = fun a => m a + 1 :=
    ⟨fun a => k a - 1, by ptime, funext fun a => (Nat.sub_add_cancel (pos a)).symm⟩
  exact .fin hm

@[ptime] theorem puniform_position (hn : PTime e n) : PUniform e fun a => ZMod (n a) :=
  puniform_of_bijective (puniform_fin hn fun _ => NeZero.pos _) (fun _ i => i.val) (by ptime) fun _ =>
    Function.bijective_iff_has_inverse.2
      ⟨fun j => ⟨j.val, j.val_lt⟩, fun i => Fin.ext (ZMod.val_cast_of_lt i.2), ZMod.natCast_zmod_val⟩

@[ptime] theorem oApprox_coin (hu : PTime e u) (hv : PTime e v) : OApprox e (fun a => coin ((u a : ℝ) / (v a : ℝ))) O := by
  simp only [coin_div_eq_law]; ptime

@[ptime] theorem oApprox_monomials (hn : PTime e n) (ht : PTime e t) : OApprox e (fun a => monomials (n a) (t a)) O := by
  unfold monomials; ptime

@[ptime] theorem oApprox_expectedWeight (hn : PTime e n) (hu : PTime e u) :
    OApprox e (fun a => expectedWeight (n a) (u a)) O := by
  unfold expectedWeight bernoulliBits bernoulliBit; ptime

/-- Errors from `P_μ` can be sampled. This is how an algorithm is given a real number `μ`. -/
structure PLevel (e : α → Tree) (μ : α → ℝ) (n : α → ℕ) [∀ a, NeZero (n a)] : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  sample : PApprox e fun a => poisson (n a) (μ a)

theorem PLevel.pull (h : PLevel e μ n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PLevel e' (fun a => μ (φ a)) fun a => n (φ a) := ⟨fun _ => h.nonneg _, h.sample.pull φ hφ⟩

@[ptime] theorem PLevel.grain (hn : PTime e n) (ht : PTime e t) : PLevel e (fun a => grain (n a) (t a)) n := by
  have dyadic : PSample e fun a => (bernoulliBits (ZMod (n a)) (1 / 2 ^ (t a + 2))).map R.ofTable := by ptime
  refine ⟨fun _ => (grain_pos ..).le, dyadic.approx.congr fun a => ?_⟩
  rw [RingLPN.grain, ← expectedWeight_eq_poisson (div_two_pow_lt ..), expectedWeight, div_right_comm, div_self cast_pos.ne']

@[ptime] theorem PLevel.mul (hn : PTime e n) (hk : PTime e k) (h : PLevel e μ n) : PLevel e (fun a => k a * μ a) n :=
  ⟨fun a => mul_nonneg (Nat.cast_nonneg _) (h.nonneg a),
    ((h.sample.iid (.fin hk)).map (f := fun _ x => ∑ i, x i) (by ptime)).congr fun a => poisson_mul_eq_sum (h.nonneg a) _⟩

@[ptime] theorem oApprox_poisson (h : PLevel e μ n) : OApprox e (fun a => poisson (n a) (μ a)) O := h.sample.oApprox

end RingLPN
