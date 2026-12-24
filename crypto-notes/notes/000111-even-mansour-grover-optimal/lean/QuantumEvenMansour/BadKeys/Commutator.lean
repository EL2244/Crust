import QuantumEvenMansour.Basic.Reachable

/-! # Functions of the database that change slowly

If a random new entry hardly changes a function of the database, then multiplication by that function almost commutes with
compression. For an indicator function this is the paper's transition bound, with a larger constant. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Blocks Matrix
open Fintype (card)
open scoped BigOperators
variable {ρ X ι κ : Type} [DecidableEq ρ] [Fintype X] [DecidableEq X] {x : Point ρ X} {J : Database ρ X} {s t : ℕ}

/-- The mean of `F` over the extensions of `J` at `x`. -/
def overAnswers (x : Point ρ X) (J : Database ρ X) (F : Database ρ X → ℝ) : ℝ :=
  𝔼 y ∈ free x.2 (J x.1), F (extend x J y)

/-- A small database has at least N / 2 extensions. -/
theorem overAnswers_le (few : Few X t) (bounded : Bounded t J) {F : Database ρ X → ℝ} {c S : ℝ} (G : X → ℝ) (hS : 0 ≤ S)
    (each : ∀ y ∈ free x.2 (J x.1), F (extend x J y) ≤ c + G y) (total : ∑ y ∈ free x.2 (J x.1), G y ≤ S) :
    overAnswers x J F ≤ c + 2 * S / card X := by
  have small : (2 * #(J x.1) : ℝ) < card X := by
    unfold Few at few
    exact_mod_cast (show 2 * #(J x.1) < card X by nlinarith [(bounded x.1).2])
  have size := card_free x.2 (bounded x.1).1
  have nonneg : (0 : ℝ) ≤ #(J x.1) := Nat.cast_nonneg _
  have pos : (0 : ℝ) < card X := by linarith
  have rest : S ≤ 2 * S / card X * #(free x.2 (J x.1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, size]
    nlinarith
  have sum := sum_le_sum each
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at sum
  rw [overAnswers, expect_eq_sum_div_card, div_le_iff₀ (by linarith)]
  linarith

theorem block_commutator_le (base : IsBase x J) (a g : Database ρ X → ℝ) :
    blockSum x (fun I => (a I * compress x g I - compress x (fun I => a I * g I) I) ^ 2) J ≤
      overAnswers x J (fun I => (a I - a J) ^ 2) * (8 * blockSum x (fun I => g I ^ 2) J) := by
  have pos := card_free_pos base.1 base.2
  rw [overAnswers, expect_eq_sum_div_card]
  obtain ⟨V, hV⟩ : ∃ V, V = (∑ y ∈ free x.2 (J x.1), (a (extend x J y) - a J) ^ 2) / #(free x.2 (J x.1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ y ∈ free x.2 (J x.1), g (extend x J y) ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ y ∈ free x.2 (J x.1), (a (extend x J y) - a J) * g (extend x J y)) /
    √(#(free x.2 (J x.1))) := ⟨_, rfl⟩
  have V_nonneg : 0 ≤ V := hV ▸ div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) pos.le
  have G_nonneg : 0 ≤ G := hG ▸ sum_nonneg fun _ _ => sq_nonneg _
  have shift : overlap x (fun I => a I * g I) J = a J * overlap x g J - u := by
    simp only [overlap, hu, sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  have u_small : u ^ 2 ≤ V * G := by
    rw [hu, hV, hG, div_pow, Real.sq_sqrt pos.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) pos.le
  have overlap_small : overlap x g J ^ 2 ≤ 2 * (g J ^ 2 + G) := by
    have : ((∑ y ∈ free x.2 (J x.1), g (extend x J y)) / √(#(free x.2 (J x.1)))) ^ 2 ≤ G := by
      rw [div_pow, Real.sq_sqrt pos.le, div_le_iff₀' pos, hG]
      exact sq_sum_le_card_mul_sum_sq
    rw [overlap]
    linarith [sq_nonneg (g J + (∑ y ∈ free x.2 (J x.1), g (extend x J y)) / √(#(free x.2 (J x.1))))]
  have each : ∀ y ∈ free x.2 (J x.1),
      (a (extend x J y) * compress x g (extend x J y) - compress x (fun I => a I * g I) (extend x J y)) ^ 2 ≤
        (2 * overlap x g J ^ 2 * (a (extend x J y) - a J) ^ 2 + 2 * u ^ 2) / #(free x.2 (J x.1)) := fun y hy =>
    calc _ = (((a (extend x J y) - a J) * overlap x g J + u) / √(#(free x.2 (J x.1)))) ^ 2 := by
          rw [compress_extend base hy, compress_extend base hy, shift]
          ring
      _ ≤ _ := by
          rw [div_pow, Real.sq_sqrt pos.le]
          exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ((a (extend x J y) - a J) * overlap x g J - u)]) pos.le
  have extensions := sum_le_sum each
  rw [← sum_div, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ pos.ne', ← hV] at extensions
  rw [blockSum, blockSum, compress_base base, compress_base base, shift, ← hV, ← hG]
  linarith [mul_le_mul_of_nonneg_left overlap_small V_nonneg, mul_nonneg V_nonneg G_nonneg,
    mul_nonneg V_nonneg (sq_nonneg (g J))]

/-- Multiplies the component of each database `I` by `a I`. -/
def scale (a : Database ρ X → ℝ) (h : Database ρ X → ι → ℝ) : Database ρ X → ι → ℝ := fun I i => a I * h I i

variable [Fintype ρ] [Fintype ι] {h : Database ρ X → ι → ℝ}

/-- The commutator of a random function `a K` with a compression is controlled by any increasing bound `b` on the mean
squared change of that function. -/
theorem expect_commutator_le [Fintype κ] (a : κ → Database ρ X → ℝ) {b : Database ρ X → ℝ} (nonneg : ∀ I, 0 ≤ b I)
    (mono : Monotone b)
    (slow : ∀ x J, IsBase x J → Bounded t J → 𝔼 K, overAnswers x J (fun I => (a K I - a K J) ^ 2) ≤ b J)
    (reach : Reachable t h) (x : ι → Option (Point ρ X)) :
    𝔼 K, ∑ I, sqLen (scale (a K) (compressAt x h) I - compressAt x (scale (a K) h) I) ≤ 8 * ∑ I, b I * sqLen (h I) := by
  have one (x : Point ρ X) (g : Database ρ X → ℝ) (hg : ∀ I, g I ≠ 0 → Bounded t I) :
      ∑ I, 𝔼 K, (a K I * compress x g I - compress x (fun I => a K I * g I) I) ^ 2 ≤ ∑ I, 8 * (b I * g I ^ 2) := by
    rw [sum_eq_sum_blocks x, sum_eq_sum_blocks x fun I => 8 * (b I * g I ^ 2)]
    refine add_le_add (sum_le_sum fun I mem => ?_) (sum_le_sum fun J mem => ?_)
    · simpa [compress_of_not_matching (mem_filter.1 mem).2] using mul_nonneg (nonneg I) (sq_nonneg (g I))
    have base := (mem_filter.1 mem).2
    have weight : 0 ≤ 8 * blockSum x (fun I => g I ^ 2) J :=
      mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    calc _ = 𝔼 K, blockSum x (fun I => (a K I * compress x g I - compress x (fun I => a K I * g I) I) ^ 2) J := by
          simp only [blockSum, expect_add_distrib, expect_sum_comm]
      _ ≤ _ := (expect_le_expect fun K _ => block_commutator_le base (a K) g).trans (expect_mul ..).ge
      _ ≤ b J * (8 * blockSum x (fun I => g I ^ 2) J) := by
          by_cases bounded : Bounded t J
          · exact mul_le_mul_of_nonneg_right (slow x J base bounded) weight
          have zero (I) (le : J ≤ I) : g I = 0 := by_contra fun h => bounded (bounded_of_le (hg I h) le)
          simp [blockSum, zero J le_rfl, zero _ (le_extend x J _)]
      _ ≤ _ := by
          simp only [blockSum, mul_add, mul_sum]
          refine add_le_add (by linarith) (sum_le_sum fun y _ => ?_)
          linarith [mul_le_mul_of_nonneg_right (mono (le_extend x J y)) (sq_nonneg (g (extend x J y)))]
  simp only [sqLen, expect_sum_comm, mul_sum, Pi.sub_apply, scale, compressAt]
  rw [sum_comm, sum_comm (f := fun I i => 8 * (b I * h I i ^ 2))]
  refine sum_le_sum fun i _ => ?_
  cases x i with
  | none => exact sum_le_sum fun I _ => by simpa using mul_nonneg (nonneg I) (sq_nonneg (h I i))
  | some x => exact one x (h · i) (reach.bounded i)

/-- An increasing function with a small relative change has a second moment that grows slowly during an experiment. -/
theorem sqrt_moment_le {a : Database ρ X → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (empty : a (fun _ => ∅) = 1)
    (mono : Monotone fun I => a I ^ 2)
    (slow : ∀ x J, IsBase x J → Bounded t J → overAnswers x J (fun I => (a I - a J) ^ 2) ≤ θ ^ 2 / 8 * a J ^ 2)
    (reach : Reachable s h) (le : s ≤ t) : √(∑ I, a I ^ 2 * sqLen (h I)) ≤ (1 + θ) ^ s := by
  induction reach with
  | start s v hv =>
    refine le_trans (Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩) (one_le_pow₀ (by linarith))
    simpa [apply_ite sqLen, empty] using hv
  | map M hM _ ih =>
    exact (Real.sqrt_le_sqrt (sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hM I _) (sq_nonneg _))).trans (ih le)
  | @compress s ι _ h x reach ih =>
    have scaled (h : Database ρ X → ι → ℝ) : ∑ I, sqLen (scale a h I) = ∑ I, a I ^ 2 * sqLen (h I) := by
      simp only [sqLen, scale, mul_pow, mul_sum]
    have triangle (u v : Database ρ X → ι → ℝ) :
        √(∑ I, sqLen (u I)) ≤ √(∑ I, sqLen (v I)) + √(∑ I, sqLen (u I - v I)) := by
      simpa [sqLen, Fintype.sum_prod_type] using
        sqrt_sqLen_add_le (fun p : Database ρ X × ι => v p.1 p.2) fun p => u p.1 p.2 - v p.1 p.2
    have commutator : √(∑ I, sqLen (scale a (compressAt x h) I - compressAt x (scale a h) I)) ≤
        θ * √(∑ I, a I ^ 2 * sqLen (h I)) := by
      have := expect_commutator_le (fun _ : Unit => a) (b := fun I => θ ^ 2 / 8 * a I ^ 2) (fun I => by positivity)
        (mono.const_mul (by positivity)) (by simpa only [Fintype.expect_const] using slow)
        (reach.mono (Nat.le_of_succ_le le)) x
      simp only [Fintype.expect_const, mul_assoc, ← mul_sum] at this
      rw [← Real.sqrt_sq hθ, ← Real.sqrt_mul (sq_nonneg θ)]
      exact Real.sqrt_le_sqrt (by linarith)
    have step := triangle (scale a (compressAt x h)) (compressAt x (scale a h))
    rw [sum_sqLen_compressAt, scaled, scaled] at step
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le le)) (show 0 ≤ 1 + θ by linarith)]

end QuantumEvenMansour.BadKeys
