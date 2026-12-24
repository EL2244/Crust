import BlockCiphers.SchemeSecurity.PseudorandomTables.SmallBiasTables

/-! A circuit that rejects all short sums of products and accepts a fraction 2^-j of all tables yields a larger one
that accepts half and rejects all slightly shorter sums (`amplifyStatement`). Each step takes the OR of the circuit
and its shift by a table with few terms. -/

noncomputable section
namespace Pke.Natural
open Finset Classical Pke.Keys Pke.BiasedNoise.Node

theorem Avoider.mono {Y : Type} [Finite Y] {G G' : Set (Y → F2)} {Z Z' : ℕ} {α α' : ℝ} (h : Avoider G Z α)
    (hG : G' ⊆ G) (hZ : Z ≤ Z') (hα : α' ≤ α) : Avoider G' Z' α' :=
  let ⟨A, c, d, r⟩ := h
  ⟨A, c.mono hZ, hα.trans d, fun T hT => r T (hG hT)⟩

theorem FormsN.mono {X : Type} {T : Table X} {t R R' : ℕ} (h : FormsN T t R) (le : R ≤ R') : FormsN T t R' :=
  fun D hD => (h D hD).mono le

theorem pr_eq {Y : Type} [Fintype Y] (A : (Y → F2) → F2) :
    (unif (Y → F2)).pr (fun T => A T = 1) = (∑ T, if A T = 1 then (1 : ℝ) else 0) / Fintype.card (Y → F2) := by
  rw [pr_unif, Finset.card_filter]
  push_cast
  rfl

theorem step {n t R Z : ℕ} {α : ℝ} (ht : 2 ≤ t)
    (h : Avoider {T : Table (Fin n) | FormsN T t (R + (n * (2 * n + 1) + 1))} Z α) :
    Avoider {T : Table (Fin n) | FormsN T t R} (Z + (Z + 1) + 1) (min (1 / 2) (5 / 4 * α)) := by
  obtain ⟨A, circ, dens, rej⟩ := h
  obtain ⟨⟨a, g⟩, little⟩ := exists_shift
    (fun ω : (Fin n → Fin (2 * n + 1)) × (Fin (n * (2 * n + 1) + 1) → F2) => shift ω.1 ω.2) (bias_shift n)
    (fun T => if A T = 1 then 1 else 0) fun T => by split_ifs <;> simp
  dsimp only at little
  have forms := formsN_shift ht a g
  generalize shift a g = s at little forms
  refine ⟨fun T => A T + A (T + s) + A T * A (T + s),
    circ.op (fun p q => p + q + p * q) (circ.comp_add_const s), ?_, fun T hT => ?_⟩
  · let _ : DecidableEq (Fin n → F2) := fun _ _ => propDecidable _
    rw [pr_eq] at dens ⊢
    have each (T : Table (Fin n)) : (if A T + A (T + s) + A T * A (T + s) = 1 then (1 : ℝ) else 0) =
        (if A T = 1 then 1 else 0) + (if A (T + s) = 1 then 1 else 0) -
          (if A T = 1 then 1 else 0) * if A (T + s) = 1 then 1 else 0 := by
      generalize A T = p; generalize A (T + s) = q
      rcases F2.eq_zero_or_one p with rfl | rfl <;> rcases F2.eq_zero_or_one q with rfl | rfl
      · simp
      · simp
      · simp
      · rw [ite_eq_left (by decide)]; simp
    simp only [each]
    rw [sum_sub_distrib, sum_add_distrib, sum_shift (fun T => if A T = 1 then (1 : ℝ) else 0) s]
    have below : (∑ T, (if A T = 1 then (1 : ℝ) else 0) * if A (T + s) = 1 then 1 else 0) ≤
        ∑ T, if A T = 1 then (1 : ℝ) else 0 := Finset.sum_le_sum fun T _ => by split_ifs <;> simp
    have nn : (0 : ℝ) ≤ ∑ T, if A T = 1 then (1 : ℝ) else 0 := Finset.sum_nonneg fun T _ => by split_ifs <;> simp
    have pos : (0 : ℝ) < Fintype.card ((Fin n → F2) → F2) := Nat.cast_pos.2 Fintype.card_pos
    generalize (∑ T, (if A T = 1 then (1 : ℝ) else 0) * if A (T + s) = 1 then 1 else 0) = o at *
    generalize (∑ T, if A T = 1 then (1 : ℝ) else 0) = x at *
    generalize (Fintype.card ((Fin n → F2) → F2) : ℝ) = N at *
    rw [le_div_iff₀ pos] at dens ⊢
    rcases le_total x (N / 2) with le | le
    · refine (mul_le_mul_of_nonneg_right (min_le_right ..) pos.le).trans ?_
      have h1 : x ^ 2 ≤ x * (N / 2) := by rw [sq]; exact mul_le_mul_of_nonneg_left le nn
      have h2 : N * (4 * o) ≤ N * (3 * x) := by linarith
      have h3 := le_of_mul_le_mul_left h2 pos
      linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left ..) pos.le).trans ?_
      linarith
  · have h1 : A T = 0 := rej T (FormsN.mono hT (Nat.le_add_right ..))
    have h2 : A (T + s) = 0 := rej _ fun D hD => (hT D hD).add (forms D hD)
    simp only [h1, h2, add_zero, mul_zero]

theorem steps {n t : ℕ} (ht : 2 ≤ t) (i : ℕ) : ∀ {R Z : ℕ} {α : ℝ},
    Avoider {T : Table (Fin n) | FormsN T t (R + i * (n * (2 * n + 1) + 1))} Z α →
    Avoider {T : Table (Fin n) | FormsN T t R} (2 ^ i * (Z + 2)) (min (1 / 2) ((5 / 4) ^ i * α)) := by
  induction i with
  | zero =>
    intro R Z α h
    rw [zero_mul, add_zero] at h
    exact h.mono (fun _ h => h) (by rw [pow_zero]; omega) ((min_le_right ..).trans (by simp))
  | succ i ih =>
    intro R Z α h
    rw [add_one_mul, ← add_assoc] at h
    refine (ih (step ht h)).mono (fun _ h => h) (le_of_eq (by ring)) (le_min (min_le_left ..) ?_)
    have one : (1 : ℝ) ≤ (5 / 4) ^ i := one_le_pow₀ (by norm_num)
    rcases le_total (1 / 2) (5 / 4 * α) with le | le
    · rw [min_eq_left le]
      exact (min_le_left ..).trans (by linarith)
    · rw [min_eq_right le]
      exact (min_le_right ..).trans (le_of_eq (by ring))

theorem amplifyStatement : AmplifyStatement := by
  refine ⟨8, fun n t R Z j ht h => ?_⟩
  have terms : 4 * j * (n * (2 * n + 1) + 1) ≤ 8 * j * (n + 1) ^ 2 := by
    have : n * (2 * n + 1) + 1 ≤ 2 * (n + 1) ^ 2 := by nlinarith
    calc _ ≤ 4 * j * (2 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  refine (steps ht (4 * j) (h.mono (fun T hT => FormsN.mono hT (Nat.add_le_add_left terms R)) le_rfl le_rfl)).mono
    (fun _ h => h) (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
      (by have := Nat.two_pow_pos n; omega)) (le_min le_rfl ?_)
  have : (2 : ℝ) ^ j ≤ (5 / 4) ^ (4 * j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have pos : (0 : ℝ) < 2 ^ j := by positivity
  linarith

end Pke.Natural
