import QuantumEvenMansour.Basic.Paths
import QuantumEvenMansour.Reductions.Lookups

/-! # Gluing two segments into one sequence of rounds

Two segments of m + 1 rounds give 2m + 1 rounds, of which the middle one is the composition of the last round of the first
segment and the first round of the second. Any further rounds are fixed. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv
open scoped BigOperators
variable {X : Type} {ℓ m R : ℕ}

/-- Round `i` of the glued sequence. The segments are `ω`, and the later rounds are those of `rest`. -/
def glue (rest : Fin R → Perm X) (ω : Bool × Fin (m + 1) → Perm X) (i : ℕ) : Perm X :=
  if h : i < m then ω (false, ⟨i, by omega⟩)
  else if i = m then ω (true, 0) * ω (false, Fin.last m)
  else if h : i - m < m + 1 then ω (true, ⟨i - m, h⟩)
  else if h : i < R then rest ⟨i, h⟩ else 1

theorem shallow_glue (rest : Fin R → Perm X) {i : ℕ} (h : i ≠ m) :
    Shallow fun ω : Bool × Fin (m + 1) → Perm X => glue rest ω i := by
  by_cases first : i < m
  · simp only [glue, dite_eq_left first]; exact shallow_round _
  by_cases second : i - m < m + 1
  · simp only [glue, dite_eq_right first, ite_eq_right h, dite_eq_left second]; exact shallow_round _
  · simp only [glue, dite_eq_right first, ite_eq_right h, dite_eq_right second]; exact shallow_const _

theorem glue_middle (rest : Fin R → Perm X) (ω : Bool × Fin (m + 1) → Perm X) :
    glue rest ω m = ω (true, 0) * ω (false, Fin.last m) := by simp [glue]

theorem simulable_glue (rest : Fin R → Perm X) (i : ℕ) : Simulable fun ω : Bool × Fin (m + 1) → Perm X => glue rest ω i := by
  by_cases h : i = m
  · simp only [h, glue_middle]; exact (shallow_round _).mul (shallow_round _)
  · exact (shallow_glue rest h).simulable

/-- The glued rounds are independent and uniform. -/
theorem expect_glue [Fintype X] [DecidableEq X] (f : (Fin R → Perm X) → ℝ) :
    𝔼 rest : Fin R → Perm X, 𝔼 ω : Bool × Fin (m + 1) → Perm X, f (fun i => glue rest ω i) = 𝔼 P : Fin R → Perm X, f P := by
  have uniform :
      (law fun (p : (Fin R → Perm X) × (Bool × Fin (m + 1) → Perm X)) (i : Fin R) => glue p.1 p.2 i) = unif _ := by
    refine law_eq_unif_of_symm fun a b => ?_
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Perm X, ∀ i : Fin R, d i = a i * (b i)⁻¹ :=
      ⟨fun i => if h : i < R then a ⟨i, h⟩ * (b ⟨i, h⟩)⁻¹ else 1, fun i => dite_eq_left i.2⟩
    let g : (Fin R → Perm X) × (Bool × Fin (m + 1) → Perm X) :=
      (fun i => d i, fun c => if c.1 then d (m + c.2) else if (c.2 : ℕ) < m then d c.2 else 1)
    refine ⟨Equiv.mulLeft g, fun p => ?_⟩
    have moved (i : Fin R) : glue (g * p).1 (g * p).2 i = d i * glue p.1 p.2 i := by
      unfold glue
      split_ifs with first middle second later
      · simp [g, first]
      · simp [g, middle, mul_assoc]
      · simp [g, show m + (i - m) = i by omega]
      · rfl
      · exact (later i.2).elim
    simp only [funext_iff, coe_mulLeft, moved]
    exact forall_congr' fun i => by rw [hd, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]
  rw [← expect_comp_of_uniform uniform f, expect_prod_type]

variable [AddCommGroup X]

theorem segment_succ (k : ℕ → X) (P : Fin (ℓ + 1) → Perm X) :
    segment k P = segment (fun c => k (c + 1)) (fun c => P c.succ) * P 0 * Equiv.addRight (k 0) := rfl

theorem segment_last (k : ℕ → X) (P : Fin (ℓ + 1) → Perm X) :
    segment k P = P (Fin.last ℓ) * Equiv.addRight (k ℓ) * segment k fun c : Fin ℓ => P c.castSucc := by
  induction ℓ generalizing k with
  | zero => simp [segment]
  | succ ℓ ih =>
    rw [segment_succ k P, ih, segment_succ k]
    simp only [mul_assoc]
    rfl

theorem segment_congr {k k' : ℕ → X} {P P' : Fin ℓ → Perm X} (keys : ∀ c < ℓ, k c = k' c) (same : ∀ c, P c = P' c) :
    segment k P = segment k' P' := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [segment_last, segment_last, same, keys ℓ (by omega), ih (fun c h => keys c (by omega)) fun c => same c.castSucc]

theorem segment_add (k : ℕ → X) (P : ℕ → Perm X) (a b : ℕ) :
    segment k (fun c : Fin (a + b) => P c) =
      segment (fun c => k (a + c)) (fun c : Fin b => P (a + c)) * segment k fun c : Fin a => P c := by
  induction b with
  | zero => exact (one_mul _).symm
  | succ b ih =>
    refine (segment_last (ℓ := a + b) k _).trans ?_
    rw [segment_last (ℓ := b), mul_assoc _ (segment _ _)]
    exact congrArg (P (a + b) * Equiv.addRight (k (a + b)) * ·) ih

/-- The keys `halves` of the two segments are `k 1, …, k (2 * m)`. -/
structure AreHalves (m : ℕ) (k : ℕ → X) (halves : Bool → ℕ → X) : Prop where
  zero : ∀ b, halves b 0 = 0
  first : ∀ c, k (c + 1) = halves false (c + 1)
  second : ∀ c, k (m + (c + 1)) = halves true (c + 1)

/-- The glued rounds compute the two segments, between permutations that do not depend on the segments. -/
theorem segment_glue {k : ℕ → X} {halves : Bool → ℕ → X} (keys : AreHalves m k halves) (long : m + (m + 1) ≤ R)
    (rest : Fin R → Perm X) : ∃ β : Perm X, ∀ ω : Bool × Fin (m + 1) → Perm X,
      segment k (fun i : Fin R => glue rest ω i) = β * twoSegments halves ω * Equiv.addRight (k 0) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le long
  refine ⟨segment (fun c => k (m + (m + 1) + c)) fun c : Fin extra => glue (m := m) rest 1 (m + (m + 1) + c), fun ω => ?_⟩
  have noKey (b : Bool) : Equiv.addRight (halves b 0) = (1 : Perm X) := by rw [keys.zero, addRight_zero]
  have later (c : ℕ) : glue rest ω (m + (m + 1) + c) = glue (m := m) rest 1 (m + (m + 1) + c) := by
    simp only [glue, dite_eq_right (show ¬m + (m + 1) + c < m by omega), ite_eq_right (show ¬m + (m + 1) + c = m by omega),
      dite_eq_right (show ¬m + (m + 1) + c - m < m + 1 by omega)]
  have first : segment (halves false) (fun c => ω (false, c)) * Equiv.addRight (k 0) =
      ω (false, Fin.last m) * Equiv.addRight (k m) * segment k fun c : Fin m => glue rest ω c := by
    rw [segment_congr (P := fun c : Fin m => glue rest ω c) (P' := fun c => ω (false, c.castSucc)) (fun _ _ => rfl)
      fun c => dite_eq_left c.2, ← segment_last k fun c => ω (false, c), segment_succ, segment_succ, noKey, mul_one]
    simp only [keys.first]
  have second : segment (halves true) (fun c => ω (true, c)) * ω (false, Fin.last m) * Equiv.addRight (k m) =
      segment (fun c => k (m + c)) fun c : Fin (m + 1) => glue rest ω (m + c) := by
    have inner (c : Fin m) : glue rest ω (m + (c.succ : ℕ)) = ω (true, c.succ) := by
      have := c.2
      rw [glue, dite_eq_right (by omega), ite_eq_right (by simp), dite_eq_left (by simp)]
      exact congrArg (fun c => ω (true, c)) (Fin.ext (by simp))
    rw [segment_succ, segment_succ, noKey]
    simp only [inner, keys.second, Fin.val_zero, add_zero, glue_middle, mul_one, mul_assoc]
  rw [segment_add k (glue rest ω), segment_add k (glue rest ω), ← second, twoSegments, mul_assoc _ (segment _ _ * _),
    mul_assoc _ (segment (halves false) _), first]
  simp only [later, mul_assoc]

end QuantumEvenMansour.Reduction
