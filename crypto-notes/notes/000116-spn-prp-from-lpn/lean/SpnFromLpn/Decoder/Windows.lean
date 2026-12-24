import SpnFromLpn.Decoder.Exchanges
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Part

/-!
# A long random sequence contains any short program (Step 5)

An interval has a window of `W` positions for each instruction of its program. The instruction is executed at the first
position of its window where the deck is in the order that it waits for.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity

variable {Γ ρ ι : Type} {M n W : ℕ} {p : Fin n → Instruction Γ ρ ι} {u u' : Fin (n * W) → Γ} {w w' : ι → F2}

open Classical in
/-- What is done at the position `o`, when the orders of the deck are `u`. -/
def label (p : Fin n → Instruction Γ ρ ι) (u : Fin (n * W) → Γ) (o : Fin (n * W)) : Instruction Γ ρ ι where
  order := u o
  cut := if Minimal (fun j => u (place (block o) j) = (p (block o)).order) (offset o) then (p (block o)).cut else 0
  reads := (p (block o)).reads

/-- The changes in the cuts of an interval: its own errors, and what its program does on the string `w`. -/
def changes (p : Fin n → Instruction Γ ρ ι) (u : Fin (n * W) → Γ) (e : Fin (n * W) → ρ → F2) (w : ι → F2)
    (o : Fin (n * W)) : ρ → F2 :=
  e o + (label p u o).switch w

/-- Every order occurs in every window. -/
def Full (u : Fin (n * W) → Γ) : Prop := ∀ i γ, ∃ j, u (place i j) = γ

/-- The orders in the interval `I`. -/
def part {L : ℕ} (u : Fin (M * L) → Γ) (I : Fin M) (o : Fin L) : Γ := u (place I o)

/-- A label does not depend on later orders. -/
theorem label_congr {o : Fin (n * W)} (same : ∀ i ≤ o, u i = u' i) : label p u o = label p u' o := by
  classical
  obtain ⟨i, j, rfl⟩ := exists_place o
  have : Minimal (fun j => u (place i j) = (p i).order) j ↔ Minimal (fun j => u' (place i j) = (p i).order) j := by
    have early (j') (lt : j' < j) := same (place i j') (place_lt_place_iff.2 lt).le
    simp +contextual only [minimal_iff_forall_lt, early, same _ le_rfl]
  simp only [label, block_place, offset_place, this, same _ le_rfl]

theorem changes_congr (e : Fin (n * W) → ρ → F2) (same : ∀ i j, (p i).reads = some j → w j = w' j) :
    changes p u e w = changes p u e w' := by
  refine funext fun o => congrArg (fun b : F2 => e o + b • (label p u o).cut) ?_
  change wire w (p (block o)).reads = wire w' (p (block o)).reads
  cases h : (p (block o)).reads with
  | none => rfl
  | some j => exact same _ j h

variable [Group Γ] {τ : (ρ → F2) → Γ}

/-- An interval without errors computes its program. -/
theorem total_changes (hτ : IsCut τ) (full : Full u) :
    total (exchanges τ u (changes p u 0 w)) = total fun i => (p i).value τ w := by
  refine (total_blocks _).trans (total_congr fun i => ?_)
  obtain ⟨j, first⟩ := exists_minimal_of_wellFoundedLT _ (full i (p i).order)
  refine (total_eq_single j fun j' ne => ?_).trans ?_
  · have : ¬Minimal (fun j => u (place i j) = (p i).order) j' := fun first' =>
      ne ((first'.le first.prop).antisymm (first.le first'.prop))
    simp [exchanges, changes, label, Instruction.switch, this, exchange_zero hτ]
  · have found : u (place i j) = (p i).order := first.prop
    simp [exchanges, changes, label, Instruction.switch, Instruction.value, first, found]

/-- Once the string is known, the displaced orders of an interval determine its orders. -/
theorem eq_of_displaced_eq {e : Fin (n * W) → ρ → F2}
    (h : displaced τ u (changes p u e w) = displaced τ u' (changes p u' e w)) : u = u' :=
  eq_of_before_mul_eq (congrFun h) fun o same => by simp only [exchanges, changes, label_congr same, same o le_rfl]

variable [Fintype Γ]

/-- A window of `|Γ| r` positions misses a given order with probability at most `2 ^ (-r)`. -/
theorem pr_misses_le {Z : Type} [Finite Z] {r : ℕ} (long : Fintype.card Γ * r ≤ W) {window : Fin W → Z}
    (inj : Function.Injective window) (γ : Γ) : ((unif (Z → Γ)).pr fun u => ∀ j, u (window j) ≠ γ) ≤ 1 / 2 ^ r := by
  have pos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have le : 1 / (Fintype.card Γ : ℝ) ≤ 1 := pr_unif_eq γ ▸ Law.pr_le_one _ _
  have half : (1 - 1 / (Fintype.card Γ : ℝ)) ^ Fintype.card Γ ≤ 1 / 2 :=
    (Real.one_sub_pow_le_inv (by positivity) le _).trans_eq (by rw [mul_one_div_cancel pos.ne']; norm_num)
  calc _ = (1 - 1 / (Fintype.card Γ : ℝ)) ^ W := by
        rw [pr_unif_comp (law_restrict inj) fun v => ∀ j, v j ≠ γ, pr_unif_forall (· ≠ γ), Law.pr_not, pr_unif_eq,
          Fintype.card_fin]
    _ ≤ (1 - 1 / (Fintype.card Γ : ℝ)) ^ (Fintype.card Γ * r) :=
        pow_le_pow_of_le_one (sub_nonneg.2 le) (sub_le_self _ (by positivity)) long
    _ ≤ 1 / 2 ^ r := by
        rw [pow_mul, ← one_div_pow]
        exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 le) _) half r

/-- All the programs fit, except with probability `2 ^ (-T)`. -/
theorem pr_not_full_le {T : ℕ} (long : Fintype.card Γ * (T + T) ≤ W) (few : M * (n * Fintype.card Γ) ≤ 2 ^ T) :
    ((unif (Fin (M * (n * W)) → Γ)).pr fun u => ¬∀ I, Full (part u I)) ≤ 1 / 2 ^ T := by
  have each (k : Fin M × Fin n × Γ) := pr_misses_le long (window := fun j => place k.1 (place k.2.1 j))
    (fun j j' e => by simpa using congrArg (fun p => offset (offset p)) e) k.2.2
  refine (Law.pr_mono _ fun u h => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans ?_)
  · simp only [Full, not_forall, not_exists] at h
    obtain ⟨I, i, γ, h⟩ := h
    exact ⟨(I, i, γ), h⟩
  · have : (Fintype.card (Fin M × Fin n × Γ) : ℝ) ≤ 2 ^ T := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast few
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by rw [pow_add]; field_simp)

end SpnFromLpn.Decoder
