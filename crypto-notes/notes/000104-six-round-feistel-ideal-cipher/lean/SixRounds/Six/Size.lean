import SixRounds.Six.Size.Generic
import SixRounds.Six.Size.Counting
import SixRounds.Six.Size.Footprint
import SixRounds.Six.Coincidences
import Shared.LinearAlgebra.Binomial

/-!
# The size of the table

With high probability, the points that the real world uses for `q` queries lie in a set of at most `306 q²` points to which
no closure rule applies. The simulator never leaves such a set, which is why it stops.

The set is the closure of the footprint. It is small unless a short sum of the footprint's outputs is zero (`Size.Counting`),
and it is closed unless there is a coincidence among its values (`Size.Closure`, `Size.Generic`).
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

open Classical

variable {K W α : Type} [AddCommGroup W] [Module F2 W] [Finite W]

namespace Size

/-- A new output is unlikely to be a sum of at most seven earlier ones. -/
theorem exists_rare_outputs (F₀ : Point K W → W) (B : Finset (Point K W)) : ∃ bad : W → Prop,
    (unif W).pr bad ≤ (B.card + 1) ^ 7 / Nat.card W ∧
      ∀ F p, (∀ p ∈ B, F p = F₀ p) → Sidon F B → ¬bad (F p) → Sidon F ↑(insert p B) := by
  have := Fintype.ofFinite W
  refine ⟨(· ∈ ((Finset.range 8).biUnion (B.powersetCard ·)).image (∑ p ∈ ·, F₀ p)), ?_,
    fun F p same sidon good s sub card sum => ?_⟩
  · rw [pr_unif_mem, Nat.card_eq_fintype_card]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    norm_cast
    exact Finset.card_image_le.trans <| Finset.card_biUnion_le.trans <| by
      simpa only [Finset.card_powersetCard] using Nat.sum_choose_le_add_one_pow B.card 7
  have rest : s.erase p ⊆ B := Finset.subset_insert_iff.1 sub
  by_cases hp : p ∈ s
  · simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_range] at good
    refine (good ⟨s.erase p, ⟨_, (Finset.card_erase_lt_of_mem hp).trans_le card, rest, rfl⟩, ?_⟩).elim
    rw [← Finset.sum_congr rfl fun p hp => same p (rest hp), ← xor_eq_zero, Finset.sum_erase_add _ _ hp, sum]
  · exact sidon s (by rwa [Finset.erase_eq_of_notMem hp] at rest) card sum

variable [Finite K]

/-- Reveal the points `B F` one by one, as the algorithm `A` reads them; `B₀` holds those revealed so far. Each has a small
chance to complete a vanishing sum. If none does, then only a coincidence can keep the closure from being closed. -/
theorem atMost_failure {S B : (Point K W → W) → Set (Point K W)} (base : ∀ F, B F ⊆ S F)
    (within : ∀ F, Sidon F (B F) → closure F (B F) ⊆ S F) {T n : ℕ} (A : QueryAlg (Point K W) W α) (hA : A.AtMost n)
    {B₀ : Finset (Point K W)} (room : B₀.card + n ≤ T) {R : List (Expr K W)} {X : (Point K W → W) → Prop} {F₀ : Point K W → W}
    (hX : ∀ F, X F → (∀ p ∈ B₀, F p = F₀ p) ∧ Sidon F B₀ ∧ (∀ δ : Point K W → F2, (∀ p ∈ B₀, δ p = 0) → Keeps F R δ) ∧
      (∀ p, p ∈ B F ↔ p ∈ B₀ ∨ p ∈ A.asked F) ∧ (Sidon F (B F) → ¬Closed F (closure F (B F)))) :
    AtMost S R X (n * ((T + 1) ^ 7 / Nat.card W)) := by
  induction A generalizing n B₀ R X F₀ with
  | ret =>
    have all (F) (hF : X F) : B F = B₀ := Set.ext fun p => by simpa using (hX F hF).2.2.2.1 p
    have sidon (F) (hF : X F) : Sidon F (B F) := all F hF ▸ (hX F hF).2.1
    exact (atMost_not_closed (B := B₀) (fun F F' h h' p hp => ((hX F h).1 p hp).trans ((hX F' h').1 p hp).symm)
      (fun F hF => (hX F hF).2.2.1) (fun F hF => all F hF ▸ within F (sidon F hF))
      fun F hF => all F hF ▸ (hX F hF).2.2.2.2 (sidon F hF)).mono (fun _ => id) (by positivity)
  | ask p k ih =>
    obtain _ | n := n
    · simp at hA
    rw [QueryAlg.atMost_ask_succ] at hA
    by_cases old : p ∈ B₀
    · refine (ih (F₀ p) (hA _) (B₀ := B₀) (X := X) (F₀ := F₀) (by omega) fun F hF => ?_).mono (fun _ => id) (by gcongr; omega)
      obtain ⟨same, sidon, keeps, mem, bad⟩ := hX F hF
      exact ⟨same, sidon, keeps, fun u => by rw [mem, QueryAlg.asked_ask, same p old]; grind, bad⟩
    obtain ⟨bad, rare, good⟩ := exists_rare_outputs F₀ B₀
    refine (AtMost.reveal (X := X) (.call p.1 p.2.1 (.word p.input))
      (fun w => n * ((T + 1) ^ 7 / Nat.card W) + if bad w then 1 else 0)
      (fun F hF => ⟨trivial, base F (((hX F hF).2.2.2.1 p).2 (by simp))⟩)
      (fun F hF => ⟨Pi.single p 1, (hX F hF).2.2.1 _ fun u hu => Pi.single_eq_of_ne (by grind) _, by simp⟩)
      fun w => ?_).mono (fun _ => id) ?_
    · split_ifs with hw
      · exact .trivial (by positivity) fun _ _ => le_add_of_nonneg_left (by positivity)
      rw [add_zero]
      refine ih w (hA w) (B₀ := insert p B₀) (F₀ := Function.update F₀ p w)
        (by have := Finset.card_insert_le p B₀; omega) fun F ⟨hF, (val : F p = w)⟩ => ?_
      obtain ⟨same, sidon, keeps, mem, bad⟩ := hX F hF
      exact ⟨by clear * - same val; grind, good F p same sidon (val ▸ hw),
        fun δ h => List.forall_mem_cons.2 ⟨h p (by simp), keeps δ fun u hu => h u (by simp [hu])⟩,
        fun u => by rw [mem, QueryAlg.asked_ask, val]; clear * -; grind, bad⟩
    · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, Nat.cast_succ, add_one_mul]
      exact add_le_add le_rfl (rare.trans (by gcongr; omega))

omit [Module F2 W] [Finite W] [Finite K] in
/-- The footprint has at most `q` points in each round. -/
theorem few_footprint (F : Point K W → W) {D : Distinguisher K W} {q : ℕ}
    (hD : D.AtMost q) (i : Fin 6) : Few (fun p : K × W => (i, p) ∈ footprint F D) q :=
  (Few.choices (P := (· ∈ D.asked (realWorld F))) (R := fun z p => (i, p) ∈ pointsOf F z) (n := 1)
    (.of_finset _ (hD.card_le _) fun _ => List.mem_toFinset.2)
    fun _ p hp => .of_finset {p} (by simp) fun _ hp' => by simpa using eq_of_mem_pointsOf hp' hp rfl).mono (by omega)
    fun _ => List.mem_flatMap.1

end Size

open Size in
/-- **The table has `O(q²)` points** (Lemma 16.8). -/
theorem table_small [Finite K] {q : ℕ} (hq : 1 ≤ q) {D : Distinguisher K W} (hD : D.AtMost q) :
    1 - 2 ^ 38 * q ^ 8 / Nat.card W ≤ (randomOracle (Point K W) W).pr fun F => ∃ S, Confined (306 * q ^ 2) D F S := by
  obtain ⟨A, hA, asked⟩ := exists_reader D hD
  let B (F : Point K W → W) : Set (Point K W) := {p | p ∈ footprint F D}
  -- The observer reads the closure if that is small, and otherwise only the footprint.
  have exists_set (F) : ∃ S : Finset (Point K W),
      S.card ≤ 306 * q ^ 2 ∧ B F ⊆ S ∧ (Sidon F (B F) → Size.closure F (B F) = S) := by
    by_cases sidon : Sidon F (B F)
    · have few : (Size.closure F (B F)).encard ≤ _ := Sparse.few_closure ⟨sidon, few_footprint F hD⟩
      obtain ⟨S, eq⟩ := (Size.closure F (B F)).toFinite.exists_finset_coe
      rw [← eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at few
      exact ⟨S, few, eq ▸ Size.subset_closure, fun _ => eq.symm⟩
    · exact ⟨_, (hA.card_le F).trans (by nlinarith), fun p hp => List.mem_toFinset.2 (asked F ▸ hp), (absurd · sidon)⟩
  choose S small base eq using exists_set
  have fails := AtMost.sound small <| atMost_failure base (fun F h => (eq F h).subset) (T := 6 * q) A hA (B₀ := ∅) (by simp)
    (F₀ := 0) (X := fun F => ¬(Sidon F (B F) ∧ Closed F (Size.closure F (B F))))
    fun F h => ⟨by simp, fun s h _ _ => Finset.subset_empty.1 h, by simp [Keeps], fun p => by simp [B, asked], not_and.1 h⟩
  rw [Law.pr_not] at fails
  refine le_trans ?_ (Law.pr_mono _ (E := fun F => Sidon F (B F) ∧ Closed F (Size.closure F (B F))) fun F ⟨sidon, closed⟩ =>
    ⟨S F, small F, eq F sidon ▸ closed, fun z hz => covers_of_pointsOf fun p hp => base F (List.mem_flatMap.2 ⟨z, hz, hp⟩)⟩)
  rw [sub_le_comm]
  refine fails.trans ?_
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  exact_mod_cast calc 6 * q * (6 * q + 1) ^ 7 + (2 * (306 * q ^ 2) + 3) ^ 4
    _ ≤ 6 * q * (7 * q) ^ 7 + (615 * q ^ 2) ^ 4 := by gcongr <;> omega
    _ = (6 * 7 ^ 7 + 615 ^ 4) * q ^ 8 := by ring
    _ ≤ 2 ^ 38 * q ^ 8 := Nat.mul_le_mul_right _ (by norm_num)

end SixRounds.Six
