import BraidConjugacy.Counting.Lassos
import BraidConjugacy.Algorithms.Normalise

/-!
# Closest returns are few

The closest returns of a loop to a round loop happen at records, so there are polynomially many. A change of coordinates
makes any transversal round. The paper, whose arcs can have exponentially many closest returns, uses towers instead
(Section 13.2).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {r u : F} {k n : ℕ}

/-- At the vertex `1`, the chord from `1` to `(around 0 k)⁻¹` separates the sides of the first `k` pegs from the
others. -/
theorem around_inv_lt_iff {y : F} (hy : y ∈ Fr 0 n) : (around 0 k)⁻¹ < y ↔ 2 * k < dir y :=
  ⟨fun h => not_le.1 fun le => h.not_ge (le_around_inv_of_dir hy le), fun h =>
    lt_of_dir_lt (by have := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl 0) (le_refl k))); omega)⟩

/-- If `r` crosses a round loop at the vertex `h`, and the way from there to either end `ε` of the round loop closes up
to a simple loop, then `h` is a record. -/
theorem exists_record_of_cross {h ε : F} (hr : IsLoop n r) (hh : h ∈ Fr 0 n) (hk : k ≤ n)
    (cross : Cross h⁻¹ (h⁻¹ * r) 1 (around 0 k)⁻¹) (hε : ε = 1 ∨ ε = (around 0 k)⁻¹) (simple : Simple (h * ε)) :
    ∃ t, IsRecord r (k + 1) t ∧ h = upTo r t := by
  have order : 1 < h⁻¹ ∧ h⁻¹ < (around 0 k)⁻¹ ∧ (around 0 k)⁻¹ < h⁻¹ * r ∨
      1 < h⁻¹ * r ∧ h⁻¹ * r < (around 0 k)⁻¹ ∧ (around 0 k)⁻¹ < h⁻¹ := by
    simp only [Cross, cyc_def, (one_le_loop _).not_gt, false_and, and_false, false_or, or_false] at cross
    clear * - cross; grind
  have separate : 2 * k < dir h⁻¹ ↔ ¬2 * k < dir (h⁻¹ * r) := by
    rw [← around_inv_lt_iff (inv_mem hh), ← around_inv_lt_iff (mul_mem (inv_mem hh) hr.mem)]
    clear * - order; grind
  obtain ⟨t, le, rfl⟩ := Between.exists_upTo (x := r) (m := h) fun e => by rw [mul_one] at e; omega
  have mem (s : ℕ) : behind r s ∈ Fr 0 n := inv_mem (upTo_mem_Fr hr.mem s)
  have small : ε ∈ Fr 0 k := hε.elim (· ▸ one_mem _) (· ▸ inv_mem (around_mem_Fr le_rfl le_rfl))
  -- An earlier thread with the same turn is part of a lift of the return, which must not cross the lift that ends at
  -- `ε`.
  have earlier (s : ℕ) (ks : k + 1 ≤ s) (lt : s < t) (turn : SameTurn r s t) :
      ∃ E, ¬Cross (behind r t) ε (behind r s) E ∧
      behind r s ≠ behind r t ∧ 1 < behind r s ∧ 1 < E ∧ E ≠ ε ∧ behind r s ≠ (around 0 k)⁻¹ ∧
      ((around 0 k)⁻¹ < behind r s ↔ (around 0 k)⁻¹ < behind r t) ∧
      ((around 0 k)⁻¹ < E ↔ (around 0 k)⁻¹ < ahead r t) := by
    obtain ⟨start, finish⟩ := dir_between_positions lt le
    have ne : behind r s * upTo r t ≠ 1 := fun e => behind_ne lt le (eq_inv_of_mul_eq_one_left e)
    have far : dir (behind r s * upTo r t * ε) = dir (behind r s * upTo r t) := dir_mul_of_not_between fun h => by
      have h₁ := dir_of_mem_Fr (h.mem_Fr small)
      have h₂ := dir_of_mem_Fr (inv_mem_iff.1 (h.mem_Fr small))
      rw [finish, behind] at h₁
      rw [start, turn.2, ahead, behind] at h₂
      omega
    have length := norm_behind (x := r) (lt.le.trans le)
    refine ⟨behind r s * upTo r t * ε,
      Apart.not_cross_lifts simple (.inl (inv_mul_cancel_left ..)) (.inl (mul_assoc ..).symm),
      behind_ne lt le, (one_le_loop _).lt_of_ne fun e => ?_, (one_le_loop _).lt_of_ne' ?_,
      fun e => ne (by simpa using e), fun e => ?_,
      by rw [around_inv_lt_iff (mem s), around_inv_lt_iff (mem t), turn.1], ?_⟩
    · rw [← e, FreeGroup.norm_one] at length
      omega
    · rwa [Ne, ← dir_eq_zero, far, dir_eq_zero]
    · rw [e, norm_inv_eq, FreeGroup.norm, toWord_around, length_aroundWord] at length
      omega
    · rw [around_inv_lt_iff (mul_mem (mul_mem (mem s) hh) (Fr_mono le_rfl hk small)),
        around_inv_lt_iff (y := ahead r t) (mul_mem (mem t) hr.mem), far, start, turn.2]
  change 1 < behind r t ∧ behind r t < _ ∧ _ < ahead r t ∨ 1 < ahead r t ∧ ahead r t < _ ∧ _ < behind r t at order
  -- The direction of the crossing and the end `ε` decide whether it is a record to the left or to the right.
  refine ⟨t, ⟨le, ?_⟩, rfl⟩
  rcases order with order | order <;> rcases hε with rfl | rfl <;> [left; right; right; left] <;>
  · intro s ks lt turn
    obtain ⟨E, h⟩ := earlier s ks lt turn
    clear * - h order
    simp only [Cross, cyc_def] at h
    grind

/-- A small simple loop has polynomially many closest returns to a round loop. -/
theorem card_returns_around_le {H : ℕ} {s : F} {X : Finset F} (hr : IsLoop n r) (small : Small H r) (hk : k ≤ n)
    (hs : s = around 0 k ∨ s = (around 0 k)⁻¹) (hX : ∀ u ∈ X, u ∈ returns r s) : X.card ≤ (n + H + 2) ^ 40 := by
  classical
  let T := (Finset.range (r.norm + 1)).filter (IsRecord r (k + 1))
  have round := around_mem_Fr (le_refl 0) hk
  have cover : X ⊆ (T ×ˢ {1, (around 0 k)⁻¹}).image fun p : ℕ × F => upTo r p.1 * p.2 := fun u hu => by
    obtain ⟨cross, simple⟩ := hX u hu
    obtain ⟨h, ε, hh, hε, rfl, moved⟩ : ∃ h ε, h ∈ Fr 0 n ∧ (ε = 1 ∨ ε = (around 0 k)⁻¹) ∧ u = h * ε ∧
        Cross h⁻¹ (h⁻¹ * r) 1 (around 0 k)⁻¹ := by
      rcases hs with rfl | rfl
      · exact ⟨u * around 0 k, _, mul_mem (mem_Fr_of_mem_crossings hr.mem round cross) round, .inr rfl, by simp,
          by simpa using Cross.mul (a := 1) (b := r) (c := u * around 0 k) (d := u) (Or.symm cross) (u * around 0 k)⁻¹⟩
      · exact ⟨u, 1, mem_Fr_of_mem_crossings hr.mem (inv_mem round) cross, .inl rfl, by simp,
          by simpa using Cross.mul cross u⁻¹⟩
    obtain ⟨t, record, rfl⟩ := exists_record_of_cross hr hh hk moved hε simple
    exact Finset.mem_image.2 ⟨(t, ε), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le record.1), record⟩, by simpa using hε⟩, rfl⟩
  refine ((Finset.card_le_card cover).trans Finset.card_image_le).trans ?_
  rw [Finset.card_product, pow_succ _ 39]
  exact Nat.mul_le_mul (card_records_le hr small (Nat.succ_le_succ hk) fun _ h => (Finset.mem_filter.1 h).2)
    (Finset.card_le_two.trans (by omega))

/-- **Two small simple loops have polynomially many closest returns.** -/
theorem card_returns_le : ∃ e : ℕ, ∀ (n H : ℕ) (r s : F), IsLoop n r → IsLoop n s → Small H r → Small H s →
    ∀ X : Finset F, (∀ u ∈ X, u ∈ returns r s) → X.card ≤ (n + H + 2) ^ e := by
  obtain ⟨c, short⟩ := codeLength_normalise
  obtain ⟨e, bound⟩ := PBound.exists_le_pow (n := fun m : ℕ => m + 2)
    (m := fun m => (m + 2 + 3 * poly c (m + 2 - 2)) ^ 40) (PTime.pbound (PolyTime.call
      (g := fun m : ℕ => (m + 3 * poly c (m - 2)) ^ 40) (by polytime) PTree.self)) fun _ => by omega
  refine ⟨e, fun n H r s hr hs sr ss X hX => ?_⟩
  obtain ⟨code, rfl⟩ : ∃ code, loop code = s := ⟨([], s.toWord), by simp [loop, mk_toWord]⟩
  have length : (normalise n code).1.length ≤ poly c (n + H) := by
    refine le_trans ?_ (short n H code hs ss)
    rw [codeLength_eq]
    show _ ≤ (enc (normalise n code).1).size + _ + 1
    have := length_lt_size_enc (normalise n code).1
    omega
  obtain ⟨k, -, hk, standard⟩ := isStandard_normalise hs
  have value := loop_normalise hs
  have on := onStrands_normalise hs
  generalize normalise n code = normal at *
  obtain ⟨w, v⟩ := normal
  have few := card_returns_around_le (s := mk v) (X := X.image (braid (invRev w) • ·))
    (hr.smul (onStrands_invRev.2 on).mem) (sr.smul _) hk (standard.imp (congrArg mk) (congrArg mk)) fun _ h => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      have := (braid (invRev w)).smul_mem_returns.2 (hX u hu)
      rwa [← value, loop, ← mul_smul, show braid (invRev w) * braid w = 1 by simp, one_smul] at this
  rw [Finset.card_image_of_injective _ (Braid.strictMono _).injective] at few
  refine few.trans ((Nat.pow_le_pow_left ?_ _).trans (bound (n + H)))
  simp only [invRev, List.length_reverse, List.length_map, Nat.add_sub_cancel] at length ⊢
  omega

end BraidConjugacy
