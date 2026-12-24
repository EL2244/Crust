import BraidConjugacy.Braids.Presentation
import BraidConjugacy.Braids.Delete

/-!
# How much an extended word can stretch a loop

A generator stretches a loop by a constant factor, and `t` full twists by a factor proportional to `t`. So the stretch
of an extended word is at most exponential in its size. This is a cruder form of the paper's inequality (18.2).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one map_mul map_inv

variable {K K' j k lo n : ℕ} {β γ : Braid}

theorem norm_map_le (h : F →* F) (short : ∀ i, (h (of i)).norm ≤ k) (x : F) : (h x).norm ≤ k * x.norm := by
  have word (w : Word) : (h (FreeGroup.mk w)).norm ≤ k * w.length := by
    induction w with
    | nil => exact (congrArg FreeGroup.norm (map_one h)).le
    | cons l w ih =>
      have letter : (h (FreeGroup.mk [l])).norm ≤ k := by
        obtain ⟨i, _ | _⟩ := l
        exacts [((congrArg FreeGroup.norm (map_inv h (of i))).trans norm_inv_eq).trans_le (short i), short i]
      rw [show FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w from rfl, map_mul]
      exact (FreeGroup.norm_mul_le _ _).trans (by rw [List.length_cons, Nat.mul_succ]; omega)
  have := word x.toWord
  rwa [mk_toWord] at this

/-- Neither `β` nor its inverse stretches a loop by more than `2 ^ K`. The paper has its norm `‖β‖` for this. -/
structure Gentle (K : ℕ) (β : Braid) : Prop where
  smul (x : F) : (β • x).norm ≤ 2 ^ K * x.norm
  inv_smul (x : F) : (β⁻¹ • x).norm ≤ 2 ^ K * x.norm

theorem gentle_of_generators (h : ∀ i, (β • of i : F).norm ≤ 2 ^ K) (h' : ∀ i, (β⁻¹ • of i : F).norm ≤ 2 ^ K) :
    Gentle K β :=
  ⟨norm_map_le (MulDistribMulAction.toMonoidHom F β) h, norm_map_le (MulDistribMulAction.toMonoidHom F β⁻¹) h'⟩

theorem Gentle.inv (h : Gentle K β) : Gentle K β⁻¹ := ⟨h.inv_smul, by simpa only [inv_inv] using h.smul⟩

theorem Gentle.mono (h : Gentle K β) (le : K ≤ K') : Gentle K' β :=
  have le (x : F) := Nat.mul_le_mul_right x.norm (Nat.pow_le_pow_right Nat.two_pos le)
  ⟨fun x => (h.smul x).trans (le x), fun x => (h.inv_smul x).trans (le x)⟩

theorem Gentle.mul (h : Gentle K β) (h' : Gentle K' γ) : Gentle (K + K') (β * γ) := by
  have key {K K' : ℕ} {β γ : Braid} (h : Gentle K β) (h' : Gentle K' γ) (x : F) :
      ((β * γ) • x).norm ≤ 2 ^ (K + K') * x.norm := by
    rw [mul_smul, pow_add, mul_assoc]
    exact (h.smul _).trans (Nat.mul_le_mul_left _ (h'.smul x))
  exact ⟨key h h', by rw [mul_inv_rev, add_comm]; exact key h'.inv h.inv⟩

theorem Gentle.delete (h : Gentle K β) (S : Finset ℕ) : Gentle K (delete S β) := by
  have key {β : Braid} (h : Gentle K β) (S : Finset ℕ) (k : ℕ) :
      (BraidConjugacy.delete S β • of k : F).norm ≤ 2 ^ K := by
    obtain lt | le := lt_or_ge k S.card
    · obtain ⟨i, hi, rfl⟩ := exists_rankIn_eq lt
      rw [← (keep_of (S := S) (i := i)).trans (ite_eq_left hi), ← keep_smul]
      refine (norm_map_le (k := 1) _ (fun j => ?_) _).trans (by simpa [norm_of] using h.smul (of i))
      rw [keep_of]
      split
      exacts [(norm_of _).le, Nat.zero_le 1]
    · rw [smul_of_of_outside (delete_mem S β) (.inr le), norm_of]
      exact Nat.two_pow_pos K
  refine gentle_of_generators (key h S) fun i => ?_
  simpa only [delete_inv, inv_smul_smul] using key h.inv (β • S) i

theorem norm_conj_of_le (c : F) (i : ℕ) : (c * of i * c⁻¹).norm ≤ 2 * c.norm + 1 := by
  have h₁ := FreeGroup.norm_mul_le (c * of i) c⁻¹
  have h₂ := FreeGroup.norm_mul_le c (of i)
  rw [norm_inv_eq] at h₁
  rw [norm_of] at h₂
  omega

theorem gentle_σ (i : ℕ) : Gentle 2 (σ i) := by
  have one (j : ℕ) : (of j : F).norm ≤ 2 ^ 2 := (norm_of j).trans_le (by decide)
  refine gentle_of_generators (fun j => ?_) fun j => ?_
  · rw [σ_smul_of]
    split_ifs
    exacts [(norm_conj_of_le _ _).trans (by rw [norm_of]; decide), one _, one _]
  · have := norm_conj_of_le (of (i + 1))⁻¹ i
    rw [inv_inv, norm_inv_eq, norm_of] at this
    rw [σ_inv_smul_of]
    split_ifs
    exacts [one _, this.trans (by decide), one _]

/-! ## Full twists -/

/-- The product `σ lo ⋯ σ (lo + k - 1)`, which turns `k + 1` pegs by one place. -/
def notch (lo k : ℕ) : Braid := (List.ofFn fun j : Fin k => σ (lo + j)).prod

theorem notch_succ : notch lo (k + 1) = notch lo k * σ (lo + k) := by
  rw [notch, List.ofFn_succ_last, List.prod_append, List.prod_singleton]; rfl

theorem notch_mem (lo k : ℕ) : notch lo k ∈ Br lo (lo + (k + 1)) :=
  list_prod_mem fun _ h => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact σ_mem_Br (by omega) (by omega)

theorem notch_smul (h : j < k + 1) :
    notch lo k • (of (lo + j) : F) = of lo * of (lo + (j + 1) % (k + 1)) * (of lo)⁻¹ := by
  have last (k : ℕ) : notch lo k • (of (lo + k) : F) = of lo := by
    induction k with
    | zero => simp [notch]
    | succ k ih => rw [notch_succ, mul_smul, σ_smul_of, ite_eq_right (by omega), ite_eq_left (by omega), ih]
  obtain rfl | lt := (Nat.le_of_lt_succ h).eq_or_lt
  · simp [last]
  rw [Nat.mod_eq_of_lt (by omega)]
  clear h
  induction k, lt using Nat.le_induction with
  | base =>
    rw [notch_succ, mul_smul, σ_smul_of, ite_eq_left rfl, smul_mul', smul_mul', smul_inv', last, add_assoc,
      smul_of_of_outside (notch_mem lo j) (.inr le_rfl)]
  | succ k _ ih => rw [notch_succ, mul_smul, σ_smul_of, ite_eq_right (by omega), ite_eq_right (by omega), ih]

/-- A power of a full twist conjugates the loops of its pegs by that power of the round loop. -/
theorem notch_pow_smul (h : j < k + 1) (t : ℤ) : (notch lo k ^ (k + 1)) ^ t • (of (lo + j) : F) =
    around lo (lo + (k + 1)) ^ t * of (lo + j) * (around lo (lo + (k + 1)) ^ t)⁻¹ := by
  have turns (r : ℕ) (hr : r ≤ k + 1) : ∀ j < k + 1, notch lo k ^ r • (of (lo + j) : F) =
      around lo (lo + r) * of (lo + (j + r) % (k + 1)) * (around lo (lo + r))⁻¹ := by
    induction r with
    | zero => exact fun j hj => by simp [around_self, Nat.mod_eq_of_lt hj]
    | succ r ih =>
      intro j hj
      have first := ih (by omega) 0 k.succ_pos
      rw [add_zero, zero_add, Nat.mod_eq_of_lt hr] at first
      rw [pow_succ, mul_smul, notch_smul hj, smul_mul', smul_mul', smul_inv', first,
        ih (by omega) _ (Nat.mod_lt _ k.succ_pos), Nat.mod_add_mod, ← add_assoc lo r,
        around_succ (Nat.le_add_right lo r), add_assoc j, add_comm 1 r]
      simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
  have once := turns _ le_rfl j h
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h] at once
  have fixed := smul_around (pow_mem (notch_mem lo k) (k + 1)) le_rfl le_rfl
  generalize notch lo k ^ (k + 1) = Δ, around lo (lo + (k + 1)) = c at once fixed
  have step (t : ℤ) : Δ • (c ^ t * of (lo + j) * (c ^ t)⁻¹) = c ^ (t + 1) * of (lo + j) * (c ^ (t + 1))⁻¹ := by
    simp only [smul_mul', smul_inv', smul_zpow', fixed, once, zpow_add_one, mul_assoc, mul_inv_rev]
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [← step, ← ih, add_comm, zpow_add, zpow_one, mul_smul]
  | pred t ih =>
    refine MulAction.injective Δ (show Δ • _ = Δ • _ from ?_)
    rw [step, sub_add_cancel, ← ih, smul_smul, ← zpow_one_add, add_sub_cancel]

theorem norm_zpow_le (x : F) (t : ℤ) : (x ^ t).norm ≤ t.natAbs * x.norm := by
  have nat (k : ℕ) : (x ^ k).norm ≤ k * x.norm := by
    induction k with
    | zero => simp [FreeGroup.norm_one]
    | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ih _)
  obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg <;> simpa [norm_inv_eq] using nat k

theorem gentle_notch_pow (lo k : ℕ) (t : ℤ) : Gentle (t.natAbs.size + k + 1) ((notch lo k ^ (k + 1)) ^ t) := by
  have key (t : ℤ) (i : ℕ) : ((notch lo k ^ (k + 1)) ^ t • of i : F).norm ≤ 2 ^ (t.natAbs.size + k + 1) := by
    by_cases out : i < lo ∨ lo + (k + 1) ≤ i
    · rw [smul_of_of_outside (zpow_mem (pow_mem (notch_mem lo k) _) t) out, norm_of]
      exact Nat.two_pow_pos _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show lo ≤ i by omega)
    have round : (around lo (lo + (k + 1))).norm ≤ 2 ^ k :=
      norm_mk_le.trans (by rw [length_aroundWord, Nat.add_sub_cancel_left]; exact Nat.lt_two_pow_self)
    have := (norm_zpow_le _ t).trans_lt (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) round (Nat.two_pow_pos k))
    rw [notch_pow_smul (by omega), pow_succ, pow_add]
    exact (norm_conj_of_le _ _).trans (by omega)
  exact gentle_of_generators (key t) (by simpa only [zpow_neg, Int.natAbs_neg] using key (-t))

/-- **The stretch of an extended word is at most exponential in its size.** -/
theorem ExtendedWord.gentle (w : ExtendedWord n) : Gentle ((n + 2) * w.size) (artinAction n w.value) := by
  induction w with
  | nil => constructor <;> simp [value, size]
  | cons l w ih =>
    rw [value, size, List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, mul_add]
    refine .mul ?_ ih
    obtain ⟨i, b⟩ | ⟨i, j, t⟩ := l
    · have : Gentle (n + 2) (σ i) := (gentle_σ i).mono (Nat.le_add_left 2 n)
      cases b
      · simpa [BraidWord.letters, braid_cons] using this.inv
      · simpa [BraidWord.letters, braid_cons] using this
    · have : artinAction n (twist i j) = notch i (j - i : ℕ) ^ (j.val - i.val + 1) := by
        simp only [twist, notch, map_pow, map_list_prod, List.map_ofFn, Function.comp_def, artinAction,
          BraidGroup.lift_σ]
      simp only [map_zpow, this]
      refine (gentle_notch_pow _ _ t).mono ?_
      have := Nat.le_mul_of_pos_left t.natAbs.size (show 0 < n + 2 by omega)
      rw [mul_add]
      omega

end BraidConjugacy
