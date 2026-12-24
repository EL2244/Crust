import BraidConjugacy.Braids.Intervals

/-!
# The permutation of a braid

A braid takes a loop around one peg to a loop around one peg. So it permutes the pegs, and acts on sets of strands.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_inv
open Finset

variable {lo hi i j : ℕ} {β : Braid} {x : F} {S S' : Finset ℕ}

/-- The loop `x` runs to peg `i`, once around it, and back the way it came. -/
def Encircles (x : F) (i : ℕ) : Prop := IsConj (of i) x

theorem encircles_iff : Encircles x i ↔ ∃ c, x = c * of i * c⁻¹ := isConj_iff.trans (exists_congr fun _ => eq_comm)

theorem encircles_of (i : ℕ) : Encircles (of i) i := IsConj.refl _

theorem Encircles.conj (h : Encircles x i) (c : F) : Encircles (c * x * c⁻¹) i := IsConj.trans h (isConj_iff.2 ⟨c, rfl⟩)

theorem Encircles.unique (h : Encircles x i) (h' : Encircles x j) : i = j := by
  by_contra ne
  simpa [ne] using (lift fun k => if k = j then (of j : F) else 1).map_isConj (IsConj.trans h (IsConj.symm h'))

theorem encircles_braid_smul (w : Word) (h : Encircles x i) :
    Encircles (braid w • x) (evalWord (fun i => Equiv.swap i (i + 1)) w i) := by
  induction w with
  | nil => simpa
  | cons l w ih =>
    obtain ⟨c, hc⟩ := encircles_iff.1 ih
    rw [braid_cons, mul_smul, hc, evalWord_cons, Equiv.Perm.mul_apply, smul_mul', smul_mul', smul_inv']
    apply Encircles.conj
    generalize evalWord (fun i => Equiv.swap i (i + 1)) w i = j
    obtain ⟨k, _ | _⟩ := l
    · simp only [Bool.cond_false, σ_inv_smul_of, Equiv.swap_inv, Equiv.swap_apply_def]
      split_ifs
      exacts [encircles_of _, encircles_iff.2 ⟨(of (k + 1))⁻¹, by rw [inv_inv]⟩, encircles_of _]
    · simp only [Bool.cond_true, σ_smul_of, Equiv.swap_apply_def]
      split_ifs
      exacts [(encircles_of _).conj _, encircles_of _, encircles_of _]

theorem exists_perm (β : Braid) : ∃ π : Equiv.Perm ℕ, ∀ x i, Encircles x i → Encircles (β • x) (π i) := by
  obtain ⟨w, rfl⟩ := braid_surjective β
  exact ⟨_, fun _ _ => encircles_braid_smul w⟩

/-- The braid `β` carries peg `i` to the position `perm β i`. -/
def perm : Braid →* Equiv.Perm ℕ := .mk' (fun β => (exists_perm β).choose) fun β γ => Equiv.ext fun i =>
  ((exists_perm (β * γ)).choose_spec _ _ (encircles_of i)).unique <| by
    rw [mul_smul]
    exact (exists_perm β).choose_spec _ _ ((exists_perm γ).choose_spec _ _ (encircles_of i))

theorem Encircles.smul (h : Encircles x i) (β : Braid) : Encircles (β • x) (perm β i) :=
  (exists_perm β).choose_spec _ _ h

theorem perm_braid (w : Word) : perm (braid w) = evalWord (fun i => Equiv.swap i (i + 1)) w :=
  Equiv.ext fun i => ((encircles_of i).smul _).unique (encircles_braid_smul w (encircles_of i))

@[simp] theorem perm_σ (i : ℕ) : perm (σ i) = Equiv.swap i (i + 1) := by
  simpa [braid_cons] using perm_braid [(i, true)]

theorem perm_of_outside (hβ : β ∈ Br lo hi) (h : i < lo ∨ hi ≤ i) : perm β i = i :=
  ((encircles_of i).smul β).unique (by rw [smul_of_of_outside hβ h]; exact encircles_of i)

theorem perm_mem_interval (hβ : β ∈ Br lo hi) (h : lo ≤ i) (h' : i < hi) : lo ≤ perm β i ∧ perm β i < hi := by
  by_contra out
  have := (perm β).injective (perm_of_outside hβ (i := perm β i) (by omega))
  omega

/-! ## Sets of strands -/

open scoped Pointwise in
instance : MulAction Braid (Finset ℕ) := .compHom _ perm

theorem smul_strands (β : Braid) (S : Finset ℕ) : β • S = S.image (perm β) := rfl

@[simp] theorem perm_mem_smul : perm β i ∈ β • S ↔ i ∈ S := by simp [smul_strands]

theorem mem_smul_strands : i ∈ β • S ↔ perm β⁻¹ i ∈ S := by
  rw [← perm_mem_smul (β := β⁻¹), inv_smul_smul]

@[simp] theorem card_smul_strands (β : Braid) (S : Finset ℕ) : #(β • S) = #S :=
  card_image_of_injective _ (perm β).injective

theorem smul_strands_subset (h : S ⊆ S') : β • S ⊆ β • S' := image_subset_image h

theorem smul_strands_eq_self (h : ∀ i ∈ S, perm β i ∈ S) : β • S = S :=
  eq_of_subset_of_card_le (image_subset_iff.2 h) (card_smul_strands β S).ge

theorem mem_σ_smul : j ∈ σ i • S ↔ (if j = i then i + 1 else if j = i + 1 then i else j) ∈ S := by
  rw [mem_smul_strands, map_inv, perm_σ, Equiv.swap_inv, Equiv.swap_apply_def]

@[simp] theorem σ_inv_smul_strands : (σ i)⁻¹ • S = σ i • S := by
  rw [smul_strands, smul_strands, map_inv, perm_σ, Equiv.swap_inv]

theorem smul_Ico (hβ : β ∈ Br lo hi) : β • Ico lo hi = Ico lo hi :=
  smul_strands_eq_self fun _ h => mem_Ico.2 (perm_mem_interval hβ (mem_Ico.1 h).1 (mem_Ico.1 h).2)

theorem smul_range {n : ℕ} (hβ : β ∈ Br 0 n) : β • range n = range n := by
  rw [range_eq_Ico]; exact smul_Ico hβ

end BraidConjugacy
