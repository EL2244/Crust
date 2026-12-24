import BraidConjugacy.Braids.Permutation

/-!
# Deleting strands and shifting them

The strands of `β` that start in a set `S` form a smaller braid, which Section 18.1 of the paper writes `β_S` and we
write `delete S β`. It is characterized by its action on loops once the other pegs are pulled out.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul map_inv
open Finset

attribute [local simp] smul_mul' smul_inv'

variable {lo hi i j k n : ℕ} {β γ γ' : Braid} {S A : Finset ℕ} {w : Word}

/-! ## Renumbering the strands that are kept -/

/-- The number of members of `S` to the left of `i`. -/
def rankIn (S : Finset ℕ) (i : ℕ) : ℕ := Nat.count (· ∈ S) i

theorem rankIn_eq_card (S : Finset ℕ) (i : ℕ) : rankIn S i = #{j ∈ range i | j ∈ S} := Nat.count_eq_card_filter_range ..

@[simp] theorem rankIn_zero : rankIn S 0 = 0 := Nat.count_zero _

theorem rankIn_succ : rankIn S (i + 1) = rankIn S i + if i ∈ S then 1 else 0 := Nat.count_succ ..

theorem rankIn_mono (h : i ≤ j) : rankIn S i ≤ rankIn S j := Nat.count_monotone _ h

theorem rankIn_lt_rankIn (hi : i ∈ S) (h : i < j) : rankIn S i < rankIn S j := Nat.count_strict_mono hi h

theorem rankIn_inj (hi : i ∈ S) (hj : j ∈ S) : rankIn S i = rankIn S j ↔ i = j := ⟨Nat.count_injective hi hj, congrArg _⟩

theorem rankIn_lt_card (hi : i ∈ S) : rankIn S i < #S := by
  simpa [rankIn] using Nat.count_lt_card (p := (· ∈ S)) S.finite_toSet hi

theorem image_rankIn (S : Finset ℕ) : S.image (rankIn S) = range #S :=
  eq_of_subset_of_card_le (image_subset_iff.2 fun _ h => mem_range.2 (rankIn_lt_card h)) <| by
    rw [card_range, card_image_of_injOn fun _ a _ b => (rankIn_inj a b).1]

theorem exists_rankIn_eq (h : k < #S) : ∃ i ∈ S, rankIn S i = k := by
  rw [← mem_image, image_rankIn, mem_range]; exact h

theorem rankIn_Ico (h : i ≤ hi) : rankIn (Ico lo hi) i = i - lo := by
  rw [← Nat.card_Ico, rankIn_eq_card]
  congr 1; ext; simp only [mem_filter, mem_range, mem_Ico]; omega

theorem rankIn_σ_smul (h : j ≠ i + 1) : rankIn (σ i • S) j = rankIn S j := by
  rw [rankIn_eq_card, rankIn_eq_card, ← card_smul_strands (σ i) (filter (· ∈ S) _)]
  congr 1; ext k
  simp only [mem_σ_smul, mem_filter, mem_range]
  exact and_congr_left' (by split_ifs <;> omega)

/-! ## Deleting strands -/

/-- What becomes of a loop when only the pegs of `S` are kept. -/
def keep (S : Finset ℕ) : F →* F := lift fun i => if i ∈ S then of (rankIn S i) else 1

theorem keep_of : keep S (of i) = if i ∈ S then of (rankIn S i) else 1 := lift_apply_of

/-- The strands of `β` that start in `S` form the braid `γ`. -/
structure IsDeletion (S : Finset ℕ) (β γ : Braid) : Prop where
  mem : γ ∈ Br 0 #S
  keep_smul (x : F) : keep (β • S) (β • x) = γ • keep S x

theorem isDeletion_σ (S : Finset ℕ) (i : ℕ) :
    IsDeletion S (σ i) (if i ∈ S ∧ i + 1 ∈ S then σ (rankIn S i) else 1) where
  mem := by
    split_ifs with h
    · exact σ_mem_Br (Nat.zero_le _) (by simpa [rankIn_succ, h.1] using rankIn_lt_card h.2)
    · exact one_mem _
  keep_smul x := by
    generalize e : (if i ∈ S ∧ i + 1 ∈ S then σ (rankIn S i) else 1) = γ
    refine eq_on_F (fun x => keep (σ i • S) (σ i • x)) (fun x => γ • keep S x) x fun j => ?_
    subst e
    have r : rankIn (σ i • S) i = rankIn S i := rankIn_σ_smul (by omega)
    by_cases near : j = i ∨ j = i + 1
    · rcases near with h | h <;> by_cases a : i ∈ S <;> by_cases b : i + 1 ∈ S <;>
        simp [h, σ_smul_of, keep_of, mem_σ_smul, rankIn_succ, r, a, b]
    obtain ⟨h₁, h₂⟩ := not_or.1 near
    simp only [σ_smul_of, keep_of, mem_σ_smul, ite_eq_right h₁, ite_eq_right h₂, rankIn_σ_smul h₂]
    split_ifs with hj h <;> try simp
    have ne := mt (rankIn_inj hj h.2).1 h₂
    rw [rankIn_succ, ite_eq_left h.1] at ne
    rw [σ_smul_of, ite_eq_right (mt (rankIn_inj hj h.1).1 h₁), ite_eq_right ne]

theorem exists_isDeletion (S : Finset ℕ) (β : Braid) : ∃ γ, IsDeletion S β γ := by
  induction β using Braid.induction generalizing S with
  | gen i => exact ⟨_, isDeletion_σ S i⟩
  | gen_inv i ih =>
    obtain ⟨γ, mem, h⟩ := ih ((σ i)⁻¹ • S)
    exact ⟨γ⁻¹, inv_mem (by simpa using mem), fun x => by rw [eq_inv_smul_iff, ← h, smul_inv_smul, smul_inv_smul]⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul β β' ih ih' =>
    obtain ⟨⟨γ, mem, h⟩, γ', mem', h'⟩ := And.intro (ih (β' • S)) (ih' S)
    exact ⟨γ * γ', mul_mem (by simpa using mem) mem', by simp [mul_smul, h, h']⟩

/-- The braid formed by the strands of `β` that start in `S`. -/
@[irreducible] def delete (S : Finset ℕ) (β : Braid) : Braid := (exists_isDeletion S β).choose

theorem delete_mem (S : Finset ℕ) (β : Braid) : delete S β ∈ Br 0 #S := by
  rw [delete]; exact (exists_isDeletion S β).choose_spec.mem

theorem keep_smul (S : Finset ℕ) (β : Braid) (x : F) : keep (β • S) (β • x) = delete S β • keep S x := by
  rw [delete]; exact (exists_isDeletion S β).choose_spec.keep_smul x

theorem delete_eq (mem : γ ∈ Br 0 #S) (h : ∀ i ∈ S, keep (β • S) (β • of i) = γ • keep S (of i)) : delete S β = γ :=
  Br.ext (delete_mem S β) mem fun k _ hk => by
    obtain ⟨i, hi, rfl⟩ := exists_rankIn_eq hk
    simpa only [keep_smul, keep_of, ite_eq_left hi] using h i hi

theorem delete_σ : delete S (σ i) = if i ∈ S ∧ i + 1 ∈ S then σ (rankIn S i) else 1 :=
  delete_eq (isDeletion_σ S i).mem fun _ _ => (isDeletion_σ S i).keep_smul _

@[simp] theorem delete_one : delete S 1 = 1 := delete_eq (one_mem _) (by simp)

/-- The paper's identity (18.1) for deleting strands from a product. -/
theorem delete_mul (S : Finset ℕ) (β γ : Braid) : delete S (β * γ) = delete (γ • S) β * delete S γ :=
  delete_eq (mul_mem (by simpa using delete_mem (γ • S) β) (delete_mem S γ)) (by simp [mul_smul, keep_smul])

theorem delete_inv (S : Finset ℕ) (β : Braid) : delete S β⁻¹ = (delete (β⁻¹ • S) β)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← delete_mul, mul_inv_cancel, delete_one])

theorem delete_pow (h : β • S = S) (k : ℕ) : delete S (β ^ k) = delete S β ^ k := by
  induction k <;> simp [pow_succ, delete_mul, *]

/-- Only the images of the generators of `S` matter. -/
theorem delete_congr (h : ∀ i ∈ S, β • (of i : F) = γ • of i) : β • S = γ • S ∧ delete S β = delete S γ := by
  have e : β • S = γ • S :=
    image_congr fun i hi => ((encircles_of i).smul β).unique (h i hi ▸ (encircles_of i).smul γ)
  exact ⟨e, delete_eq (delete_mem S γ) fun i hi => by rw [e, h i hi, keep_smul]⟩

theorem delete_of_outside (hβ : β ∈ Br lo hi) (h : ∀ i ∈ S, i < lo ∨ hi ≤ i) : β • S = S ∧ delete S β = 1 := by
  simpa using delete_congr (S := S) (β := β) (γ := 1) fun i hi => by rw [smul_of_of_outside hβ (h i hi), one_smul]

/-- A word for `delete S (braid w)`: keep the crossings between two strands of `S`. -/
def deleteWord (S : Finset ℕ) : Word → Word
  | [] => []
  | l :: w =>
    if l.1 ∈ braid w • S ∧ l.1 + 1 ∈ braid w • S then (rankIn (braid w • S) l.1, l.2) :: deleteWord S w
    else deleteWord S w

@[simp] theorem braid_deleteWord (S : Finset ℕ) (w : Word) : braid (deleteWord S w) = delete S (braid w) := by
  induction w with
  | nil => exact delete_one.symm
  | cons l w ih =>
    rw [deleteWord, braid_cons, delete_mul, ← ih]
    obtain ⟨i, _ | _⟩ := l <;> by_cases a : i ∈ braid w • S <;> by_cases b : i + 1 ∈ braid w • S <;>
      simp [delete_inv, delete_σ, mem_σ_smul, rankIn_σ_smul, braid_cons, a, b]

theorem length_deleteWord_le (S : Finset ℕ) (w : Word) : (deleteWord S w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [deleteWord]; split_ifs <;> simp only [List.length_cons] <;> omega

theorem onStrands_deleteWord (S : Finset ℕ) (w : Word) : OnStrands 0 #S (deleteWord S w) := by
  induction w with
  | nil => exact onStrands_nil
  | cons l w ih =>
    rw [deleteWord]
    split_ifs with h
    · simpa [ih, rankIn_succ, h.1] using rankIn_lt_card h.2
    · exact ih

/-! ## Shifting strands -/

/-- The word `w`, moved `k` strands to the right. -/
def shiftWord (k : ℕ) (w : Word) : Word := w.map fun l => (k + l.1, l.2)

theorem braid_shiftWord_smul (k : ℕ) (w : Word) (x : F) :
    braid (shiftWord k w) • FreeGroup.map (k + ·) x = FreeGroup.map (k + ·) (braid w • x) := by
  have gen (i : ℕ) (x : F) : σ (k + i) • FreeGroup.map (k + ·) x = FreeGroup.map (k + ·) (σ i • x) := by
    refine eq_on_F (fun x => σ (k + i) • FreeGroup.map (k + ·) x) (fun x => FreeGroup.map (k + ·) (σ i • x)) x
      fun j => ?_
    by_cases a : j = i <;> by_cases b : j = i + 1 <;> simp [σ_smul_of, Nat.add_assoc, a, b]
  induction w with
  | nil => simp [shiftWord]
  | cons l w ih =>
    rw [shiftWord, List.map_cons, braid_cons, braid_cons, mul_smul, mul_smul, ← shiftWord, ih]
    cases l.2
    · exact inv_smul_eq_iff.2 (by simp [gen])
    · exact gen ..

theorem OnStrands.shiftWord (h : OnStrands lo hi w) (k : ℕ) : OnStrands (k + lo) (k + hi) (shiftWord k w) :=
  List.forall_mem_map.2 fun l hl => by have := h l hl; dsimp only; omega

theorem braid_shiftWord_congr {u : Word} (h : braid u = braid w) : braid (shiftWord k u) = braid (shiftWord k w) :=
  Braid.ext fun i => by
    rcases lt_or_ge i k with lt | ge
    · obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (exists_onStrands u) (exists_onStrands w)
      rw [smul_of_of_outside (a.shiftWord k).mem (.inl lt), smul_of_of_outside (b.shiftWord k).mem (.inl lt)]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [← FreeGroup.map.of (f := (k + ·)), braid_shiftWord_smul, braid_shiftWord_smul, h]

/-- The braid `β`, moved `k` strands to the right. -/
def shift (k : ℕ) : Braid →* Braid := .mk' (fun β => braid (shiftWord k (braid_surjective β).choose)) fun β γ => by
  rw [← braid_append, shiftWord, shiftWord, shiftWord, ← List.map_append]
  exact braid_shiftWord_congr (by simp only [braid_append, (braid_surjective _).choose_spec])

@[simp] theorem braid_shiftWord (k : ℕ) (w : Word) : braid (shiftWord k w) = shift k (braid w) :=
  braid_shiftWord_congr (braid_surjective _).choose_spec.symm

@[simp] theorem length_shiftWord : (shiftWord k w).length = w.length := List.length_map _

@[simp] theorem shift_σ : shift k (σ i) = σ (k + i) := by
  have := braid_shiftWord k [(i, true)]
  simpa [shiftWord, braid_cons] using this.symm

theorem shift_smul (k : ℕ) (β : Braid) (x : F) :
    shift k β • FreeGroup.map (k + ·) x = FreeGroup.map (k + ·) (β • x) := by
  obtain ⟨w, rfl⟩ := braid_surjective β
  rw [← braid_shiftWord, braid_shiftWord_smul]

theorem shift_mem (h : β ∈ Br 0 (hi - lo)) : shift lo β ∈ Br lo hi :=
  Br_le (H := (Br lo hi).comap (shift lo)) (fun i _ _ => by
    rw [Subgroup.mem_comap, shift_σ]; exact σ_mem_Br (by omega) (by omega)) h

theorem shift_delete (h : β ∈ Br lo hi) : shift lo (delete (Ico lo hi) β) = β := by
  induction h using Br_induction with
  | gen i a b =>
    rw [delete_σ, ite_eq_left (by simp only [mem_Ico]; omega), rankIn_Ico (by omega), shift_σ, Nat.add_sub_cancel' a]
  | gen_inv i a b ih => rw [delete_inv, smul_Ico (inv_mem (σ_mem_Br a b)), map_inv, ih]
  | one => simp
  | mul β γ _ hγ a b => rw [delete_mul, smul_Ico hγ, map_mul, a, b]

theorem shift_injective (k : ℕ) : Function.Injective (shift k) := fun β γ h => Braid.ext fun i =>
  FreeGroup.map_injective (f := (k + ·)) (fun _ _ => Nat.add_left_cancel) (by rw [← shift_smul, h, shift_smul])

theorem delete_shift (h : β ∈ Br 0 (hi - lo)) : delete (Ico lo hi) (shift lo β) = β :=
  shift_injective lo (shift_delete (shift_mem h))

@[simp] theorem shift_zero (β : Braid) : shift 0 β = β := by
  induction β using Braid.induction <;> simp [*]

theorem delete_range (h : β ∈ Br 0 n) : delete (range n) β = β := by
  rw [range_eq_Ico, ← shift_zero (delete ..), shift_delete h]

end BraidConjugacy
