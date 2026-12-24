import BraidConjugacy.Braids.Artin
import BraidConjugacy.Braids.Delete
import BraidConjugacy.Braids.Frame
import Shared.Complexity.Definitions.Encoding

/-!
# Braids inside tubes

A tube is identified with the set of its strands. The braids that fix the loops of a frame form the product of the braid
groups of its tubes: such a braid is determined by its interior braids, and `implant` builds one with any given interior
braids. This takes the place of the paper's Fact 18.1(b).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one
open Finset

variable {n lo hi lo' hi' i j : ℕ} {cuts A B : Finset ℕ} {T T' : Frame} {p γ φ ψ : Braid}

/-! ## Blocks -/

theorem isBlock_iff : IsBlock cuts lo hi ↔ lo < hi ∧ lo ∈ cuts ∧ hi ∈ cuts ∧ ∀ c ∈ cuts, c ≤ lo ∨ hi ≤ c :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The pairs of consecutive cuts. -/
def blocks (cuts : Finset ℕ) : Finset (ℕ × ℕ) :=
  (cuts ×ˢ cuts).filter fun b => b.1 < b.2 ∧ ∀ c ∈ cuts, c ≤ b.1 ∨ b.2 ≤ c

theorem mem_blocks {b : ℕ × ℕ} : b ∈ blocks cuts ↔ IsBlock cuts b.1 b.2 := by
  rw [blocks, mem_filter, mem_product, isBlock_iff]; tauto

theorem IsBlock.eq_or_disjoint (h : IsBlock cuts lo hi) (h' : IsBlock cuts lo' hi') :
    lo = lo' ∧ hi = hi' ∨ hi' ≤ lo ∨ hi ≤ lo' := by
  have := h.no_cut _ h'.lo_mem
  have := h.no_cut _ h'.hi_mem
  have := h'.no_cut _ h.lo_mem
  have := h'.no_cut _ h.hi_mem
  omega

theorem exists_isBlock (a : lo ∈ cuts) (b : hi ∈ cuts) (h : lo ≤ i) (h' : i < hi) :
    ∃ lo hi, IsBlock cuts lo hi ∧ lo ≤ i ∧ i < hi := by
  induction e : hi - lo using Nat.strong_induction_on generalizing lo hi with | _ d ih => ?_
  by_cases all : ∀ c ∈ cuts, c ≤ lo ∨ hi ≤ c
  · exact ⟨lo, hi, ⟨by omega, a, b, all⟩, h, h'⟩
  simp only [not_forall] at all
  obtain ⟨c, hc, between⟩ := all
  rcases lt_or_ge i c with l | l
  exacts [ih _ (by omega) a hc h l rfl, ih _ (by omega) hc b l h' rfl]

theorem exists_perm_eq (a : i ∈ Ico lo hi) (b : j ∈ Ico lo hi) : ∃ γ ∈ Br lo hi, perm γ i = j := by
  have reach {k} (h : lo ≤ k) : k < hi → ∃ γ ∈ Br lo hi, perm γ lo = k := by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => ⟨1, one_mem _, by simp⟩
    | succ k h ih =>
      intro lt
      obtain ⟨γ, mem, e⟩ := ih (by omega)
      exact ⟨σ k * γ, mul_mem (σ_mem_Br h lt) mem, by simp [e]⟩
  obtain ⟨γ, hγ, rfl⟩ := reach (mem_Ico.1 a).1 (mem_Ico.1 a).2
  obtain ⟨γ', hγ', rfl⟩ := reach (mem_Ico.1 b).1 (mem_Ico.1 b).2
  exact ⟨γ' * γ⁻¹, mul_mem hγ' (inv_mem hγ), by simp⟩

namespace Frame

/-! ## The tubes partition the strands -/

/-- The tubes of a frame, each given by the set of its strands. -/
def tubes (T : Frame) : Finset (Finset ℕ) := (blocks T.2).image fun b => braid T.1 • Ico b.1 b.2

theorem mem_tubes : A ∈ T.tubes ↔ ∃ lo hi, IsBlock T.2 lo hi ∧ braid T.1 • Ico lo hi = A := by
  simp only [tubes, mem_image, mem_blocks, Prod.exists]

theorem tube_nonempty (h : A ∈ T.tubes) : A.Nonempty := by
  obtain ⟨lo, hi, b, rfl⟩ := mem_tubes.1 h
  exact ⟨_, perm_mem_smul.2 (mem_Ico.2 ⟨le_rfl, b.lt⟩)⟩

theorem tube_eq (hA : A ∈ T.tubes) (hB : B ∈ T.tubes) (a : i ∈ A) (b : i ∈ B) : A = B := by
  obtain ⟨⟨lo, hi, h, rfl⟩, lo', hi', h', rfl⟩ := And.intro (mem_tubes.1 hA) (mem_tubes.1 hB)
  rw [mem_smul_strands, mem_Ico] at a b
  obtain ⟨rfl, rfl⟩ := (h.eq_or_disjoint h').resolve_right (by omega)
  rfl

theorem Valid.lt_of_mem_tube (hT : T.Valid n) (hA : A ∈ T.tubes) (h : i ∈ A) : i < n := by
  obtain ⟨lo, hi, b, rfl⟩ := mem_tubes.1 hA
  rw [← mem_range, ← smul_range hT.onStrands.mem]
  exact smul_strands_subset (fun j hj => mem_range.2 ((mem_Ico.1 hj).2.trans_le (hT.le_last _ b.hi_mem))) h

theorem Valid.exists_tube (hT : T.Valid n) (h : i < n) : ∃ A ∈ T.tubes, i ∈ A := by
  obtain ⟨lo, hi, b, mem⟩ := exists_isBlock hT.zero_mem hT.last_mem (Nat.zero_le _)
    (perm_mem_interval (inv_mem hT.onStrands.mem) i.zero_le h).2
  exact ⟨_, mem_tubes.2 ⟨lo, hi, b, rfl⟩, mem_smul_strands.2 (mem_Ico.2 mem)⟩

theorem Valid.sum_card_tubes (hT : T.Valid n) : ∑ A ∈ T.tubes, #A = n := by
  rw [← card_biUnion (t := fun A => A) fun A hA B hB ne => disjoint_left.2 fun i a b => ne (tube_eq hA hB a b)]
  refine (congrArg card (Finset.ext fun i => ?_)).trans (card_range n)
  rw [mem_biUnion, mem_range]
  exact ⟨fun ⟨A, hA, h⟩ => hT.lt_of_mem_tube hA h, hT.exists_tube⟩

theorem block_eq (h : IsBlock T.2 lo hi) (h' : IsBlock T.2 lo' hi')
    (e : braid T.1 • Ico lo hi = braid T.1 • Ico lo' hi') : lo = lo' ∧ hi = hi' := by
  have := mem_Ico.1 (smul_left_cancel _ e ▸ mem_Ico.2 ⟨le_rfl, h.lt⟩ : lo ∈ Ico lo' hi')
  have := h.lt
  exact (h.eq_or_disjoint h').resolve_right (by omega)

/-- There is one more cut than there are tubes. -/
theorem Valid.card_tubes (hT : T.Valid n) : #T.tubes + 1 = #T.2 := by
  rw [tubes, card_image_of_injOn fun b h b' h' e => Prod.ext_iff.2 (block_eq (mem_blocks.1 h) (mem_blocks.1 h') e),
    ← card_erase_add_one hT.last_mem, Nat.add_right_cancel_iff]
  refine card_bij (fun b _ => b.1) (fun b h => ?_) (fun b h b' h' e => ?_) fun c h => ?_
  · have h := mem_blocks.1 h
    exact mem_erase.2 ⟨(h.lt.trans_le (hT.le_last _ h.hi_mem)).ne, h.lo_mem⟩
  · have := (mem_blocks.1 h).lt
    have := (mem_blocks.1 h').lt
    exact Prod.ext_iff.2 (((mem_blocks.1 h).eq_or_disjoint (mem_blocks.1 h')).resolve_right (by omega))
  · obtain ⟨ne, h⟩ := mem_erase.1 h
    obtain ⟨lo, hi, b, _⟩ := exists_isBlock hT.zero_mem hT.last_mem c.zero_le ((hT.le_last c h).lt_of_ne ne)
    exact ⟨(lo, hi), mem_blocks.2 b, show lo = c by have := b.no_cut c h; omega⟩

/-! ## A braid inside the tubes is determined by its interior braids -/

theorem mem_inside : p ∈ T.inside n ↔ p ∈ Br 0 n ∧ ∀ c ∈ T.2, p • braid T.1 • around 0 c = braid T.1 • around 0 c :=
  mem_fixing.trans <| and_congr_right' ⟨fun h c hc => h _ ⟨c, hc, rfl⟩, fun h _ ⟨c, hc, e⟩ => e ▸ h c hc⟩

theorem Valid.conj_mem_inside (hT : T.Valid n) (b : IsBlock T.2 lo hi) (hγ : γ ∈ Br lo hi) :
    braid T.1 * γ * (braid T.1)⁻¹ ∈ T.inside n := by
  refine mem_inside.2 ⟨mul_mem (mul_mem hT.onStrands.mem (Br_mono lo.zero_le (hT.le_last _ b.hi_mem) hγ))
    (inv_mem hT.onStrands.mem), fun c hc => ?_⟩
  rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  rcases b.no_cut c hc with h | h
  exacts [smul_eq_self_of_disjoint hγ (around_mem_Fr le_rfl le_rfl) (.inl h), smul_around hγ lo.zero_le h]

/-- On each block, a braid inside the tubes acts as a braid of that block. -/
theorem exists_blockBraid (hp : p ∈ T.inside n) (b : IsBlock T.2 lo hi) :
    ∃ γ ∈ Br lo hi, ∀ x ∈ Fr lo hi, p • braid T.1 • x = braid T.1 • γ • x := by
  have fix := (mem_inside.1 hp).2 hi b.hi_mem
  rw [← around_mul_around lo.zero_le b.lt.le, smul_mul', smul_mul', (mem_inside.1 hp).2 lo b.lo_mem] at fix
  obtain ⟨γ, hγ, e⟩ := exists_restriction (β := (braid T.1)⁻¹ * p * braid T.1) (lo := lo) (hi := hi)
    (by rw [mul_smul, mul_smul, mul_left_cancel fix, inv_smul_smul])
  exact ⟨γ, hγ, fun x hx => by rw [e x hx, mul_smul, mul_smul, smul_inv_smul]⟩

theorem delete_blockBraid (h : ∀ x ∈ Fr lo hi, p • braid T.1 • x = braid T.1 • γ • x) :
    (p * braid T.1) • Ico lo hi = (braid T.1 * γ) • Ico lo hi ∧
      delete (Ico lo hi) (p * braid T.1) = delete (Ico lo hi) (braid T.1 * γ) :=
  delete_congr fun _ hi => by rw [mul_smul, mul_smul, h _ (of_mem_Fr (mem_Ico.1 hi).1 (mem_Ico.1 hi).2)]

theorem smul_tube (hp : p ∈ T.inside n) (hA : A ∈ T.tubes) : p • A = A := by
  obtain ⟨lo, hi, b, rfl⟩ := mem_tubes.1 hA
  obtain ⟨γ, hγ, e⟩ := exists_blockBraid hp b
  rw [← mul_smul, (delete_blockBraid e).1, mul_smul, smul_Ico hγ]

theorem Valid.eq_one_of_delete (hT : T.Valid n) (hp : p ∈ T.inside n) (h : ∀ A ∈ T.tubes, delete A p = 1) : p = 1 := by
  refine mul_right_cancel (b := braid T.1) (Eq.trans ?_ (one_mul _).symm)
  refine Br.ext (mul_mem hp.1 hT.onStrands.mem) hT.onStrands.mem fun i _ lt => ?_
  obtain ⟨lo, hi, b, h₁, h₂⟩ := exists_isBlock hT.zero_mem hT.last_mem i.zero_le lt
  obtain ⟨γ, hγ, e⟩ := exists_blockBraid hp b
  have del := (delete_blockBraid e).2
  rw [delete_mul, delete_mul, h _ (mem_tubes.2 ⟨lo, hi, b, rfl⟩), smul_Ico hγ, one_mul, left_eq_mul] at del
  rw [mul_smul, e _ (of_mem_Fr h₁ h₂), ← shift_delete hγ, del, map_one, one_smul]

/-- Two braids that agree outside the tubes and have the same interior braids are equal. -/
theorem Valid.eq_of_delete_eq (hT : T.Valid n) (outside : φ⁻¹ * ψ ∈ T.inside n)
    (h : ∀ A ∈ T.tubes, delete A φ = delete A ψ) : φ = ψ :=
  inv_mul_eq_one.1 <| hT.eq_one_of_delete outside fun A hA => by
    have := delete_mul A φ (φ⁻¹ * ψ)
    rwa [mul_inv_cancel_left, smul_tube outside hA, h A hA, left_eq_mul] at this

/-! ## Any interior braids occur -/

/-- A word for the braid that is `w` inside the tube of the block `b`, and trivial elsewhere. -/
def implantOne (T : Frame) (b : ℕ × ℕ) (w : Word) : Word :=
  T.1 ++ shiftWord b.1 (invRev (deleteWord (Ico b.1 b.2) T.1) ++ w ++ deleteWord (Ico b.1 b.2) T.1) ++ invRev T.1

theorem Valid.implantOne (hT : T.Valid n) {b : ℕ × ℕ} (hb : IsBlock T.2 b.1 b.2) {w : Word}
    (hw : OnStrands 0 (b.2 - b.1) w) : OnStrands 0 n (T.implantOne b w) ∧
      (∃ γ ∈ Br b.1 b.2, braid (T.implantOne b w) = braid T.1 * γ * (braid T.1)⁻¹) ∧
      ∀ A ∈ T.tubes, delete A (braid (T.implantOne b w)) = if braid T.1 • Ico b.1 b.2 = A then braid w else 1 := by
  have del := onStrands_deleteWord (Ico b.1 b.2) T.1
  rw [Nat.card_Ico] at del
  have inner : OnStrands 0 (b.2 - b.1)
      (invRev (deleteWord (Ico b.1 b.2) T.1) ++ w ++ deleteWord (Ico b.1 b.2) T.1) := by
    simp [del, hw]
  have mem := shift_mem inner.mem
  rw [Frame.implantOne, braid_append, braid_append, braid_invRev, braid_shiftWord]
  refine ⟨?_, ⟨_, mem, rfl⟩, fun A hA => ?_⟩
  · exact onStrands_append.2 ⟨onStrands_append.2 ⟨hT.onStrands, (inner.shiftWord _).mono (Nat.zero_le _)
      (by have := hT.le_last _ hb.hi_mem; have := hb.lt; omega)⟩, onStrands_invRev.2 hT.onStrands⟩
  obtain ⟨lo, hi, hb', rfl⟩ := mem_tubes.1 hA
  rw [delete_mul, delete_mul, delete_inv, inv_smul_smul]
  split_ifs with e
  · rw [← smul_left_cancel _ e, smul_Ico mem, delete_shift inner.mem]
    simp [mul_assoc]
  · have apart := (hb.eq_or_disjoint hb').resolve_left fun h => e (by rw [h.1, h.2])
    have := delete_of_outside (S := Ico lo hi) mem fun i h => by have := mem_Ico.1 h; omega
    rw [this.1, this.2, mul_one, mul_inv_cancel]

/-- A word for the braid that is `w A` inside each tube `A`, and trivial outside. -/
def implant (T : Frame) (w : Finset ℕ → Word) : Word :=
  (Complexity.sorted (blocks T.2)).flatMap fun b => T.implantOne b (w (braid T.1 • Ico b.1 b.2))

section
variable (hT : T.Valid n) {w : Finset ℕ → Word} (hw : ∀ A ∈ T.tubes, OnStrands 0 #A (w A))
include hw

theorem onStrands_of_mem_blocks {b : ℕ × ℕ} (hb : b ∈ blocks T.2) :
    OnStrands 0 (b.2 - b.1) (w (braid T.1 • Ico b.1 b.2)) := by
  simpa [Nat.card_Ico] using hw _ (mem_image_of_mem _ hb)

include hT

theorem Valid.onStrands_implant : OnStrands 0 n (T.implant w) := onStrands_flatMap.2 fun _ h =>
  have hb := Complexity.mem_sorted.1 h
  (hT.implantOne (mem_blocks.1 hb) (onStrands_of_mem_blocks hw hb)).1

theorem Valid.implant_mem {H : Subgroup Braid}
    (h : ∀ lo hi, IsBlock T.2 lo hi → ∀ γ ∈ Br lo hi, braid T.1 * γ * (braid T.1)⁻¹ ∈ H) : braid (T.implant w) ∈ H := by
  rw [implant, List.flatMap, braid_flatten, List.map_map]
  refine list_prod_mem (List.forall_mem_map.2 fun b hb => ?_)
  rw [Complexity.mem_sorted] at hb
  obtain ⟨γ, hγ, e⟩ := (hT.implantOne (mem_blocks.1 hb) (onStrands_of_mem_blocks hw hb)).2.1
  rw [Function.comp, e]
  exact h _ _ (mem_blocks.1 hb) γ hγ

theorem Valid.implant_mem_inside : braid (T.implant w) ∈ T.inside n :=
  hT.implant_mem hw fun _ _ b _ => hT.conj_mem_inside b

/-- The implanted braid has the interior braids that were asked for. -/
theorem Valid.delete_implant (hA : A ∈ T.tubes) : delete A (braid (T.implant w)) = braid (w A) := by
  obtain ⟨a, ha, e⟩ := mem_image.1 hA
  suffices ∀ l : List (ℕ × ℕ), l.Nodup → (∀ b ∈ l, b ∈ blocks T.2) →
      delete A (braid (l.flatMap fun b => T.implantOne b (w (braid T.1 • Ico b.1 b.2)))) =
        if a ∈ l then braid (w A) else 1 from
    (this _ (by unfold Complexity.sorted; exact sort_nodup ..) (by simp)).trans (ite_eq_left (Complexity.mem_sorted.2 ha))
  intro l nodup mem
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    have hb := mem b (by simp)
    obtain ⟨-, ⟨γ, hγ, eq⟩, del⟩ := hT.implantOne (mem_blocks.1 hb) (onStrands_of_mem_blocks hw hb)
    obtain ⟨nodup, -, new⟩ := List.nodup_append.1 nodup
    rw [List.flatMap_append, List.flatMap_singleton, braid_append, delete_mul, del A hA, eq,
      smul_tube (hT.conj_mem_inside (mem_blocks.1 hb) hγ) hA, ih nodup fun b h => mem b (by simp [h])]
    by_cases same : a = b
    · subst same
      simp [e, show a ∉ l from fun h => new a h a (by simp) rfl]
    · simp [same, show braid T.1 • Ico b.1 b.2 ≠ A from fun h =>
        same (Prod.ext_iff.2 (block_eq (mem_blocks.1 ha) (mem_blocks.1 hb) (e.trans h.symm)))]

end

/-- The word `w`, corrected inside the tubes so that its interior braids are trivial. -/
def hollow (T : Frame) (w : Word) : Word := w ++ T.implant fun A => invRev (deleteWord A w)

theorem Valid.onStrands_hollow (hT : T.Valid n) {w : Word} (hw : OnStrands 0 n w) : OnStrands 0 n (T.hollow w) :=
  onStrands_append.2 ⟨hw, hT.onStrands_implant fun A _ => onStrands_invRev.2 (onStrands_deleteWord A w)⟩

theorem Valid.inv_mul_hollow (hT : T.Valid n) (w : Word) : (braid w)⁻¹ * braid (T.hollow w) ∈ T.inside n := by
  rw [hollow, braid_append, inv_mul_cancel_left]
  exact hT.implant_mem_inside fun A _ => onStrands_invRev.2 (onStrands_deleteWord A w)

theorem Valid.delete_hollow (hT : T.Valid n) (w : Word) (hA : A ∈ T.tubes) : delete A (braid (T.hollow w)) = 1 := by
  have hw (A) (_ : A ∈ T.tubes) := onStrands_invRev.2 (onStrands_deleteWord A w)
  rw [hollow, braid_append, delete_mul, smul_tube (hT.implant_mem_inside hw) hA, hT.delete_implant hw hA]
  simp

end Frame

end BraidConjugacy
