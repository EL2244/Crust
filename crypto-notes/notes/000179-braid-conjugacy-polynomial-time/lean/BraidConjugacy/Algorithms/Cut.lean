import BraidConjugacy.Algorithms.RelaxTime
import BraidConjugacy.Algorithms.Syllables

/-!
# Cutting a tube in two

A simple loop inside a block, once relaxed, cuts the block in two. The braid of the new frame is determined only up to
braids inside its tubes. We choose it so that the strands of each tube are not braided with each other. Then a loop in a
tube can be recovered by deleting the other pegs, whatever the length of the frame's word. This is why cutting many
times in succession does not make the words grow exponentially. Inequality (9.2) does the same job in the paper.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one map_mul map_inv
open Finset

variable {n lo hi k j : ℕ} {T : Frame} {c : LoopCode} {s x : F} {β : Braid} {A S : Finset ℕ}

/-- The braid that the strands `lo, …, hi - 1` of a word form among themselves. -/
def interiorWord (lo hi : ℕ) (w : Word) : Word := shiftWord lo (deleteWord (Ico lo hi) w)

/-- Cut the block `lo, …, hi - 1` along the loop with the code `c`. -/
def Frame.cut (T : Frame) (lo hi : ℕ) (c : LoopCode) : Frame :=
  (T.1 ++ c.1 ++ invRev (interiorWord lo (lo + c.2.length) c.1 ++ interiorWord (lo + c.2.length) hi c.1),
    insert (lo + c.2.length) T.2)

/-- The strands of each tube are parallel. -/
def Frame.Parallel (T : Frame) : Prop := ∀ lo hi, IsBlock T.2 lo hi → delete (Ico lo hi) (braid T.1) = 1

/-- The frame with a single tube. -/
def Frame.whole (n : ℕ) : Frame := ([], {0, n})

theorem Frame.valid_whole : (Frame.whole n).Valid n := by constructor <;> simp [Frame.whole]

theorem Frame.parallel_whole : (Frame.whole n).Parallel := fun _ _ _ => delete_one

theorem Frame.Valid.card_le (h : T.Valid n) : #T.2 ≤ n + 1 :=
  (card_le_card fun c hc => mem_range.2 (Nat.lt_succ_of_le (h.le_last c hc))).trans_eq (card_range _)

theorem Frame.Valid.card_pos (h : T.Valid n) : 0 < #T.2 := Finset.card_pos.2 ⟨0, h.zero_mem⟩

/-- A frame can be cut at most `n` times. -/
theorem Frame.Valid.card_le_add {T' : Frame} (h : T.Valid n) (h' : T'.Valid n) : #T.2 ≤ #T'.2 + n := by
  have := h.card_le
  have := h'.card_pos
  omega

/-- The loop `s`, run through in the positive direction. -/
def upright (s : F) : F := if 0 < wind s then s else s⁻¹

theorem upright_smul (β : Braid) (s : F) : upright (β • s) = β • upright s := by
  rw [upright, upright, wind_smul]
  split
  exacts [rfl, (smul_inv' ..).symm]

/-- The code `c` straightens a loop `s` that separates the pegs of one block of the frame. -/
structure Splits (n : ℕ) (T : Frame) (lo hi : ℕ) (c : LoopCode) (s : F) : Prop extends Straightens n lo hi c s where
  block : IsBlock T.2 lo hi
  ne_around : s ≠ around lo hi
  ne_around_inv : s ≠ (around lo hi)⁻¹

/-! ## Parallel strands -/

theorem onStrands_interiorWord (h : lo ≤ hi) (w : Word) : OnStrands lo hi (interiorWord lo hi w) :=
  ((onStrands_deleteWord _ w).shiftWord lo).mono le_rfl (by simp [h])

theorem delete_interiorWord (w : Word) :
    delete (Ico lo hi) (braid (interiorWord lo hi w)) = delete (Ico lo hi) (braid w) := by
  rw [interiorWord, braid_shiftWord, braid_deleteWord, delete_shift (by simpa using delete_mem (Ico lo hi) (braid w))]

/-- Pegs can be deleted in two rounds. -/
theorem keep_keep (h : S ⊆ A) (x : F) : keep (S.image (rankIn A)) (keep A x) = keep S x := by
  have mem {i : ℕ} (hi : i ∈ A) : rankIn A i ∈ S.image (rankIn A) ↔ i ∈ S :=
    ⟨fun hs => let ⟨j, hj, eq⟩ := mem_image.1 hs; (rankIn_inj (h hj) hi).1 eq ▸ hj, mem_image_of_mem _⟩
  have rank (i : ℕ) : rankIn (S.image (rankIn A)) (rankIn A i) = rankIn S i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [rankIn_succ (S := A), rankIn_succ (S := S)]
      by_cases hi : i ∈ A
      · simp only [ite_eq_left hi, rankIn_succ, ih, mem hi]
      · rw [ite_eq_right hi, ite_eq_right fun hs => hi (h hs)]
        exact ih
  refine DFunLike.congr_fun (ext_hom ((keep (S.image (rankIn A))).comp (keep A)) (keep S) fun i => ?_) x
  by_cases hi : i ∈ A
  · simp only [MonoidHom.comp_apply, keep_of, ite_eq_left hi, mem hi, rank]
  · simp only [MonoidHom.comp_apply, keep_of, ite_eq_right hi, ite_eq_right fun hs => hi (h hs), map_one]

/-- Some of a set of parallel strands are parallel. -/
theorem delete_eq_one_of_subset (parallel : delete A β = 1) (h : S ⊆ A) : delete S β = 1 := by
  have same (x : F) : keep (β • A) (β • x) = keep A x := by rw [keep_smul, parallel, one_smul]
  have rank {i : ℕ} (hi : i ∈ A) : rankIn (β • A) (perm β i) = rankIn A i := by
    obtain ⟨c, hc⟩ := encircles_iff.1 ((encircles_of i).smul β)
    refine Encircles.unique (encircles_iff.2 ⟨keep (β • A) c, ?_⟩) (encircles_of _)
    simpa [hc, keep_of, hi] using (same (of i)).symm
  have image : (β • S).image (rankIn (β • A)) = S.image (rankIn A) := by
    rw [smul_strands β S, image_image]
    exact image_congr fun i hi => rank (h hi)
  exact delete_eq (one_mem _) fun i _ => by rw [← keep_keep (smul_strands_subset h), same, image, keep_keep h, one_smul]

theorem map_keep_Ico (mem : x ∈ Fr lo hi) : FreeGroup.map (lo + ·) (keep (Ico lo hi) x) = x := by
  induction mem using Fr_induction with
  | gen i h h' => rw [keep_of, ite_eq_left (mem_Ico.2 ⟨h, h'⟩), map.of, rankIn_Ico h'.le, Nat.add_sub_cancel' h]
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, map_inv, hx]

/-! ## The frame after the cut -/

namespace Splits

variable (h : Splits n T lo hi c s)
include h

/-- The new cut lies strictly inside the block. -/
theorem lt : lo < lo + c.2.length ∧ lo + c.2.length < hi := by
  obtain ⟨pos, le, eq⟩ := h.isStandard.mk_eq
  refine ⟨by omega, lt_of_le_of_ne le fun full => ?_⟩
  have fixed := smul_around h.onStrands.mem le_rfl le_rfl
  rcases eq with eq | eq
  · exact h.ne_around (by rw [← h.loop_eq, loop, eq, full, fixed])
  · exact h.ne_around_inv (by rw [← h.loop_eq, loop, eq, full, smul_inv', fixed])

theorem upright_eq : braid c.1 • around lo (lo + c.2.length) = upright s ∧ c.2.length = (wind s).natAbs := by
  obtain ⟨pos, -, eq⟩ := h.isStandard.mk_eq
  rw [← h.loop_eq, loop, upright_smul, wind_smul]
  generalize c.2.length = k at pos eq
  rcases eq with eq | eq <;> rw [eq, upright]
  · exact ⟨by rw [ite_eq_left (by rw [wind_around]; omega)], by rw [wind_around]; omega⟩
  · exact ⟨by rw [ite_eq_right (by rw [wind_inv, wind_around]; omega), inv_inv], by rw [wind_inv, wind_around]; omega⟩

theorem onStrands_interior :
    OnStrands lo hi (interiorWord lo (lo + c.2.length) c.1 ++ interiorWord (lo + c.2.length) hi c.1) :=
  onStrands_append.2 ⟨(onStrands_interiorWord h.lt.1.le _).mono le_rfl h.lt.2.le,
    (onStrands_interiorWord h.lt.2.le _).mono h.lt.1.le le_rfl⟩

theorem exists_append : ∃ w, OnStrands lo hi w ∧ (T.cut lo hi c).1 = T.1 ++ w :=
  ⟨_, onStrands_append.2 ⟨h.onStrands, onStrands_invRev.2 h.onStrands_interior⟩, List.append_assoc ..⟩

theorem valid (hT : T.Valid n) : (T.cut lo hi c).Valid n := by
  obtain ⟨w, hw, eq⟩ := h.exists_append
  have le := hT.le_last _ h.block.hi_mem
  exact ⟨eq ▸ onStrands_append.2 ⟨hT.onStrands, hw.mono (Nat.zero_le _) le⟩, mem_insert_of_mem hT.zero_mem,
    mem_insert_of_mem hT.last_mem, fun j hj => (mem_insert.1 hj).elim (fun e => e ▸ h.lt.2.le.trans le) (hT.le_last j)⟩

theorem card_eq : #(T.cut lo hi c).2 = #T.2 + 1 :=
  card_insert_of_notMem fun mem => by have := h.block.no_cut _ mem; have := h.lt; omega

/-- The old loops of the frame stay. -/
theorem smul_old (hj : j ∈ T.2) : braid (T.cut lo hi c).1 • around 0 j = braid T.1 • around 0 j := by
  obtain ⟨w, hw, eq⟩ := h.exists_append
  rw [eq, braid_append, mul_smul, smul_around_of_outside hw.mem (h.block.no_cut j hj)]

/-- The new loop goes around the earlier tubes and then along `s`. -/
theorem smul_new :
    braid (T.cut lo hi c).1 • around 0 (lo + c.2.length) = braid T.1 • around 0 lo * upright (braid T.1 • s) := by
  rw [upright_smul, ← smul_mul', ← h.upright_eq.1]
  simp only [Frame.cut, braid_append, braid_invRev, mul_inv_rev, mul_smul]
  rw [smul_around_of_outside (inv_mem (onStrands_interiorWord h.lt.1.le _).mem) (.inr le_rfl),
    smul_around_of_outside (inv_mem (onStrands_interiorWord h.lt.2.le _).mem) (.inl le_rfl),
    ← around_mul_around (Nat.zero_le lo) h.lt.1.le, smul_mul' (braid c.1),
      smul_around_of_outside h.onStrands.mem (.inl le_rfl)]

theorem length_cut_le {H : ℕ} (small : Small H s) : (T.cut lo hi c).1.length ≤ T.1.length + 3 * relaxBound n H := by
  have := h.length_le H small
  have := length_deleteWord_le (Ico lo (lo + c.2.length)) c.1
  have := length_deleteWord_le (Ico (lo + c.2.length) hi) c.1
  simp only [Frame.cut, interiorWord, invRev_length, List.length_append, length_shiftWord]
  omega

/-- **The strands of each tube stay parallel.** -/
theorem parallel (hT : T.Parallel) : (T.cut lo hi c).Parallel := by
  intro a b block
  have lt := h.lt
  obtain ⟨ab, ha, hb, none⟩ := block
  simp only [Frame.cut, mem_insert, forall_eq_or_imp] at ha hb none
  by_cases old : b ≤ lo ∨ hi ≤ a
  · obtain ⟨w, hw, eq⟩ := h.exists_append
    have away := delete_of_outside (S := Ico a b) hw.mem fun i hi => by have := mem_Ico.1 hi; omega
    rw [eq, braid_append, delete_mul, away.1, away.2, mul_one]
    exact hT a b ⟨ab, ha.resolve_left (by omega), hb.resolve_left (by omega), none.2⟩
  -- The tube is one of the two halves. Its strands were parallel, so they are braided only by `c`, and `Frame.cut` has
  -- undone just that braid.
  have half : a = lo ∧ b = lo + c.2.length ∨ a = lo + c.2.length ∧ b = hi := by
    have := none.2 _ h.block.lo_mem
    have := none.2 _ h.block.hi_mem
    have := ha.imp_right (h.block.no_cut a)
    have := hb.imp_right (h.block.no_cut b)
    have := none.1
    omega
  have left := (onStrands_interiorWord lt.1.le c.1).mem
  have right := (onStrands_interiorWord lt.2.le c.1).mem
  obtain ⟨ι, eq, fixed, inner⟩ : ∃ ι, braid (T.cut lo hi c).1 * ι = braid T.1 * braid c.1 ∧ ι • Ico a b = Ico a b ∧
      delete (Ico a b) ι = delete (Ico a b) (braid c.1) := by
    refine ⟨_, by rw [Frame.cut, braid_append, braid_invRev, inv_mul_cancel_right, braid_append], ?_⟩
    rw [braid_append, mul_smul, delete_mul]
    rcases half with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have away := delete_of_outside (S := Ico a (a + c.2.length)) right fun i hi => .inl (mem_Ico.1 hi).2
      rw [away.1, away.2, mul_one]
      exact ⟨smul_Ico left, delete_interiorWord _⟩
    · have away := delete_of_outside (S := Ico (lo + c.2.length) b) left fun i hi => .inr (mem_Ico.1 hi).1
      rw [smul_Ico right, away.1, away.2, one_mul]
      exact ⟨rfl, delete_interiorWord _⟩
  have sub : braid c.1 • Ico a b ⊆ Ico lo hi :=
    smul_Ico h.onStrands.mem ▸ smul_strands_subset fun i hi => by rw [mem_Ico] at hi ⊢; omega
  have := congrArg (delete (Ico a b)) eq
  rw [delete_mul, delete_mul, fixed, inner, delete_eq_one_of_subset (hT lo hi h.block) sub] at this
  exact mul_right_cancel this

end Splits

end BraidConjugacy
