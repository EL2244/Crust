import BraidConjugacy.Algorithms.Orbit
import BraidConjugacy.Leaf.Survey

/-!
# Cutting along all the fixed loops of a braid

A loop that a braid fixes splits it into two braids side by side. We look for a fixed loop in each of the two, and go on
until there is none. Each search is given the original word with the other strands deleted, so the words do not grow.
This finds the outer piece of the paper's canonical reduction system (Section 16.3) when the braid is trivial there.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul map_inv
open Complexity Finset

variable {n i k lo hi : ℕ} {g w : Word} {T : Frame} {c : LoopCode} {x s : F} {p : Braid}

/-! ## Moving a loop into a block -/

/-- The same loop, `lo` pegs further to the right. -/
def LoopCode.shifted (lo : ℕ) (c : LoopCode) : LoopCode := (shiftWord lo c.1, shiftWord lo c.2)

theorem loop_shifted (lo : ℕ) (c : LoopCode) : loop (c.shifted lo) = FreeGroup.map (lo + ·) (loop c) := by
  rw [loop, loop, ← braid_shiftWord_smul, map.mk]
  rfl

theorem small_shifted (lo : ℕ) (c : LoopCode) : Small c.size (loop (c.shifted lo)) := by
  simpa only [LoopCode.shifted, length_shiftWord, LoopCode.size] using small_loop (c.shifted lo)

theorem map_add_around (lo k : ℕ) : FreeGroup.map (lo + ·) (around 0 k) = around lo (lo + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [around_succ k.zero_le, map_mul, ih, map.of, ← Nat.add_assoc, around_succ (Nat.le_add_right ..)]

theorem map_add_mem (mem : x ∈ Fr 0 (hi - lo)) :
    FreeGroup.map (lo + ·) x ∈ Fr lo hi ∧ keep (Ico lo hi) (FreeGroup.map (lo + ·) x) = x := by
  induction mem using Fr_induction with
  | gen i _ h =>
    rw [map.of, keep_of, ite_eq_left (mem_Ico.2 (by omega)), rankIn_Ico (by omega), Nat.add_sub_cancel_left]
    exact ⟨of_mem_Fr (by omega) (by omega), rfl⟩
  | one => simp [one_mem]
  | mul x y _ _ hx hy => simp [hx.2, hy.2, mul_mem hx.1 hy.1]
  | inv x _ hx => simp [hx.2, hx.1]

/-- Move a loop to the block `lo, …, hi - 1`, and straighten it there. -/
def straightenIn (n lo hi : ℕ) (c : LoopCode) : LoopCode :=
  relax lo hi (moveBound n c.size) fun γ => initial ((c.shifted lo).moved (invRev γ)) (n + 1)

@[polytime] theorem polyTime_straightenIn :
    PolyTime fun p : ℕ × ℕ × ℕ × LoopCode => straightenIn p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  polyTime_relax (by polytime) (by polytime) (by polytime) (by polytime)

/-- An essential loop on the pegs of a block splits that block. -/
theorem splits_straightenIn (h : Essential (hi - lo) (loop c)) (block : IsBlock T.2 lo hi) (le : hi ≤ n) :
    Splits n T lo hi (straightenIn n lo hi c) (loop (c.shifted lo)) := by
  obtain ⟨β, hβ, k, pos, hk, round⟩ := h.toIsLoop.exists_braid
  have proper : k ≠ hi - lo := by
    rintro rfl
    rw [smul_around hβ le_rfl le_rfl] at round
    exact round.elim h.ne_boundary h.ne_boundary_inv
  obtain ⟨simple, turns⟩ : Simple (loop (c.shifted lo)) ∧ (wind (loop (c.shifted lo))).natAbs = k := by
    have simple := (shift lo β).simple_smul.2 (simple_around lo (lo + k))
    rcases round with eq | eq <;>
      simp only [loop_shifted, eq, map_inv, ← shift_smul, map_add_around, wind_inv, wind_smul, wind_around]
    exacts [⟨simple, by omega⟩, ⟨simple.inv, by omega⟩]
  obtain ⟨ne, ne₁, ne₂⟩ :
      loop (c.shifted lo) ≠ 1 ∧ loop (c.shifted lo) ≠ around lo hi ∧ loop (c.shifted lo) ≠ (around lo hi)⁻¹ := by
    refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> simp only [eq, wind_one, wind_inv, wind_around] at turns <;> omega
  refine ⟨straightens_relax (m := n + 1) (fun γ _ => ?_) (Nat.lt_succ_of_le le) le simple
    (loop_shifted lo c ▸ (map_add_mem h.mem).1) ne (small_shifted lo c), block, ne₁, ne₂⟩
  rw [initial_eq (by simpa using simple), loop_moved, braid_invRev]

/-- Inside a tube, a braid acts as its strands in that tube do. -/
theorem smul_in_tube (inside : p ∈ T.inside n) (parallel : T.Parallel) (block : IsBlock T.2 lo hi)
    (mem : x ∈ Fr 0 (hi - lo)) :
    p • braid T.1 • FreeGroup.map (lo + ·) x = braid T.1 • FreeGroup.map (lo + ·) x ↔
      delete (braid T.1 • Ico lo hi) p • x = x := by
  obtain ⟨mem', back⟩ := map_add_mem mem
  obtain ⟨γ, hγ, acts⟩ := Frame.exists_blockBraid inside block
  have same := (Frame.delete_blockBraid acts).2
  rw [delete_mul, delete_mul, smul_Ico hγ, parallel lo hi block, mul_one, one_mul] at same
  have image := keep_smul (Ico lo hi) γ (FreeGroup.map (lo + ·) x)
  rw [smul_Ico hγ, back, ← same] at image
  rw [acts _ mem', smul_left_cancel_iff, ← image]
  exact ⟨fun eq => by rw [eq, back], fun eq => by rw [← map_keep_Ico (smul_mem_Fr hγ mem'), eq]⟩

/-! ## One cut -/

/-- A loop in the block `lo, …, hi - 1` that `g` fixes, in the coordinates of the block. -/
def fixedInBlock (g : Word) (T : Frame) (lo hi : ℕ) : Option LoopCode :=
  if 2 ≤ hi - lo then fixedLoop (hi - lo) (deleteWord (braid T.1 • Ico lo hi) g) else none

/-- Cut the first block that has a fixed loop. -/
def splitStep (n : ℕ) (g : Word) (T : Frame) : Frame :=
  ((sorted (blocks T.2)).findSome? fun b =>
    (fixedInBlock g T b.1 b.2).map fun c => T.cut b.1 b.2 (straightenIn n b.1 b.2 c)).getD T

@[polytime] theorem polyTime_splitStep : PolyTime fun p : ℕ × Word × Frame => splitStep p.1 p.2.1 p.2.2 := by polytime

/-- The size of the loop that is found does not depend on the word of the frame. -/
theorem size_fixedInBlock : ∃ e, ∀ n g T lo hi c, hi ≤ n → fixedInBlock g T lo hi = some c →
    LoopCode.size c ≤ (g.length * (2 * n + 6) + 2 * n + 4) ^ e := by
  have : PolyTime fun p : ℕ × Word => (fixedLoop p.1 p.2).elim 0 LoopCode.size := by polytime
  obtain ⟨e, le⟩ := this.ptime.pbound
  refine ⟨e, fun n g T lo hi c hn found => ?_⟩
  have le := le (hi - lo, deleteWord (braid T.1 • Ico lo hi) g)
  dsimp only at le
  rw [(Option.ite_none_right_eq_some.1 found).2, ← codeLength_eq, codeLength_pair, codeLength_eq, size_enc_nat] at le
  have word := codeLength_word_le (n := n)
    (fun l hl => by have := onStrands_deleteWord _ _ l hl; simp at this; omega)
    (length_deleteWord_le (braid T.1 • Ico lo hi) g)
  exact le.trans (Nat.pow_le_pow_left (by dsimp only; omega) e)

/-- How much one cut adds to the length of the word of the frame. -/
def splitGrowth (n : ℕ) (g : Word) : ℕ :=
  3 * relaxBound n ((g.length * (2 * n + 6) + 2 * n + 4) ^ size_fixedInBlock.choose)

/-- A frame with parallel strands, inside whose tubes the braid `g` acts. -/
structure Confines (n : ℕ) (g : Word) (T : Frame) : Prop where
  valid : T.Valid n
  mem : braid g ∈ T.inside n
  parallel : T.Parallel

/-- The search finds a fixed loop in no block. -/
def Unsplit (g : Word) (T : Frame) : Prop := ∀ lo hi, IsBlock T.2 lo hi → fixedInBlock g T lo hi = none

theorem splitStep_cases (n : ℕ) (g : Word) (T : Frame) : Unsplit g T ∧ splitStep n g T = T ∨
    ∃ lo hi c, IsBlock T.2 lo hi ∧ fixedInBlock g T lo hi = some c ∧
      splitStep n g T = T.cut lo hi (straightenIn n lo hi c) := by
  unfold splitStep
  generalize found : List.findSome? _ (sorted (blocks T.2)) = result
  cases result with
  | none =>
    exact .inl ⟨fun lo hi block =>
      Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 found (lo, hi) (mem_sorted.2 (mem_blocks.2 block))), rfl⟩
  | some T' =>
    obtain ⟨b, block, cut⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨c, fixed, eq⟩ := Option.map_eq_some_iff.1 cut
    exact .inr ⟨b.1, b.2, c, mem_blocks.1 (mem_sorted.1 block), fixed, by rw [eq, Option.getD_some]⟩

/-- A cut along a fixed loop keeps the braid inside the tubes. -/
theorem Confines.step (h : Confines n g T) : Unsplit g T ∧ splitStep n g T = T ∨
    #T.2 < #(splitStep n g T).2 ∧ Confines n g (splitStep n g T) ∧
      (splitStep n g T).1.length ≤ T.1.length + splitGrowth n g := by
  refine (splitStep_cases n g T).imp_right ?_
  rintro ⟨lo, hi, c, block, found, eq⟩
  have le := h.valid.le_last _ block.hi_mem
  have small := (small_shifted lo c).mono (size_fixedInBlock.choose_spec n g T lo hi c le found)
  rw [fixedInBlock, Option.ite_none_right_eq_some] at found
  have on : OnStrands 0 (hi - lo) (deleteWord (braid T.1 • Ico lo hi) g) := by
    simpa using onStrands_deleteWord (braid T.1 • Ico lo hi) g
  obtain ⟨essential, fixed⟩ := fixedLoop_eq_some found.1 on found.2
  rw [braid_deleteWord, ← smul_in_tube h.mem h.parallel block essential.mem, ← loop_shifted] at fixed
  have splits := splits_straightenIn essential block le
  rw [eq, splitGrowth]
  generalize straightenIn n lo hi c = d at splits
  refine ⟨by rw [splits.card_eq]; omega,
    ⟨splits.valid h.valid, Frame.mem_inside.2 ⟨h.mem.1, fun j hj => ?_⟩, splits.parallel h.parallel⟩,
    splits.length_cut_le small⟩
  have old := (Frame.mem_inside.1 h.mem).2
  rcases mem_insert.1 hj with rfl | hj
  · rw [splits.smul_new, smul_mul', old _ block.lo_mem, ← upright_smul, fixed]
  · rw [splits.smul_old hj, old j hj]

/-- When there is nothing left to cut, the only fixed loop in a tube is its wall. -/
theorem Confines.round_of_fixed (h : Confines n g T) (unsplit : Unsplit g T) (block : IsBlock T.2 lo hi)
    (simple : Simple s) (mem : s ∈ Fr lo hi) (ne : s ≠ 1) (fixed : braid g • braid T.1 • s = braid T.1 • s) :
    s = around lo hi ∨ s = (around lo hi)⁻¹ := by
  obtain ⟨β, hβ, k, pos, le, eq⟩ := simple.exists_braid mem ne
  rcases le.eq_or_lt with rfl | lt
  · rwa [smul_around hβ le_rfl le_rfl] at eq
  have two : 2 ≤ hi - lo := by omega
  have essential : Essential (hi - lo) (delete (Ico lo hi) β • around 0 (k - lo)) :=
    (essential_around (by omega) (by omega) (by omega)).smul (by simpa using delete_mem (Ico lo hi) β)
  have on : OnStrands 0 (hi - lo) (deleteWord (braid T.1 • Ico lo hi) g) := by
    simpa using onStrands_deleteWord (braid T.1 • Ico lo hi) g
  have found := unsplit lo hi block
  rw [fixedInBlock, ite_eq_left two] at found
  refine (fixedLoop_eq_none two on found essential ?_).elim
  rw [braid_deleteWord, ← smul_in_tube h.mem h.parallel block essential.mem, ← shift_smul, shift_delete hβ,
    map_add_around, Nat.add_sub_cancel' pos.le]
  rcases eq with rfl | rfl
  exacts [fixed, by simpa only [smul_inv', inv_inj] using fixed]

/-! ## All the cuts -/

theorem iterate_splitStep (hg : OnStrands 0 n g) (i : ℕ) : Confines n g ((splitStep n g)^[i] (Frame.whole n)) ∧
    ((splitStep n g)^[i] (Frame.whole n)).1.length ≤ i * splitGrowth n g := by
  induction i with
  | zero =>
    refine ⟨⟨Frame.valid_whole, Frame.mem_inside.2 ⟨hg.mem, ?_⟩, Frame.parallel_whole⟩, Nat.zero_le _⟩
    simpa [Frame.whole] using smul_around hg.mem le_rfl le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    generalize (splitStep n g)^[i] (Frame.whole n) = T at ih
    rcases ih.1.step with ⟨-, eq⟩ | ⟨-, confines, len⟩
    · rw [eq]
      exact ⟨ih.1, ih.2.trans (Nat.le_add_right ..)⟩
    · exact ⟨confines, len.trans (Nat.add_le_add_right ih.2 _)⟩

theorem polyTimeOn_split :
    PolyTimeOn (fun p : ℕ × Word => OnStrands 0 p.1 p.2) fun p => (splitStep p.1 p.2)^[p.1] (Frame.whole p.1) :=
  polyTimeOn_iterate (step := fun p : ℕ × Word => splitStep p.1 p.2)
    (bound := fun p => (p.1 * splitGrowth p.1 p.2 + (p.1 + 1)) * (2 * p.1 + 6) + 3)
    (by polytime) (by polytime) (by polytime) (by polytime) fun _ hg i le =>
      let ⟨confines, len⟩ := iterate_splitStep hg i
      confines.valid.codeLength_le (len.trans (Nat.mul_le_mul_right _ le))

/-- The finest frame inside whose tubes the braid `g` acts. -/
def splitFrame (n : ℕ) (g : Word) : Frame :=
  clocked (fun p : ℕ × Word => OnStrands 0 p.1 p.2) (fun p => (splitStep p.1 p.2)^[p.1] (Frame.whole p.1)) (n, g)

@[polytime] theorem polyTime_splitFrame : PolyTime fun p : ℕ × Word => splitFrame p.1 p.2 := polyTime_clocked ..

/-- **The simple loops that `g` fixes are those that stay outside the tubes.** -/
theorem splitFrame_spec (hg : OnStrands 0 n g) : (splitFrame n g).Valid n ∧
    ∀ x, IsLoop n x → ((splitFrame n g).inside n ≤ MulAction.stabilizer Braid x ↔ braid g • x = x) := by
  have h := (iterate_splitStep hg n).1
  have unsplit := done_iterate (splitStep n g) (Frame.whole n) n (Confines n g) (Unsplit g) (fun T => #T.2)
    (fun i => (iterate_splitStep hg i).1) (fun _ h => h.valid.card_le_add Frame.valid_whole)
    fun _ h => h.step.imp_right And.left
  rw [show splitFrame n g = (splitStep n g)^[n] (Frame.whole n) from polyTimeOn_split.clocked_eq (a := (n, g)) hg]
  generalize (splitStep n g)^[n] (Frame.whole n) = T at h unsplit
  refine ⟨h.valid, fun x hx => ⟨fun le => le h.mem, fun fixed p hp => ?_⟩⟩
  -- The braid fixes every syllable of a fixed loop, so these are walls of tubes.
  refine h.valid.smul_eq_of_round hp hx.mem fun lo hi s block syllable => ?_
  have stays := syllable.smul_eq ((Frame.carries_of_inside h.mem).keepsBlock block) (by simp [mul_smul, fixed])
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at stays
  exact h.round_of_fixed unsplit block (syllable.simple (by simpa using hx.simple)) syllable.mem syllable.ne_one stays

end BraidConjugacy
