import BraidConjugacy.Algorithms.Grow

/-!
# The growing frame stays short

Each cut reads the loops from the current frame, so a careless estimate would multiply the length of the frame's word by
a polynomial at each of `n` steps. Two observations make the growth additive. A new loop of the frame consists of a part
of an old one, a part of a given loop, and another part of an old one. And since the strands of each tube are parallel,
the syllable that has to be relaxed is this new loop with the pegs of the other tubes deleted.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul
open Complexity

variable {n i lo hi B H : ℕ} {L : List LoopCode} {p q s x : F} {β : Braid}

/-- A path from outside a block to inside it meets one of the two loops beside the block. This remains true after any
braid, because it depends only on the order of the four ends. -/
theorem exists_entry (hp : Outside lo hi p) (hq : ¬Outside lo hi q) (left : Small B (β • around 0 lo)⁻¹)
    (right : Small B (β • around 0 hi)⁻¹) : ∃ m, Small B m ∧ Between (β • p) m (β • q) := by
  rw [Outside, ← not_le, dir_le_iff, dir_le_iff] at hp hq
  rw [not_or, not_not] at hq
  have up {a b : F} (h : a ≤ b) := β.smul_le_smul.2 h
  obtain ⟨m, side, path⟩ : ∃ m, Between (β • (around 0 lo)⁻¹) m (β • (around 0 hi)⁻¹) ∧ Between (β • p) m (β • q) := by
    rcases hp with hp | hp
    · exact (exists_between_of_le (up hp) (up (not_le.1 hq.1).le) (up hq.2)).imp fun _ h => h.symm
    · exact (exists_between_of_le (up (not_le.1 hq.1).le) (up hq.2) (up (not_le.1 hp).le)).imp
        fun _ h => ⟨h.1, h.2.symm⟩
  rw [smul_inv', smul_inv'] at side
  refine ⟨m, ?_, path⟩
  rw [← mk_toWord (x := m)]
  rcases side.or 1 with h | h
  exacts [left.of_prefix (between_one_iff.1 h.symm), right.of_prefix (between_one_iff.1 h)]

/-- A segment of a loop in a tube, closed up along the loops beside the tube, is only additively larger than those. -/
theorem IsSyllable.small_smul (h : IsSyllable lo hi x s) (small : Small H (β • x)) (left : Small B (β • around 0 lo)⁻¹)
    (right : Small B (β • around 0 hi)⁻¹) (turns : |wind s| ≤ n) : Small (B + 3 * H + n + 3) (β • s) := by
  obtain ⟨ne, mem, p, q, hp, hq, eq⟩ := h
  obtain ⟨a, ha, enter⟩ := exists_entry hp (hq.not_mul mem ne) left right
  obtain ⟨b, hb, leave⟩ := exists_entry hq (hp.not_mul (inv_mem mem) (inv_ne_one.2 ne)) left right
  have whole : (β • p)⁻¹ * (β • s * β • q) = β • x := by rw [← smul_mul', ← eq, smul_mul', inv_mul_cancel_left]
  have middle := small.between (a := (β • p)⁻¹ * a) (b := (β • p)⁻¹ * (β • s * b))
    (by simpa only [smul_mul', whole, inv_mul_cancel] using (between_mul_left (β • p)⁻¹).2 enter)
    (by simpa only [smul_mul', smul_inv', whole, mul_inv_cancel_left, inv_mul_cancel] using
      (between_mul_left (β • p)⁻¹).2 ((between_mul_left (β • s)).2 leave.symm))
  have first := ha.mul_add middle
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at first
  have := first.mul_inv (k := n) (hb.mono (by omega)) (by rwa [mul_inv_cancel_right, wind_smul])
  rw [mul_inv_cancel_right] at this
  exact this.mono (by omega)

theorem norm_map_keep_le (f : ℕ → ℕ) (S : Finset ℕ) (w : Word) : (FreeGroup.map f (keep S (mk w))).norm ≤ w.length := by
  induction w with
  | nil => simp [← one_eq_mk]
  | cons l w ih =>
    have letter : (FreeGroup.map f (keep S (mk [l]))).norm ≤ 1 := by
      rw [mk_letter]
      by_cases h : l.1 ∈ S <;> cases l.2 <;> simp [keep_of, h]
    rw [show (mk (l :: w) : F) = mk [l] * mk w from rfl, map_mul, map_mul, List.length_cons]
    exact (FreeGroup.norm_mul_le ..).trans (by omega)

/-- Deleting pegs keeps a simple loop small, since it only deletes letters from a code. -/
theorem small_of_parallel (parallel : delete (Finset.Ico lo hi) β = 1) (mem : s ∈ Fr lo hi) (isLoop : IsLoop n (β • s))
    (small : Small H (β • s)) : Small (n + 3 * relaxBound n H) s := by
  obtain ⟨c, h⟩ := isLoop.exists_straightens
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, braid c.1 • S = β • Finset.Ico lo hi := ⟨_, smul_inv_smul ..⟩
  have eq : braid (shiftWord lo (deleteWord S c.1)) • FreeGroup.map (lo + ·) (keep S (mk c.2)) = s := by
    rw [braid_shiftWord_smul, braid_deleteWord, ← keep_smul, hS, ← loop, h.loop_eq, keep_smul, parallel,
      one_smul, map_keep_Ico mem]
  refine eq ▸ ((small_norm _).smul _).mono ?_
  have := norm_map_keep_le (lo + ·) S c.2
  have := h.isStandard.mk_eq.2.1
  have := (length_deleteWord_le S c.1).trans (h.length_le H small)
  rw [length_shiftWord]
  omega

/-- How much one cut adds to the size of the loops of the frame. -/
def sizeStep (n : ℕ) (L : List LoopCode) : ℕ := 3 * listSize n L + 4 * n + 4

/-- How much one cut adds to the length of its word. -/
def lengthStep (n : ℕ) (L : List LoopCode) : ℕ := 3 * relaxBound n (n + 3 * relaxBound n (n + n * sizeStep n L))

/-- **Both the loops of the frame and its word grow additively.** -/
theorem grow_short (hL : ∀ c ∈ L, IsLoop n (loop c)) (le : i ≤ n) : (grow n L i).Parallel ∧
    (∀ j ∈ (grow n L i).2, Small (n + i * sizeStep n L) (braid (grow n L i).1 • around 0 j)) ∧
    (grow n L i).1.length ≤ i * lengthStep n L := by
  induction i with
  | zero =>
    refine ⟨Frame.parallel_whole, fun j hj => ?_, Nat.zero_le _⟩
    rw [show braid (grow n L 0).1 = 1 from rfl, one_smul]
    exact (small_mk _).mono (by simpa using (valid_grow hL 0).le_last j hj)
  | succ i ih =>
    obtain ⟨parallel, small, len⟩ := ih (by omega)
    have hT := valid_grow hL i
    have steps := Nat.mul_le_mul_right (sizeStep n L) le
    simp only [grow_succ, Nat.succ_mul i] at steps ⊢
    generalize grow n L i = T at *
    rcases growStep_cases hL hT with ⟨-, eq⟩ | ⟨lo, hi, c, s, least, h, eq⟩ <;> rw [eq]
    · exact ⟨parallel, fun j hj => (small j hj).mono (by omega), by omega⟩
    obtain ⟨x, hx, syllable⟩ := least.syllable
    obtain ⟨isLoop, size⟩ := small_listSize hL hx
    have hs : IsLoop n s := ⟨Fr_mono (Nat.zero_le _) (hT.le_last _ h.block.hi_mem) syllable.mem, syllable.ne_one,
      syllable.simple (by simpa using isLoop.simple)⟩
    have turns {j} (hj : j ∈ T.2) : |wind (braid T.1 • around 0 j)| ≤ n := by simpa using hT.le_last j hj
    -- The loop along which we cut is only additively larger than the loops of the frame.
    have new := syllable.small_smul (β := braid T.1) (by rwa [smul_inv_smul])
      ((small _ h.block.lo_mem).inv (turns h.block.lo_mem)) ((small _ h.block.hi_mem).inv (turns h.block.hi_mem))
      hs.abs_wind_le
    have step : sizeStep n L = 3 * listSize n L + 4 * n + 4 := rfl
    -- Hence the syllable is small, however long the word of the frame is, and relaxing it adds few letters.
    have short := small_of_parallel (H := n + n * sizeStep n L) (parallel _ _ h.block) syllable.mem
      (hs.smul hT.onStrands.mem) (new.mono (by omega))
    refine ⟨h.parallel parallel, fun j hj => ?_, (h.length_cut_le short).trans (Nat.add_le_add_right len _)⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have : Small (n + i * sizeStep n L + n + 3 * listSize n L + n + 3 + n) (upright (braid T.1 • s)) := by
        unfold upright
        split
        exacts [new.mono (Nat.le_add_right ..), new.inv (hs.smul hT.onStrands.mem).abs_wind_le]
      rw [h.smul_new]
      exact (Small.mul ((small _ h.block.lo_mem).mono (by omega)) this (turns h.block.lo_mem)).mono (by omega)
    · rw [h.smul_old hj]
      exact (small j hj).mono (by omega)

theorem Frame.Valid.codeLength_le {T : Frame} (h : T.Valid n) (len : T.1.length ≤ B) :
    codeLength T ≤ (B + (n + 1)) * (2 * n + 6) + 3 := by
  have word := codeLength_word_le (n := n) (fun l hl => by have := h.onStrands l hl; omega) len
  have cuts : codeLength T.2 ≤ (n + 1) * (2 * n + 6) + 1 := by
    rw [codeLength_eq]
    refine (size_enc_list_le (l := sorted T.2) (k := 2 * n + 5) fun c hc => ?_).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simpa [sorted] using h.card_le)))
    have := h.le_last c (mem_sorted.1 hc)
    rw [size_enc_nat]
    omega
  rw [codeLength_pair, Nat.add_mul]
  omega

theorem polyTimeOn_grow :
    PolyTimeOn (fun p : ℕ × List LoopCode => ∀ c ∈ p.2, IsLoop p.1 (loop c)) fun p => grow p.1 p.2 p.1 :=
  polyTimeOn_iterate (step := fun p : ℕ × List LoopCode => growStep p.1 p.2)
    (bound := fun p => (p.1 * lengthStep p.1 p.2 + (p.1 + 1)) * (2 * p.1 + 6) + 3)
    (by polytime) (by polytime) (by polytime) (by polytime) fun _ hL i le =>
      (valid_grow hL i).codeLength_le ((grow_short hL le).2.2.trans (Nat.mul_le_mul_right _ le))

end BraidConjugacy
