import BraidConjugacy.Algorithms.Cut
import BraidConjugacy.Algorithms.LeastSyllable

/-!
# Growing a frame along a list of loops

Start with a single tube. While some loop of the list still passes through a tube, cut that tube along the least such
segment. After at most `n` cuts the tubes are the holes in the net of loops. Every step commutes with braids, so the
result is canonical. This is the counterpart of the paper's Lemma 14.4.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n i lo hi : ℕ} {T T' : Frame} {L L' : List LoopCode} {c : LoopCode} {s x : F} {φ : Braid}

/-- A bound on the sizes of the loops of a list and of their inverses. -/
def listSize (n : ℕ) (L : List LoopCode) : ℕ := (L.map LoopCode.size).sum + n

/-- Relax the least loose syllable, whose block and start are `t`. It is still the least after a braid on its block, so
we can read it by looking for the least syllable again. -/
def relaxLeast (n : ℕ) (L : List LoopCode) (T : Frame) (t : (ℕ × ℕ) × Word) : LoopCode :=
  relax t.1.1 t.1.2 (moveBound n (3 * (listSize n L + 3 * T.1.length) + 1)) fun γ =>
    ((leastStart n (T.1 ++ γ, T.2) L).getD t).2

/-- Cut the frame along the least loose syllable, if there is one. -/
def growStep (n : ℕ) (L : List LoopCode) (T : Frame) : Frame :=
  (leastStart n T L).elim T fun t => T.cut t.1.1 t.1.2 (relaxLeast n L T t)

/-- The frame after `i` steps. -/
def grow (n : ℕ) (L : List LoopCode) (i : ℕ) : Frame := (growStep n L)^[i] (Frame.whole n)

@[polytime] theorem Frame.polyTime_cut :
    PolyTime fun p : Frame × ℕ × ℕ × LoopCode => p.1.cut p.2.1 p.2.2.1 p.2.2.2 := by polytime

@[polytime] theorem polyTime_relaxLeast :
    PolyTime fun p : ℕ × List LoopCode × Frame × (ℕ × ℕ) × Word => relaxLeast p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  polyTime_relax (by polytime) (by polytime) (by polytime) (by polytime)

@[polytime] theorem polyTime_growStep :
    PolyTime fun p : ℕ × List LoopCode × Frame => growStep p.1 p.2.1 p.2.2 := by polytime

theorem grow_zero : grow n L 0 = Frame.whole n := Function.iterate_zero_apply ..

theorem grow_succ : grow n L (i + 1) = growStep n L (grow n L i) := Function.iterate_succ_apply' ..

variable (hL : ∀ c ∈ L, IsLoop n (loop c))
include hL

theorem small_listSize (hx : x ∈ loopsOf L ∨ x⁻¹ ∈ loopsOf L) : IsLoop n x ∧ Small (listSize n L) x := by
  have small {c} (hc : c ∈ L) : Small (L.map LoopCode.size).sum (loop c) :=
    (small_loop c).mono (List.le_sum_of_mem (List.mem_map_of_mem (f := LoopCode.size) hc))
  rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, eq⟩
  · exact ⟨hL c hc, (small hc).mono (Nat.le_add_right ..)⟩
  · rw [← inv_inv x, ← eq]
    exact ⟨(hL c hc).inv, (small hc).inv (hL c hc).abs_wind_le⟩

theorem Tight.growStep_eq (h : Tight T (loopsOf L)) (hT : T.Valid n) : growStep n L T = T := by
  rw [growStep, h.leastStart_eq hT.le_last hL, Option.elim_none]

theorem LeastLoose.growStep_eq (h : LeastLoose T (loopsOf L) lo hi s) (hT : T.Valid n) :
    ∃ c, Splits n T lo hi c s ∧ growStep n L T = T.cut lo hi c := by
  have le := hT.le_last _ h.block.hi_mem
  obtain ⟨x, hx, syllable⟩ := h.syllable
  obtain ⟨isLoop, small⟩ := small_listSize hL hx
  have small := small.smul (invRev T.1)
  rw [braid_invRev, invRev_length] at small
  refine ⟨relaxLeast n L T ((lo, hi), s.toWord.take (n + 1)), ⟨?_, h.block, h.ne_around, h.ne_around_inv⟩,
    by rw [growStep, h.leastStart_eq hT.le_last hL, Option.elim_some]⟩
  simp only [relaxLeast]
  refine straightens_relax (m := n + 1) (fun γ hγ => ?_) (Nat.lt_succ_of_le le) le
    (syllable.simple (by simpa using isLoop.simple)) syllable.mem syllable.ne_one (syllable.small small)
  have same : Frame.Carries 1 T (T.1 ++ γ, T.2) := ⟨rfl, fun j hj => by
    rw [one_smul, braid_append, mul_smul, smul_around_of_outside hγ.mem (h.block.no_cut j hj)]⟩
  have moved : LeastLoose (T.1 ++ γ, T.2) (loopsOf L) lo hi ((braid γ)⁻¹ • s) := by simpa using h.carry same
  simp only [moved.leastStart_eq hT.le_last hL, Option.getD_some]

/-- Either no loop passes through a tube, or the step cuts along the least loose syllable. -/
theorem growStep_cases (hT : T.Valid n) : Tight T (loopsOf L) ∧ growStep n L T = T ∨
    ∃ lo hi c s, LeastLoose T (loopsOf L) lo hi s ∧ Splits n T lo hi c s ∧ growStep n L T = T.cut lo hi c := by
  by_cases h : ∃ lo hi s, Loose T (loopsOf L) lo hi s
  · obtain ⟨_, _, _, h⟩ := h
    obtain ⟨lo, hi, s, h⟩ := h.exists_least
    obtain ⟨c, hc⟩ := h.growStep_eq hL hT
    exact .inr ⟨lo, hi, c, s, h, hc⟩
  · have tight : Tight T (loopsOf L) := fun lo hi s loose => h ⟨lo, hi, s, loose⟩
    exact .inl ⟨tight, tight.growStep_eq hL hT⟩

theorem valid_grow (i : ℕ) : (grow n L i).Valid n := by
  induction i with
  | zero => exact Frame.valid_whole
  | succ i ih =>
    rcases growStep_cases hL ih with ⟨-, eq⟩ | ⟨lo, hi, c, s, -, h, eq⟩ <;> rw [grow_succ, eq]
    exacts [ih, h.valid ih]

/-- After `n` steps no loop passes through a tube. -/
theorem tight_grow : Tight (grow n L n) (loopsOf L) :=
  done_iterate (growStep n L) (Frame.whole n) n (Frame.Valid n) (Tight · (loopsOf L)) (·.2.card) (valid_grow hL)
    (fun _ hT => hT.card_le_add Frame.valid_whole) fun _ hT =>
      (growStep_cases hL hT).imp_right fun ⟨_, _, _, _, _, h, eq⟩ => by simp only [eq, h.card_eq, Nat.lt_add_one]

theorem isLoop_of_image (hφ : φ ∈ Br 0 n) (image : loopsOf L' = (φ • ·) '' loopsOf L) :
    ∀ c ∈ L', IsLoop n (loop c) := by
  intro c' hc'
  obtain ⟨_, ⟨c, hc, rfl⟩, eq⟩ : loop c' ∈ (φ • ·) '' loopsOf L := image ▸ ⟨c', hc', rfl⟩
  exact eq ▸ (hL c hc).smul hφ

/-- **Growing commutes with braids.** -/
theorem carries_grow (hφ : φ ∈ Br 0 n) (image : loopsOf L' = (φ • ·) '' loopsOf L) (i : ℕ) :
    Frame.Carries φ (grow n L i) (grow n L' i) := by
  have hL' := isLoop_of_image hL hφ image
  induction i with
  | zero =>
    rw [grow_zero, grow_zero]
    exact ⟨rfl, by simpa [Frame.whole] using smul_around hφ le_rfl le_rfl⟩
  | succ i ih =>
    rw [grow_succ, grow_succ]
    have hT := valid_grow hL i
    have hT' := valid_grow hL' i
    generalize grow n L i = T, grow n L' i = T' at *
    rcases growStep_cases hL hT with ⟨tight, eq⟩ | ⟨lo, hi, c, s, least, h, eq⟩ <;> rw [eq]
    · rwa [Tight.growStep_eq hL' (fun lo hi s loose => tight _ _ _ ((image ▸ loose).carry_back ih)) hT']
    obtain ⟨c', h', eq'⟩ := (image ▸ least.carry ih).growStep_eq hL' hT'
    have len : c'.2.length = c.2.length := by rw [h'.upright_eq.2, wind_smul, h.upright_eq.2]
    rw [eq']
    refine ⟨by simp only [Frame.cut, len, ih.cuts], fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [h.smul_new, ← len, h'.smul_new, smul_mul', ih.loops _ h.block.lo_mem, ← upright_smul,
        mul_smul, mul_smul, smul_inv_smul]
    · rw [h.smul_old hj, h'.smul_old (ih.cuts ▸ hj), ih.loops j hj]

/-- The braids that fix all the loops are those that act inside the tubes. -/
theorem inside_grow : (grow n L n).inside n = fixing n (loopsOf L) := by
  refine le_antisymm (fun φ hφ => ?_) fun φ hφ => ?_
  · refine mem_fixing.2 ⟨hφ.1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    refine (valid_grow hL n).smul_eq_of_round hφ (hL c hc).mem fun lo hi s block syllable => ?_
    by_contra loose
    exact tight_grow hL lo hi s ⟨block, (not_or.1 loose).1, (not_or.1 loose).2, _, .inl ⟨c, hc, rfl⟩, syllable⟩
  · have same : loopsOf L = (φ • ·) '' loopsOf L := ((Set.image_congr (mem_fixing.1 hφ).2).trans (Set.image_id' _)).symm
    exact Frame.mem_inside.2 ⟨hφ.1, (carries_grow hL hφ.1 same n).loops⟩

end BraidConjugacy
