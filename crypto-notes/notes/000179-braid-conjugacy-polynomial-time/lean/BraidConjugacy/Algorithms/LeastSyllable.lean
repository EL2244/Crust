import BraidConjugacy.Algorithms.Normalise
import BraidConjugacy.Algorithms.Syllables

/-!
# The first segment that still enters a tube

Given a frame and some loops, a syllable is *loose* if it passes between the pegs of its tube and does not just go
around them. Among all loose syllables we pick the one that leaves the base point first. This choice commutes with
braids, like the choice of the first segment in the paper's Lemma 14.4. Its first letters can be read off the short
subwords of the loops.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n m lo hi lo' hi' : ℕ} {T T' : Frame} {L : List LoopCode} {c : LoopCode} {X : Set F} {s s' x : F}
  {φ : Braid} {v : Word}

/-- The loops of a list of codes. -/
def loopsOf (L : List LoopCode) : Set F := {x | ∃ c ∈ L, loop c = x}

/-- The braid `φ` carries the frame `T` to the frame `T'`. -/
structure Frame.Carries (φ : Braid) (T T' : Frame) : Prop where
  cuts : T'.2 = T.2
  loops : ∀ c ∈ T.2, φ • braid T.1 • around 0 c = braid T'.1 • around 0 c

theorem Frame.Carries.inv (h : Frame.Carries φ T T') : Frame.Carries φ⁻¹ T' T :=
  ⟨h.cuts.symm, fun c hc => inv_smul_eq_iff.2 (h.loops c (h.cuts ▸ hc)).symm⟩

theorem Frame.Carries.keepsBlock (h : Frame.Carries φ T T') (block : IsBlock T.2 lo hi) :
    KeepsBlock lo hi ((braid T'.1)⁻¹ * φ * braid T.1) :=
  ⟨block.lt.le, by rw [mul_smul, mul_smul, h.loops _ block.lo_mem, inv_smul_smul],
    by rw [mul_smul, mul_smul, h.loops _ block.hi_mem, inv_smul_smul]⟩

theorem Frame.carries_of_inside (h : φ ∈ T.inside n) : Frame.Carries φ T T := ⟨rfl, (Frame.mem_inside.1 h).2⟩

/-- A loop whose syllables all go around their tubes is fixed by every braid inside the tubes. -/
theorem Frame.Valid.smul_eq_of_round (hT : T.Valid n) (hφ : φ ∈ T.inside n) (mem : x ∈ Fr 0 n)
    (round : ∀ lo hi s, IsBlock T.2 lo hi → IsSyllable lo hi ((braid T.1)⁻¹ • x) s →
      s = around lo hi ∨ s = (around lo hi)⁻¹) : φ • x = x := by
  have := smul_eq_of_syllables (π := (braid T.1)⁻¹ * φ * braid T.1) hT.zero_mem hT.last_mem
    (smul_mem_Fr (inv_mem hT.onStrands.mem) mem) fun lo hi s block syllable => by
      rcases round lo hi s block syllable with rfl | rfl <;>
        simp only [smul_inv', ((Frame.carries_of_inside hφ).keepsBlock block).smul_around]
  simpa [mul_smul] using this

/-- Seen from the frame `T`, a loop of `X` or its inverse has the syllable `s`, and `s` separates the pegs of its
block. -/
structure Loose (T : Frame) (X : Set F) (lo hi : ℕ) (s : F) : Prop where
  block : IsBlock T.2 lo hi
  ne_around : s ≠ around lo hi
  ne_around_inv : s ≠ (around lo hi)⁻¹
  syllable : ∃ x, (x ∈ X ∨ x⁻¹ ∈ X) ∧ IsSyllable lo hi ((braid T.1)⁻¹ • x) s

/-- No loop of `X` passes between the pegs of a tube. -/
def Tight (T : Frame) (X : Set F) : Prop := ∀ lo hi s, ¬Loose T X lo hi s

/-- `s` is the least of the loose syllables. -/
structure LeastLoose (T : Frame) (X : Set F) (lo hi : ℕ) (s : F) : Prop extends Loose T X lo hi s where
  le : ∀ lo' hi' s', Loose T X lo' hi' s' → s ≤ s'

theorem Loose.carry (h : Loose T X lo hi s) (hφ : Frame.Carries φ T T') :
    Loose T' ((φ • ·) '' X) lo hi (((braid T'.1)⁻¹ * φ * braid T.1) • s) := by
  have keeps := hφ.keepsBlock h.block
  obtain ⟨x, hx, syllable⟩ := h.syllable
  refine ⟨hφ.cuts ▸ h.block, ?_, ?_, φ • x, hx.imp (⟨_, ·, rfl⟩) (⟨_, ·, smul_inv' ..⟩), ?_⟩
  · rw [← keeps.smul_around]
    exact fun eq => h.ne_around (smul_left_cancel _ eq)
  · rw [← keeps.smul_around, ← smul_inv']
    exact fun eq => h.ne_around_inv (smul_left_cancel _ eq)
  · simpa only [mul_smul, smul_inv_smul] using syllable.smul keeps

theorem Loose.carry_back (h : Loose T' ((φ • ·) '' X) lo hi s) (hφ : Frame.Carries φ T T') :
    Loose T X lo hi (((braid T'.1)⁻¹ * φ * braid T.1)⁻¹ • s) := by
  simpa [Set.image_image, mul_assoc] using h.carry hφ.inv

/-- The choice commutes with braids, because they preserve the order of loops. -/
theorem LeastLoose.carry (h : LeastLoose T X lo hi s) (hφ : Frame.Carries φ T T') :
    LeastLoose T' ((φ • ·) '' X) lo hi (((braid T'.1)⁻¹ * φ * braid T.1) • s) :=
  ⟨h.toLoose.carry hφ, fun _ _ _ h' =>
    ((Braid.smul_le_smul _).2 (h.le _ _ _ (h'.carry_back hφ))).trans_eq (smul_inv_smul ..)⟩

theorem Loose.block_eq (h : Loose T X lo hi s) (h' : Loose T X lo' hi' s') (eq : dir s = dir s') :
    lo = lo' ∧ hi = hi' := by
  obtain ⟨_, -, a⟩ := h.syllable
  obtain ⟨_, -, a'⟩ := h'.syllable
  have := not_outside a.mem a.ne_one
  have := not_outside a'.mem a'.ne_one
  have := h.block.eq_or_disjoint h'.block
  unfold Outside at *
  omega

theorem Loose.exists_least (h : Loose T (loopsOf L) lo hi s) : ∃ lo hi s, LeastLoose T (loopsOf L) lo hi s := by
  have finite : {s | ∃ lo hi, Loose T (loopsOf L) lo hi s}.Finite := by
    refine (L.finite_toSet.biUnion fun c _ =>
      (finite_syllables ((braid T.1)⁻¹ • loop c)).union (finite_syllables ((braid T.1)⁻¹ • (loop c)⁻¹))).subset ?_
    rintro s ⟨lo, hi, -, -, -, x, ⟨c, hc, eq⟩ | ⟨c, hc, eq⟩, h⟩
    · exact Set.mem_biUnion (x := c) hc (.inl ⟨lo, hi, by rwa [eq]⟩)
    · exact Set.mem_biUnion (x := c) hc (.inr ⟨lo, hi, by rwa [eq, inv_inv]⟩)
  obtain ⟨s, ⟨lo, hi, h⟩, le⟩ := Set.exists_min_image _ id finite ⟨s, lo, hi, h⟩
  exact ⟨lo, hi, s, h, fun lo hi s h => le s ⟨lo, hi, h⟩⟩

/-! ## Reading it -/

/-- The first `m` letters of each syllable of a coded loop and of its inverse. -/
def syllableStarts (m lo hi : ℕ) (c : LoopCode) : List Word :=
  (((List.range (m + 1)).flatMap (factors c)).filter fun t => t.2.1 ≠ [] ∧ (∀ l ∈ t.2.1, inBlock lo hi l) ∧
    (∀ l ∈ t.1.toList, ¬inBlock lo hi l) ∧ (t.2.1.length = m ∨ ∀ l ∈ t.2.2.toList, ¬inBlock lo hi l)).map (·.2.1)

/-- The start of a syllable is recognized by the letters just before and after it. -/
theorem exists_syllable_iff (hm : 0 < m) : (∃ s, IsSyllable lo hi x s ∧ s.toWord.take m = v) ↔
    v.length ≤ m ∧ v ≠ [] ∧ (∀ l ∈ v, inBlock lo hi l) ∧ ∃ p q, x.toWord = p ++ v ++ q ∧
      (∀ l ∈ p.getLast?, ¬inBlock lo hi l) ∧ (v.length = m ∨ ∀ l ∈ q.head?, ¬inBlock lo hi l) := by
  constructor
  · rintro ⟨s, h, rfl⟩
    obtain ⟨ne, mem, p, q, eq, hp, hq⟩ := isSyllable_iff.1 h
    refine ⟨List.length_take_le .., by simp [hm.ne', ne], fun l hl => ?_, p, s.toWord.drop m ++ q, ?_, hp, ?_⟩
    · simpa [inBlock] using mem_Fr_iff.1 mem l (List.mem_of_mem_take hl)
    · rw [eq, ← List.append_assoc, List.append_assoc p (List.take ..), List.take_append_drop]
    · exact (le_total m s.toWord.length).imp List.length_take_of_le fun le => by rwa [List.drop_of_length_le le]
  · rintro ⟨le, ne, all, p, q, eq, hp, hq⟩
    have eq' : x.toWord = p ++ (v ++ q.takeWhile (inBlock lo hi)) ++ q.dropWhile (inBlock lo hi) := by simpa using eq
    have word := toWord_mk_of_isReduced (isReduced_append_iff.1 (isReduced_append_iff.1 (eq' ▸ isReduced_toWord)).1).2.1
    refine ⟨_, isSyllable_iff.2 ⟨fun h => ?_, mk_mem_Fr fun l hl => ?_, p, _, word.symm ▸ eq', hp, fun l hl => ?_⟩, ?_⟩
    · simp [h, ne] at word
    · simpa [inBlock] using (List.mem_append.1 hl).elim (all l) List.mem_takeWhile_imp
    · have := List.head?_dropWhile_not (inBlock lo hi) q
      rw [Option.mem_def.1 hl] at this
      simpa using this
    · rw [word]
      rcases hq with hq | hq
      · exact List.take_left' hq
      · rw [show q.takeWhile (inBlock lo hi) = [] by cases q; rfl; exact List.takeWhile_cons_of_neg (hq _ rfl),
          List.append_nil, List.take_of_length_le le]

theorem mem_syllableStarts (hm : 0 < m) (simple : Simple (loop c)) (nontrivial : loop c ≠ 1) :
    v ∈ syllableStarts m lo hi c ↔
      ∃ x, (x = loop c ∨ x = (loop c)⁻¹) ∧ ∃ s, IsSyllable lo hi x s ∧ s.toWord.take m = v := by
  simp only [exists_syllable_iff hm, syllableStarts, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq, Option.mem_toList]
  constructor
  · rintro ⟨⟨a, v, b⟩, ⟨⟨k, lt, mem⟩, ne, all, ha, hb⟩, rfl⟩
    obtain ⟨rfl, p, q, eq | eq, rfl, rfl⟩ := (mem_factors simple nontrivial).1 mem
    · exact ⟨_, .inl rfl, Nat.le_of_lt_succ lt, ne, all, p, q, eq, ha, hb⟩
    · exact ⟨_, .inr rfl, Nat.le_of_lt_succ lt, ne, all, p, q, eq, ha, hb⟩
  · rintro ⟨x, hx, le, ne, all, p, q, eq, ha, hb⟩
    exact ⟨(p.getLast?, v, q.head?), ⟨⟨_, Nat.lt_succ_of_le le, (mem_factors simple nontrivial).2
      ⟨rfl, p, q, hx.imp (fun e => by rwa [← e]) fun e => by rwa [← e], rfl, rfl⟩⟩,
      ne, all, ha, hb⟩, rfl⟩

/-- The block and the first `n + 1` letters of each loose syllable. -/
def looseStarts (n : ℕ) (T : Frame) (L : List LoopCode) : List ((ℕ × ℕ) × Word) :=
  (sorted (blocks T.2)).flatMap fun b => L.flatMap fun c =>
    ((syllableStarts (n + 1) b.1 b.2 (c.moved (invRev T.1))).filter
      fun v => v ≠ aroundWord b.1 b.2 ∧ v ≠ invRev (aroundWord b.1 b.2)).map fun v => (b, v)

theorem take_eq_toWord_iff (h : x.toWord.length < m) : s.toWord.take m = x.toWord ↔ s = x := by
  refine ⟨fun eq => toWord_injective ?_, fun eq => by rw [eq, List.take_of_length_le h.le]⟩
  rw [← eq, List.length_take] at h
  rwa [List.take_of_length_le (by omega)] at eq

theorem mem_looseStarts (hT : ∀ c ∈ T.2, c ≤ n) (hL : ∀ c ∈ L, IsLoop n (loop c)) :
    ((lo, hi), v) ∈ looseStarts n T L ↔ ∃ s, Loose T (loopsOf L) lo hi s ∧ s.toWord.take (n + 1) = v := by
  have round (block : IsBlock T.2 lo hi) (s : F) : (s.toWord.take (n + 1) = aroundWord lo hi ↔ s = around lo hi) ∧
      (s.toWord.take (n + 1) = invRev (aroundWord lo hi) ↔ s = (around lo hi)⁻¹) := by
    have := hT _ block.hi_mem
    rw [← toWord_around, ← toWord_inv]
    exact ⟨take_eq_toWord_iff (by simp; omega), take_eq_toWord_iff (by simp [toWord_inv]; omega)⟩
  have starts {c} (hc : c ∈ L) {v} := mem_syllableStarts (lo := lo) (hi := hi) (v := v) (c := c.moved (invRev T.1))
    n.succ_pos (by simpa using (hL c hc).simple)
    (by rw [loop_moved, braid_invRev, Ne, inv_smul_eq_iff, smul_one]; exact (hL c hc).ne_one)
  simp only [loop_moved, braid_invRev, ← smul_inv'] at starts
  simp only [looseStarts, List.mem_flatMap, mem_sorted, mem_blocks, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨b, block, c, hc, v, ⟨mem, h₁, h₂⟩, rfl, rfl⟩
    obtain ⟨x, hx, s, syllable, rfl⟩ := (starts hc).1 mem
    refine ⟨s, ⟨block, mt (round block s).1.2 h₁, mt (round block s).2.2 h₂, ?_⟩, rfl⟩
    rcases hx with rfl | rfl
    exacts [⟨_, .inl ⟨c, hc, rfl⟩, syllable⟩, ⟨_, .inr ⟨c, hc, (inv_inv _).symm⟩, syllable⟩]
  · rintro ⟨s, ⟨block, h₁, h₂, x, hx, syllable⟩, rfl⟩
    obtain ⟨c, hc, eq⟩ : ∃ c ∈ L, x = loop c ∨ x = (loop c)⁻¹ := by
      rcases hx with ⟨c, hc, eq⟩ | ⟨c, hc, eq⟩ <;> exact ⟨c, hc, by simp [eq]⟩
    exact ⟨(lo, hi), block, c, hc, _, ⟨(starts hc).2 ⟨_, eq.imp (congrArg _) (congrArg _), s, syllable, rfl⟩,
      mt (round block s).1.1 h₁, mt (round block s).2.1 h₂⟩, rfl, rfl⟩

/-- The block and the first `n + 1` letters of the least loose syllable. -/
def leastStart (n : ℕ) (T : Frame) (L : List LoopCode) : Option ((ℕ × ℕ) × Word) :=
  (looseStarts n T L).find? fun t => (looseStarts n T L).all fun t' => !wordLT t'.2 t.2

@[polytime] theorem polyTime_syllableStarts :
    PolyTime fun p : ℕ × ℕ × ℕ × LoopCode => syllableStarts p.1 p.2.1 p.2.2.1 p.2.2.2 := by polytime

@[polytime] theorem polyTime_looseStarts :
    PolyTime fun p : ℕ × Frame × List LoopCode => looseStarts p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_leastStart : PolyTime fun p : ℕ × Frame × List LoopCode => leastStart p.1 p.2.1 p.2.2 := by
  polytime

theorem Tight.leastStart_eq (h : Tight T (loopsOf L)) (hT : ∀ c ∈ T.2, c ≤ n) (hL : ∀ c ∈ L, IsLoop n (loop c)) :
    leastStart n T L = none :=
  List.find?_eq_none.2 fun ((_, _), _) mem => let ⟨_, loose, _⟩ := (mem_looseStarts hT hL).1 mem; (h _ _ _ loose).elim

/-- Cutting words short preserves their order, so the least start is the start of the least syllable. -/
theorem LeastLoose.leastStart_eq (h : LeastLoose T (loopsOf L) lo hi s) (hT : ∀ c ∈ T.2, c ≤ n)
    (hL : ∀ c ∈ L, IsLoop n (loop c)) : leastStart n T L = some ((lo, hi), s.toWord.take (n + 1)) := by
  have mem := (mem_looseStarts hT hL).2 ⟨s, h.toLoose, rfl⟩
  rcases found : leastStart n T L with _ | ⟨⟨lo', hi'⟩, v⟩
  · refine (List.find?_eq_none.1 found _ mem (List.all_eq_true.2 fun ((_, _), _) mem' => ?_)).elim
    obtain ⟨s', loose, rfl⟩ := (mem_looseStarts hT hL).1 mem'
    simpa [wordLT] using monotone_take (n + 1) (h.le _ _ _ loose)
  · obtain ⟨s', loose, rfl⟩ := (mem_looseStarts hT hL).1 (List.mem_of_find?_eq_some found)
    have least := List.find?_some found
    have eq := congrArg toWord (le_antisymm (monotone_take (n + 1) (h.le _ _ _ loose))
      (by simpa [wordLT] using List.all_eq_true.1 least _ mem))
    simp only [toWord_mk_take] at eq
    obtain ⟨rfl, rfl⟩ := h.block_eq loose (by rw [dir, ← headSide_take_succ _ n, eq, headSide_take_succ, dir])
    rw [eq]

end BraidConjugacy
