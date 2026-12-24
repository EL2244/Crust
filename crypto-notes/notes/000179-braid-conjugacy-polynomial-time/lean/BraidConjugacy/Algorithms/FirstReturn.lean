import BraidConjugacy.Algorithms.Normalise
import BraidConjugacy.Algorithms.Syllables
import BraidConjugacy.Circle.Returns
import BraidConjugacy.Loops.Surface

/-!
# Finding the first crossing of two long loops

Change coordinates so that `s` is round. The loop `r` then crosses `s` whenever it passes from the pegs inside `s` to
the pegs outside or back, so the first crossing comes at the end of its first or second syllable. Relax these two
syllables. Now the first crossing is a short word, and can be found by trying all short prefixes of `r`.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n k lo hi : ℕ} {c r s : LoopCode} {a h m x y : F}

/-! ## Making the first crossing short -/

/-- A braid on the block that straightens the syllable after the first `skip` letters of a loop. -/
def shorten (n lo hi skip : ℕ) (c : LoopCode) : Word :=
  let read (γ : Word) := ((initial (c.moved (invRev γ)) (skip + (n + 1))).drop skip).takeWhile (inBlock lo hi)
  if read [] = [] then [] else (relax lo hi (moveBound n (3 * c.size + 1)) read).1

@[polytime] theorem polyTime_shorten :
    PolyTime fun p : ℕ × ℕ × ℕ × ℕ × LoopCode => shorten p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  PTime.polyTime <| .ite (by polytime) (by polytime)
    (polyTime_relax (by polytime) (by polytime) (by polytime) (by polytime)).ptime.fst

theorem shorten_spec (simple : Simple (loop c)) (eq : loop c = a * y) (ha : a ∈ Fr 0 lo) (hy : Outside 0 lo y)
    (le : lo ≤ hi) (hn : hi ≤ n) : OnStrands lo hi (shorten n lo hi a.norm c) ∧
      (leading lo hi ((braid (shorten n lo hi a.norm c))⁻¹ • y)).norm ≤ n := by
  have keeps {γ : Word} (hγ : OnStrands lo hi γ) : KeepsBlock lo hi (braid γ)⁻¹ :=
    KeepsBlock.inv ⟨le, smul_around_of_outside hγ.mem (.inl le_rfl), smul_around_of_outside hγ.mem (.inr le_rfl)⟩
  have reads : Reads lo hi (n + 1)
      (fun γ => ((initial (c.moved (invRev γ)) (a.norm + (n + 1))).drop a.norm).takeWhile (inBlock lo hi))
      (leading lo hi y) := by
    intro γ hγ
    dsimp only
    rw [initial_eq (by simpa using simple), loop_moved, braid_invRev, eq, smul_mul',
      smul_eq_self_of_disjoint (inv_mem hγ.mem) ha (.inl le_rfl),
      (hy.smul ⟨Nat.zero_le _, by simp, (keeps hγ).2.1⟩).toWord_mul ha, ← List.take_drop, FreeGroup.norm,
      List.drop_left, ← leading_smul (keeps hγ), toWord_leading, List.take_takeWhile]
  have empty := congrArg (· = []) (reads [] onStrands_nil)
  simp only [braid_nil, inv_one, one_smul, List.take_eq_nil_iff, n.add_one_ne_zero, false_or,
    toWord_eq_nil_iff] at empty
  simp only [shorten, empty]
  split
  next trivial => simp [trivial]
  next ne =>
    have syllable : IsSyllable lo hi (loop c) (leading lo hi y) := ⟨ne, leading_mem, a⁻¹, _,
      .inl (by have := dir_of_mem_Fr (inv_mem ha); omega), outside_rest (x := y), by simp [eq]⟩
    have h := straightens_relax reads (Nat.lt_succ_of_le hn) hn (syllable.simple simple) leading_mem ne
      (syllable.small (H := c.size) (small_loop c))
    refine ⟨h.onStrands, ?_⟩
    rw [leading_smul (keeps h.onStrands), inv_smul_eq_iff.2 h.loop_eq.symm]
    exact norm_mk_le.trans (by have := h.isStandard.mk_eq.2.1; omega)

/-- A braid that keeps the round loop around the first `k` pegs, and straightens the first two syllables of `c`. -/
def shortenTwo (n k : ℕ) (c : LoopCode) : Word :=
  let c' := c.moved (invRev (shorten n 0 k 0 c))
  shorten n 0 k 0 c ++ shorten n k n ((initial c' n).takeWhile (inBlock 0 k)).length c'

/-- A loop crosses a round loop where it changes from a peg inside to a peg outside, or back. -/
theorem mem_crossings_around : h ∈ crossings x (around 0 k)⁻¹ ↔
    h ≠ 1 ∧ h ≠ x ∧ h ≠ around 0 k ∧ h⁻¹ * x ≠ (around 0 k)⁻¹ ∧ (dir h⁻¹ ≤ 2 * k ↔ ¬dir (h⁻¹ * x) ≤ 2 * k) := by
  rw [← inv_mem_crossings, mem_crossings, dir_le_iff, dir_le_iff, ← inv_ne_one (a := h), Ne.eq_1 h x,
    ← inv_mul_eq_one (a := h) (b := x), Ne.eq_1 h, ← inv_inj (a := h)]
  have := one_le_loop h⁻¹
  have := one_le_loop (h⁻¹ * x)
  generalize h⁻¹ * x = b at *
  generalize h⁻¹ = a, (around 0 k)⁻¹ = p at *
  grind

/-- A crossing whose loop is apart from the round loop comes soon after the first change of sides. -/
theorem norm_le_of_apart (cross : h ∈ crossings x (around 0 k)⁻¹) (apart : Apart h (around 0 k)⁻¹)
    (change : m = x ∨ m ≠ 1 ∧ m ≠ around 0 k ∧ (dir m⁻¹ ≤ 2 * k ↔ ¬dir (m⁻¹ * x) ≤ 2 * k)) :
    h.toWord <+: x.toWord ∧ h.norm ≤ m.norm + k := by
  have parts {m : F} (hm : dir m⁻¹ ≤ 2 * k ↔ ¬dir (m⁻¹ * x) ≤ 2 * k) : x.toWord = m.toWord ++ (m⁻¹ * x).toWord := by
    rw [← toWord_mul_of_dir fun eq => by omega, mul_inv_cancel_left]
  have hx := parts (mem_crossings_around.1 cross).2.2.2.2
  refine ⟨⟨_, hx.symm⟩, ?_⟩
  rcases change with rfl | ⟨ne, ne', change⟩
  · exact (List.IsPrefix.length_le ⟨_, hx.symm⟩).trans (Nat.le_add_right ..)
  by_contra long
  obtain ⟨t, ht⟩ : m.toWord <+: h.toWord :=
    List.prefix_of_prefix_length_le ⟨_, (parts change).symm⟩ ⟨_, hx.symm⟩ (by unfold FreeGroup.norm at long; omega)
  have rest := (toWord_of_eq_append ht.symm).2
  rw [mk_toWord] at rest
  have len : k < t.length := by simpa [FreeGroup.norm, ← ht] using long
  have same : dir (m⁻¹ * x) = dir (m⁻¹ * h) := by
    rw [parts change, ← ht, List.append_assoc] at hx
    rw [dir, List.append_cancel_left hx, headSide_append (List.ne_nil_of_length_pos (by omega)), dir, rest]
  refine apart m (mem_crossings_around.2 ⟨ne, fun eq => long (eq ▸ Nat.le_add_right ..), ne',
    fun eq => ?_, same ▸ change⟩)
  simp [← rest, eq, toWord_inv] at len

/-- Once two syllables are straight, such a crossing lies within the first `3 n` letters. -/
theorem shortenTwo_spec (isLoop : IsLoop n (loop c)) (hk : k ≤ n) : braid (shortenTwo n k c) • around 0 k = around 0 k ∧
    ∀ h ∈ crossings ((braid (shortenTwo n k c))⁻¹ • loop c) (around 0 k)⁻¹, Apart h (around 0 k)⁻¹ →
      h.toWord <+: ((braid (shortenTwo n k c))⁻¹ • loop c).toWord ∧ h.norm ≤ 3 * n := by
  -- Straighten the first syllable `a`, which lies inside the round loop and may be empty.
  obtain ⟨on₁, short₁⟩ := shorten_spec (n := n) (lo := 0) isLoop.simple (one_mul _).symm (one_mem _)
    (by unfold Outside; omega) (Nat.zero_le k) hk
  rw [FreeGroup.norm_one] at on₁ short₁
  simp only [shortenTwo]
  generalize shorten n 0 k 0 c = γ₁ at on₁ short₁
  have loop₁ := isLoop.smul (inv_mem (on₁.mono le_rfl hk).mem)
  have simple₁ : Simple (loop (c.moved (invRev γ₁))) := by simpa using isLoop.simple
  rw [initial_eq simple₁, loop_moved, braid_invRev, ← List.take_takeWhile, ← toWord_leading,
    List.take_of_length_le short₁, ← FreeGroup.norm]
  obtain ⟨y, hy, eq⟩ : ∃ y, Outside 0 k y ∧ (braid γ₁)⁻¹ • loop c = leading 0 k ((braid γ₁)⁻¹ • loop c) * y :=
    ⟨_, outside_rest, (mul_inv_cancel_left ..).symm⟩
  have ha := leading_mem (lo := 0) (hi := k) (x := (braid γ₁)⁻¹ • loop c)
  generalize leading 0 k ((braid γ₁)⁻¹ • loop c) = a at ha eq short₁
  -- Straighten the second syllable `b`, which lies outside. This does not disturb `a`.
  obtain ⟨on₂, short₂⟩ := shorten_spec simple₁ (by rw [loop_moved, braid_invRev, eq]) ha hy hk le_rfl
  generalize shorten n k n a.norm (c.moved (invRev γ₁)) = γ₂ at on₂ short₂
  refine ⟨by rw [braid_append, mul_smul, smul_around_of_outside on₂.mem (.inl le_rfl),
    smul_around on₁.mem le_rfl le_rfl], ?_⟩
  have mem := (loop₁.smul (inv_mem (on₂.mono (Nat.zero_le _) le_rfl).mem)).mem
  have hy := hy.smul ⟨Nat.zero_le _, by simp, smul_around_of_outside (inv_mem on₂.mem) (.inl le_rfl)⟩
  rw [braid_append, mul_inv_rev, mul_smul]
  rw [eq, smul_mul', smul_eq_self_of_disjoint (inv_mem on₂.mem) ha (.inl le_rfl)] at mem ⊢
  generalize (braid γ₂)⁻¹ • y = z at mem hy short₂
  obtain ⟨b, q, hb, hq, short, rfl⟩ : ∃ b q, b ∈ Fr k n ∧ Outside k n q ∧ b.norm ≤ n ∧ z = b * q :=
    ⟨_, _, leading_mem, outside_rest, short₂, (mul_inv_cancel_left (leading k n z) z).symm⟩
  have range := dir_of_mem_Fr (x := q) (by
    simpa using mul_mem (inv_mem (Fr_mono (Nat.zero_le _) le_rfl hb)) (mul_mem (inv_mem (Fr_mono le_rfl hk ha)) mem))
  intro h cross apart
  -- The loop is now `a * b * q`. It changes sides after `a`, unless `a` is empty, round or everything; and then it
  -- changes sides or ends after `a * b`.
  by_cases plain : a ≠ 1 ∧ a ≠ around 0 k ∧ b * q ≠ 1
  · refine (norm_le_of_apart cross apart (.inr ⟨plain.1, plain.2.1, ?_⟩)).imp_right fun _ => by omega
    have := dir_of_mem_Fr (inv_mem ha)
    have := mt dir_eq_zero.1 plain.2.2
    rw [inv_mul_cancel_left]
    unfold Outside at hy
    omega
  refine (norm_le_of_apart (m := a * b) cross apart ?_).imp_right fun _ => by have := FreeGroup.norm_mul_le a b; omega
  by_cases last : q = 1
  · exact .inl (by rw [last, mul_one])
  have pos := mt dir_eq_zero.1 last
  have ne : b ≠ 1 := by rintro rfl; rw [one_mul] at hy; unfold Outside at hy hq; omega
  have back := Outside.not_mul (q := a⁻¹) (.inl (by have := dir_of_mem_Fr (inv_mem ha); omega))
    (inv_mem hb) (inv_ne_one.2 ne)
  rw [← mul_inv_rev] at back
  refine .inr ⟨fun eq => back (by rw [eq]; exact outside_one), fun eq => back (.inl (dir_le_iff.2 (by rw [eq]))), ?_⟩
  rw [← mul_assoc a, inv_mul_cancel_left]
  unfold Outside at back hq
  omega

/-! ## Trying the short prefixes -/

/-- Whether `1 < u < c < v`, for a coded loop `c` and two short loops `u` and `v`. -/
def passesBetween (c : LoopCode) (u v : Word) : Bool := wordLT [] u && !loopBefore c u && !loopIs c u && loopBefore c v

theorem passesBetween_iff {u v : Word} (simple : Simple (loop c)) :
    passesBetween c u v ↔ 1 < (mk u : F) ∧ mk u < loop c ∧ loop c < mk v := by
  simp only [passesBetween, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, loopBefore_iff simple,
    loopIs_iff simple, wordLT, decide_eq_true_eq, ← one_eq_mk]
  exact ⟨fun h => ⟨h.1.1.1, lt_of_le_of_ne (not_lt.1 h.1.1.2) (Ne.symm h.1.2), h.2⟩,
    fun h => ⟨⟨⟨h.1, h.2.1.asymm⟩, h.2.1.ne'⟩, h.2.2⟩⟩

/-- The crossings of a coded loop with the short loop `v` that occur within its first `3 n` letters. -/
def earlyCrossings (n : ℕ) (c : LoopCode) (v : Word) : List Word :=
  ((List.range (3 * n + 1)).flatMap fun j => [initial c j, initial c j ++ invRev v]).filter
    fun u => passesBetween c u (u ++ v) || passesBetween c (u ++ v) u

/-- Whether `a ≤ c ≤ b` and `a ≤ d ≤ b`. -/
def spans (a b c d : Word) : Bool := !wordLT c a && !wordLT b c && !wordLT d a && !wordLT b d

/-- The early crossing whose chord encloses those of the others. -/
def earliest (n : ℕ) (c : LoopCode) (v : Word) : Option Word :=
  (earlyCrossings n c v).find? fun u =>
    (earlyCrossings n c v).all fun w => spans u (u ++ v) w (w ++ v) || spans (u ++ v) u w (w ++ v)

/-- A change of coordinates that makes `s` round and the first two syllables of `r` short. -/
def viewpoint (n : ℕ) (r s : LoopCode) : Word :=
  let d := normalise n s
  d.1 ++ shortenTwo n d.2.length (r.moved (invRev d.1))

/-- The first crossing of `r` with `s`. -/
def firstReturn (n : ℕ) (r s : LoopCode) : Option LoopCode :=
  (earliest n (r.moved (invRev (viewpoint n r s))) (normalise n s).2).map fun u => (viewpoint n r s, u)

@[polytime] theorem polyTime_shortenTwo : PolyTime fun p : ℕ × ℕ × LoopCode => shortenTwo p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_passesBetween :
    PolyTime fun p : LoopCode × Word × Word => passesBetween p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_earlyCrossings :
    PolyTime fun p : ℕ × LoopCode × Word => earlyCrossings p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_earliest : PolyTime fun p : ℕ × LoopCode × Word => earliest p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_viewpoint :
    PolyTime fun p : ℕ × LoopCode × LoopCode => viewpoint p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_firstReturn :
    PolyTime fun p : ℕ × LoopCode × LoopCode => firstReturn p.1 p.2.1 p.2.2 := by polytime

theorem mem_earlyCrossings {u v : Word} (simple : Simple (loop c)) : u ∈ earlyCrossings n c v ↔
    (∃ j ≤ 3 * n, u = (loop c).toWord.take j ∨ u = (loop c).toWord.take j ++ invRev v) ∧
      mk u ∈ crossings (loop c) (mk v) := by
  simp only [earlyCrossings, List.mem_filter, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, List.mem_cons,
    List.not_mem_nil, or_false, initial_eq simple, Bool.or_eq_true, passesBetween_iff simple, mem_crossings, mul_mk]

theorem earliest_spec {u v : Word} (simple : Simple (loop c)) (mem : u ∈ earlyCrossings n c v)
    (first : IsFirst (loop c) (mk v) (mk u)) : ∃ w, earliest n c v = some w ∧ (mk w : F) = mk u := by
  have test (u w : Word) :
      (spans u (u ++ v) w (w ++ v) || spans (u ++ v) u w (w ++ v)) ↔ Before (mk v : F) (mk u) (mk w) := by
    simp [spans, wordLT, Before, encloses_iff, mul_mk, and_assoc]
  rcases found : earliest n c v with _ | w
  · exact (List.find?_eq_none.1 found u mem <| List.all_eq_true.2 fun w hw =>
      (test u w).2 (first.encloses _ ((mem_earlyCrossings simple).1 hw).2)).elim
  · have cross := ((mem_earlyCrossings simple).1 (List.mem_of_find?_eq_some found)).2
    have outer := List.find?_some found
    exact ⟨w, rfl, Before.antisymm cross ((test w u).1 (List.all_eq_true.1 outer u mem)) (first.encloses _ cross)⟩

theorem IsFirst.inv_smul (β : Braid) (h : IsFirst x y a) : IsFirst (β⁻¹ • x) (β⁻¹ • y) (β⁻¹ • a) := by
  refine ⟨(Braid.smul_mem_crossings _).2 h.mem, fun v hv => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v', β⁻¹ • v' = v := ⟨_, inv_smul_smul ..⟩
  simpa only [encloses_iff, ← smul_mul', Braid.smul_le_smul] using h.encloses v ((Braid.smul_mem_crossings _).1 hv)

/-- Undoing the braid `w` turns `s` into the short loop `v`, and makes the first crossing of `r` with it early. -/
structure Exposes (n : ℕ) (r s : LoopCode) (w v : Word) : Prop where
  smul_eq : braid w • FreeGroup.mk v = loop s
  early (x : F) : IsFirst (loop (r.moved (invRev w))) (FreeGroup.mk v) x →
    ∃ u ∈ earlyCrossings n (r.moved (invRev w)) v, FreeGroup.mk u = x

theorem exposes_viewpoint (hr : IsLoop n (loop r)) (hs : IsLoop n (loop s)) :
    Exposes n r s (viewpoint n r s) (normalise n s).2 := by
  obtain ⟨value, on, standard, -⟩ := straightens_normalise hs
  simp only [viewpoint]
  generalize normalise n s = d at value on standard
  obtain ⟨-, le, round⟩ := standard.mk_eq
  rw [Nat.zero_add] at le round
  obtain ⟨fixed, short⟩ := shortenTwo_spec (c := r.moved (invRev d.1)) (by simpa using hr.smul (inv_mem on.mem)) le
  generalize shortenTwo n d.2.length (r.moved (invRev d.1)) = γ at fixed short
  refine ⟨?_, fun x first => ?_⟩
  · rw [← value, loop, braid_append, mul_smul]
    rcases round with eq | eq <;> simp only [eq, smul_inv', fixed]
  have simple : Simple (loop (r.moved (invRev (d.1 ++ γ)))) := loop_moved _ r ▸ (Braid.simple_smul _).2 hr.simple
  rw [loop_moved, braid_invRev, ← mul_smul, ← mul_inv_rev, ← braid_append, ← braid_invRev, ← loop_moved] at short
  generalize r.moved (invRev (d.1 ++ γ)) = c at short first simple
  -- The loop of a first crossing is apart from the round loop, so it is a short prefix.
  have early {h : F} (first : IsFirst (loop c) (around 0 d.2.length)⁻¹ h) :
      ∃ j ≤ 3 * n, mk ((loop c).toWord.take j) = h := by
    obtain ⟨pre, le⟩ := short h first.mem (first.apart (simple_around _ _).inv)
    exact ⟨_, le, by rw [FreeGroup.norm, ← List.prefix_iff_eq_take.1 pre, mk_toWord]⟩
  obtain ⟨u, form, rfl⟩ :
      ∃ u, (∃ j ≤ 3 * n, u = (loop c).toWord.take j ∨ u = (loop c).toWord.take j ++ invRev d.2) ∧ mk u = x := by
    rcases round with eq | eq
    · obtain ⟨j, le, hj⟩ := early (h := x * mk d.2) (by rw [← eq]; exact first.inv)
      exact ⟨_, ⟨j, le, .inr rfl⟩, by rw [← mul_mk, hj, ← inv_mk, mul_inv_cancel_right]⟩
    · obtain ⟨j, le, hj⟩ := early (h := x) (by rwa [← eq])
      exact ⟨_, ⟨j, le, .inl rfl⟩, hj⟩
  exact ⟨u, (mem_earlyCrossings simple).2 ⟨form, first.mem⟩, rfl⟩

/-- **The algorithm finds the first crossing.** -/
theorem IsFirst.firstReturn_eq (first : IsFirst (loop r) (loop s) x) (hr : IsLoop n (loop r)) (hs : IsLoop n (loop s)) :
    ∃ c, firstReturn n r s = some c ∧ loop c = x := by
  have exposes := exposes_viewpoint hr hs
  unfold firstReturn
  generalize viewpoint n r s = w, (normalise n s).2 = v at exposes
  have first := first.inv_smul (braid w)
  rw [← exposes.smul_eq, inv_smul_smul, ← braid_invRev, ← loop_moved] at first
  obtain ⟨u, mem, eq⟩ := exposes.early _ first
  obtain ⟨u', found, same⟩ := earliest_spec (by simpa using hr.simple) mem (by rwa [eq])
  exact ⟨(w, u'), by rw [found, Option.map_some], by simp only [loop, same, eq, braid_invRev, smul_inv_smul]⟩

/-- It finds nothing else. -/
theorem isFirst_of_firstReturn (found : firstReturn n r s = some c) (hr : IsLoop n (loop r)) (hs : IsLoop n (loop s)) :
    IsFirst (loop r) (loop s) (loop c) := by
  obtain ⟨u, cross⟩ : ∃ u, u ∈ crossings (loop r) (loop s) := by
    have value := (exposes_viewpoint hr hs).smul_eq
    unfold firstReturn at found
    generalize viewpoint n r s = w, (normalise n s).2 = v at value found
    obtain ⟨u, found, -⟩ := Option.map_eq_some_iff.1 found
    have cross := (braid w).smul_mem_crossings.2
      ((mem_earlyCrossings (by simpa using hr.simple)).1 (List.mem_of_find?_eq_some found)).2
    rw [value, loop_moved, braid_invRev, smul_inv_smul] at cross
    exact ⟨_, cross⟩
  obtain ⟨u, first⟩ := exists_isFirst hs.simple cross
  obtain ⟨c', found', rfl⟩ := first.firstReturn_eq hr hs
  rwa [Option.some.inj (found.symm.trans found')]

end BraidConjugacy
