import BraidConjugacy.Loops.Basic
import BraidConjugacy.Braids.Intervals

/-!
# Chords and geodesics

A chord from `a` to `b` runs along the geodesic from `a` to `b` in the Cayley tree. Since the tree is drawn in the disc,
the geodesics of crossing chords have a vertex in common. So a loop that is made by cutting and pasting at a crossing is
a prefix of one word followed by an inverted prefix of the other.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The vertex `m` lies on the geodesic from `a` to `b`. -/
def Between (a m b : F) : Prop := dir (m⁻¹ * a) = dir (m⁻¹ * b) → b = m

variable {a b c d m r s u x y : F} {lo hi : ℕ}

theorem between_iff : Between a m b ↔ (dir (m⁻¹ * a) = dir (m⁻¹ * b) → dir (m⁻¹ * b) = 0) := by
  rw [Between, dir_eq_zero, inv_mul_eq_one, eq_comm (a := m)]

theorem Between.symm (h : Between a m b) : Between b m a := by rw [between_iff] at *; omega

theorem between_right (a b : F) : Between a b b := fun _ => rfl

theorem between_left (a b : F) : Between a a b := (between_right b a).symm

theorem between_mul_left (g : F) : Between (g * a) (g * m) (g * b) ↔ Between a m b := by
  simp [between_iff, mul_assoc]

/-- Each side of a triangle lies in the union of the other two. -/
theorem Between.or (h : Between a m c) (b : F) : Between a m b ∨ Between b m c := by
  simp only [between_iff] at *
  omega

theorem Between.toWord_eq (h : Between a m b) : (a⁻¹ * b).toWord = (a⁻¹ * m).toWord ++ (m⁻¹ * b).toWord := by
  rw [← toWord_mul_of_dir fun e => by rw [h (by simpa using e), inv_mul_cancel], mul_assoc, mul_inv_cancel_left]

theorem Between.norm_eq (h : Between a m b) : (a⁻¹ * b).norm = (a⁻¹ * m).norm + (m⁻¹ * b).norm :=
  (congrArg List.length h.toWord_eq).trans List.length_append

theorem Between.dir_eq (h : Between m a c) (ne : m ≠ a) : dir (m⁻¹ * c) = dir (m⁻¹ * a) := by
  rw [dir, h.toWord_eq, headSide_append (by rwa [Ne, toWord_eq_nil_iff, inv_mul_eq_one]), dir]

theorem Between.dir_beyond (h : Between c a b) (hm : Between a m b) (ne : m ≠ a) : dir (m⁻¹ * c) = dir (m⁻¹ * a) := by
  refine Between.dir_eq (between_iff.2 ?_) ne
  rw [← hm.dir_eq ne.symm]
  exact between_iff.1 h.symm

theorem Between.trans_right (h : Between c a b) (hm : Between a m b) : Between c m b := by
  by_cases ne : m = a
  · rwa [ne]
  · rwa [Between, h.dir_beyond hm ne]

theorem between_of_prefix {p : Word} (h : p <+: x.toWord) : Between 1 (mk p) x := by
  obtain ⟨q, h⟩ := h
  obtain ⟨hp, hq⟩ := toWord_of_eq_append h.symm
  rw [between_iff, mul_one, dir, dir, toWord_inv, hp, hq, headSide_eq_zero]
  exact (isReduced_append_iff.1 (h ▸ isReduced_toWord)).2.2

theorem between_one_iff : Between 1 m x ↔ m.toWord <+: x.toWord :=
  ⟨fun h => ⟨_, by simpa using h.toWord_eq.symm⟩, fun h => by simpa only [mk_toWord] using between_of_prefix h⟩

theorem dir_mul_of_not_between (h : ¬Between 1 m⁻¹ y) : dir (m * y) = dir m :=
  not_not.1 fun ne => h fun e => (ne (by simpa using e.symm)).elim

/-- Two words have a longest common prefix. -/
theorem exists_common_prefix (u v : Word) :
    ∃ p u' v', u = p ++ u' ∧ v = p ++ v' ∧ (headSide u' = headSide v' → v' = []) := by
  induction v generalizing u with
  | nil => exact ⟨[], u, [], rfl, rfl, fun _ => rfl⟩
  | cons l v ih =>
    by_cases h : headSide u = side l
    · obtain ⟨u, rfl⟩ := headSide_eq_side.1 h
      obtain ⟨p, u', v', rfl, rfl, h⟩ := ih u
      exact ⟨l :: p, u', v', rfl, rfl, h⟩
    · exact ⟨[], u, _, rfl, rfl, fun e => (h e).elim⟩

/-- The three sides of a triangle in a tree have a vertex in common. -/
theorem exists_median (a b c : F) : ∃ m, Between a m b ∧ Between a m c ∧ Between b m c := by
  obtain ⟨p, u, v, hu, hv, h⟩ := exists_common_prefix (a⁻¹ * b).toWord (a⁻¹ * c).toWord
  refine ⟨a * mk p, ?_, ?_, ?_⟩ <;> rw [← between_mul_left a⁻¹, inv_mul_cancel_left]
  · simpa using between_of_prefix ⟨u, hu.symm⟩
  · simpa using between_of_prefix ⟨v, hv.symm⟩
  · rwa [between_iff, dir, dir, (toWord_of_eq_append hu).2, (toWord_of_eq_append hv).2, headSide_eq_zero]

/-- The circular order of three points can be read off at their median. -/
theorem cyc_dir_of_median (ab : Between a m b) (ac : Between a m c) (bc : Between b m c) (h : Cyc a b c) :
    Cyc (dir (m⁻¹ * a)) (dir (m⁻¹ * b)) (dir (m⁻¹ * c)) :=
  have step {x y : F} (xy : Between x m y) (h : m⁻¹ * x < m⁻¹ * y) : dir (m⁻¹ * x) < dir (m⁻¹ * y) :=
    (dir_mono h.le).lt_of_ne fun e => (one_le_loop _).not_gt (by simpa [xy e] using h)
  Or.imp (.imp (step ab) (step bc)) (.imp (.imp (step bc) (step ac.symm)) (.imp (step ac.symm) (step ab)))
    (cyc_mul_left m⁻¹ h)

/-- A chord does not separate two points that lie in a direction which it does not enter. -/
theorem not_cross_of_dir (h : dir c = dir d) (ha : dir a ≠ dir c) (hb : dir b ≠ dir c) : ¬Cross a b c d := by
  have same {x : F} (hx : dir x ≠ dir c) : x < c ∧ x < d ∨ c < x ∧ d < x :=
    (lt_or_gt_of_ne hx).imp (fun e => ⟨lt_of_dir_lt e, lt_of_dir_lt (h ▸ e)⟩)
      fun e => ⟨lt_of_dir_lt e, lt_of_dir_lt (h ▸ e)⟩
  rcases same ha with ⟨ac, ad⟩ | ⟨ac, ad⟩ <;> rcases same hb with ⟨bc, bd⟩ | ⟨bc, bd⟩ <;>
    (clear same h ha hb; simp only [Cross, cyc_def]; grind)

/-- **Crossing chords meet in the tree.** -/
theorem Cross.exists_between (h : Cross a b c d) : ∃ m, Between a m b ∧ Between c m d := by
  obtain ⟨m, ab, ac, bc⟩ := exists_median a b c
  rw [between_iff] at ac bc
  refine ⟨m, ab, between_iff.2 fun e => not_not.1 fun ne => ?_⟩
  exact not_cross_of_dir e (by omega) (by omega) (h.mul m⁻¹)

theorem exists_between_of_le (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : ∃ m, Between a m c ∧ Between b m d := by
  rcases ab.eq_or_lt with rfl | ab
  · exact ⟨a, between_left _ _, between_left _ _⟩
  rcases bc.eq_or_lt with rfl | bc
  · exact ⟨b, between_right _ _, between_left _ _⟩
  rcases cd.eq_or_lt with rfl | cd
  · exact ⟨c, between_right _ _, between_right _ _⟩
  exact Cross.exists_between (.inl ⟨.inl ⟨ab, bc⟩, .inl ⟨ab.trans bc, cd⟩⟩)

theorem norm_inv_mul_comm (a b : F) : (a⁻¹ * b).norm = (b⁻¹ * a).norm := by
  rw [← norm_inv_eq, mul_inv_rev, inv_inv]

/-- Ptolemy's inequality: two opposite sides of a quadrilateral are together no longer than the diagonals. -/
theorem Cross.norm_add_le (h : Cross a b c d) :
    (a⁻¹ * c).norm + (b⁻¹ * d).norm ≤ (a⁻¹ * b).norm + (c⁻¹ * d).norm := by
  obtain ⟨m, ab, cd⟩ := h.exists_between
  have via (x y : F) : (x⁻¹ * y).norm ≤ (x⁻¹ * m).norm + (m⁻¹ * y).norm := by
    simpa only [mul_assoc, mul_inv_cancel_left] using FreeGroup.norm_mul_le (x⁻¹ * m) (m⁻¹ * y)
  rw [ab.norm_eq, cd.norm_eq, norm_inv_mul_comm m b, norm_inv_mul_comm c m]
  have := via a c
  have := via b d
  omega

/-- The loop of a crossing follows a prefix of `r` and returns along a prefix of `s`. -/
theorem exists_prefixes_of_mem_crossings (h : u ∈ crossings r s) :
    ∃ p q, p <+: r.toWord ∧ q <+: s.toWord ∧ u = mk p * (mk q)⁻¹ := by
  obtain ⟨m, hr, hs⟩ := Cross.exists_between h
  rw [← between_mul_left u⁻¹, inv_mul_cancel, inv_mul_cancel_left] at hs
  exact ⟨_, _, between_one_iff.1 hr, between_one_iff.1 hs, by simp [mk_toWord]⟩

theorem finite_crossings_loops (r s : F) : (crossings r s).Finite := by
  refine (r.toWord.inits.finite_toSet.image2 (fun p q => mk p * (mk q)⁻¹) s.toWord.inits.finite_toSet).subset fun u h => ?_
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_prefixes_of_mem_crossings h
  exact ⟨p, (List.mem_inits ..).2 hp, q, (List.mem_inits ..).2 hq, rfl⟩

theorem mem_Fr_of_prefix {p : Word} (hx : x ∈ Fr lo hi) (h : p <+: x.toWord) : mk p ∈ Fr lo hi :=
  mk_mem_Fr fun l hl => mem_Fr_iff.1 hx l (h.subset hl)

theorem dir_of_mem_Fr (hx : x ∈ Fr lo hi) : dir x = 0 ∨ 2 * lo < dir x ∧ dir x ≤ 2 * hi := by
  rw [mem_Fr_iff] at hx
  unfold dir
  generalize x.toWord = w at hx
  rcases w with _ | ⟨l, w⟩
  · exact .inl rfl
  · have := hx l (by simp)
    obtain ⟨i, _ | _⟩ := l <;> simp only [headSide_cons, side_true, side_false] at this ⊢ <;> omega

theorem Between.mem_Fr (h : Between 1 m x) (hx : x ∈ Fr lo hi) : m ∈ Fr lo hi := by
  simpa only [mk_toWord] using mem_Fr_of_prefix hx (between_one_iff.1 h)

theorem mem_Fr_of_mem_crossings (hr : r ∈ Fr lo hi) (hs : s ∈ Fr lo hi) (h : u ∈ crossings r s) : u ∈ Fr lo hi := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_prefixes_of_mem_crossings h
  exact mul_mem (mem_Fr_of_prefix hr hp) (inv_mem (mem_Fr_of_prefix hs hq))

end BraidConjugacy
