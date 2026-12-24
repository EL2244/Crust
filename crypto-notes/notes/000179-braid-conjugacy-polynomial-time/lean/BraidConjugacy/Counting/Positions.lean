import BraidConjugacy.Counting.Forks
import BraidConjugacy.Counting.NorthWest

/-!
# Positions in the word of a loop

The position `t` is the vertex that the loop reaches after `t` letters. Moved to the vertex `1`, it is a lift of the
loop with one end behind it and one end ahead.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The first `t` letters of the loop. -/
def upTo (x : F) (t : ℕ) : F := mk (x.toWord.take t)

/-- The start of the loop, seen from the position `t`. -/
def behind (x : F) (t : ℕ) : F := (upTo x t)⁻¹

/-- The end of the loop, seen from the position `t`. -/
def ahead (x : F) (t : ℕ) : F := behind x t * x

/-- The `k` letters that follow the position `t`. -/
def subword (x : F) (t k : ℕ) : Word := (x.toWord.drop t).take k

variable {x : F} {i i' j j' k s t : ℕ}

theorem toWord_upTo (x : F) (t : ℕ) : (upTo x t).toWord = x.toWord.take t := toWord_mk_take x t

theorem toWord_behind (x : F) (t : ℕ) : (behind x t).toWord = invRev (x.toWord.take t) := by
  rw [behind, toWord_inv, toWord_upTo]

theorem toWord_ahead (x : F) (t : ℕ) : (ahead x t).toWord = x.toWord.drop t :=
  (toWord_of_eq_append (List.take_append_drop t _).symm).2

theorem norm_behind (h : t ≤ x.norm) : (behind x t).norm = t := by
  rw [behind, norm_inv_eq, FreeGroup.norm, toWord_upTo, List.length_take_of_le h]

theorem norm_ahead (x : F) (t : ℕ) : (ahead x t).norm = x.norm - t := by
  rw [FreeGroup.norm, toWord_ahead, List.length_drop, FreeGroup.norm]

theorem behind_ne (h : s < t) (ht : t ≤ x.norm) : behind x s ≠ behind x t := fun e =>
  h.ne (by rw [← norm_behind ht, ← e, norm_behind (h.le.trans ht)])

theorem upTo_ne (h : s < t) (ht : t ≤ x.norm) : upTo x s ≠ upTo x t := fun e => behind_ne h ht (inv_inj.2 e)

theorem upTo_mem_Fr {n : ℕ} (hx : x ∈ Fr 0 n) (t : ℕ) : upTo x t ∈ Fr 0 n := mem_Fr_of_prefix hx (List.take_prefix ..)

theorem upTo_between (x : F) (t : ℕ) : Between 1 (upTo x t) x := between_of_prefix (List.take_prefix ..)

theorem isLift_position (x : F) (t : ℕ) : IsLift x (behind x t) (ahead x t) := .inl rfl

theorem dir_behind_ne (ne : x ≠ 1) (t : ℕ) : dir (behind x t) ≠ dir (ahead x t) := fun e =>
  have h := between_of_prefix (List.take_prefix t x.toWord)
  ne ((h (by rwa [mul_one])).trans (h.symm (by rw [mul_one]; exact e.symm)).symm)

theorem between_upTo (x : F) (h : s ≤ t) : Between 1 (upTo x s) (upTo x t) :=
  between_of_prefix (by rw [toWord_upTo]; exact List.take_prefix_take_left h)

theorem Between.exists_upTo {m : F} (h : Between 1 m x) : ∃ t ≤ x.norm, m = upTo x t :=
  have pre := between_one_iff.1 h
  ⟨_, pre.length_le, by rw [upTo, ← List.prefix_iff_eq_take.1 pre, mk_toWord]⟩

/-- A vertex strictly between two positions is a position between them. -/
theorem Between.exists_position {m : F} (mid : Between (upTo x s) m (upTo x t)) (lt : s < t) (le : t ≤ x.norm)
    (hs : upTo x s ≠ m) (ht : m ≠ upTo x t) : ∃ j, s < j ∧ j < t ∧ m = upTo x j := by
  have first := between_upTo x lt.le
  obtain ⟨j, hj, rfl⟩ := ((upTo_between x t).symm.trans_right (first.trans_right mid).symm).symm.exists_upTo
  have norms (j : ℕ) (hj : j ≤ x.norm) : (upTo x j).norm = j := norm_inv_eq.symm.trans (norm_behind hj)
  have h₁ := first.norm_eq
  have h₂ := (first.trans_right mid).norm_eq
  have h₃ := mid.norm_eq
  simp only [inv_one, one_mul, norms j hj, norms t le, norms s (lt.le.trans le)] at h₁ h₂
  rw [Ne, ← inv_mul_eq_one, ← FreeGroup.norm_eq_zero] at hs ht
  exact ⟨j, by omega, by omega, rfl⟩

/-- Seen from one position, a later position lies ahead, and seen from the later one the earlier lies behind. -/
theorem dir_between_positions (lt : s < t) (le : t ≤ x.norm) :
    dir (behind x s * upTo x t) = dir (ahead x s) ∧ dir (behind x s * upTo x t)⁻¹ = dir (behind x t) :=
  have ne := upTo_ne lt le
  have first := between_upTo x lt.le
  ⟨((upTo_between x t).symm.dir_beyond first.symm ne).symm, by simpa [behind] using (first.symm.dir_eq ne.symm).symm⟩

/-! ## Threads that spell the same subword -/

theorem length_subword (h : t + k ≤ x.norm) : (subword x t k).length = k :=
  List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h)

theorem subword_eq_iff : subword x i k = subword x j k ↔ ∀ d < k, x.toWord[i + d]? = x.toWord[j + d]? := by
  simp only [subword, List.ext_getElem?_iff, List.getElem?_take, List.getElem?_drop]
  exact forall_congr' fun d => by split <;> simp [*]

/-- Parts of equal subwords are equal. -/
theorem subword_eq_of_le (h : subword x i k = subword x j k) (d : ℕ) {k' : ℕ} (le : d + k' ≤ k) :
    subword x (i + d) k' = subword x (j + d) k' := by
  rw [subword_eq_iff] at h ⊢
  exact fun e he => by simpa only [add_assoc] using h (d + e) (by omega)

theorem toWord_behind_add (x : F) (t k : ℕ) :
    (behind x (t + k)).toWord = invRev (subword x t k) ++ (behind x t).toWord := by
  simp only [toWord_behind, List.take_add, invRev_append, subword]

theorem dir_ahead_eq (x : F) (t : ℕ) (h : 0 < k) : dir (ahead x t) = headSide (subword x t k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 h
  rw [subword, headSide_take_succ, dir, toWord_ahead]

theorem dir_behind_eq (h : 0 < k) (le : t + k ≤ x.norm) :
    dir (behind x (t + k)) = headSide (invRev (subword x t k)) := by
  rw [dir, toWord_behind_add, headSide_append (List.ne_nil_of_length_pos (by simpa [invRev, length_subword le]))]

/-- The letter that follows the position `t`. -/
theorem exists_letter (h : t < x.norm) : ∃ l, x.toWord[t]? = some l ∧ subword x t 1 = [l] ∧
    upTo x (t + 1) = upTo x t * mk [l] ∧ dir (ahead x t) = side l ∧ dir (behind x (t + 1)) = side (opposite l) := by
  have lt : t < x.toWord.length := h
  have one : subword x t 1 = [x.toWord[t]] := by rw [subword, List.drop_eq_getElem_cons lt]; rfl
  refine ⟨_, List.getElem?_eq_getElem lt, one, ?_, by rw [dir_ahead_eq x t Nat.one_pos, one]; rfl,
    by rw [dir_behind_eq Nat.one_pos h, one]; rfl⟩
  rw [← one, upTo, List.take_add]
  rfl

/-- Two positions are ordered by the sides from which their threads came together. -/
theorem behind_lt_of_sideBefore (same : subword x i k = subword x j k) (pos : 0 < k) (le : i + k ≤ x.norm)
    (order : SideBefore (dir (ahead x i)) (dir (behind x i)) (dir (behind x j))) :
    behind x (i + k) < behind x (j + k) := by
  obtain ⟨l, v, e⟩ := List.exists_cons_of_length_pos ((length_subword le).symm ▸ pos : 0 < (subword x i k).length)
  have inv : invRev (l :: v) = invRev v ++ [opposite l] := by simp [invRev, opposite]
  rw [dir_ahead_eq x i pos, e, headSide_cons, ← opposite_opposite l] at order
  exact Follows.lt (v := invRev v) ⟨_, by rw [toWord_behind_add, e, inv], rfl⟩
    ⟨_, by rw [toWord_behind_add, ← same, e, inv], rfl⟩ order

theorem Simple.eq_of_arrives {a a' : ℕ} {u v : Word} (hx : Simple x) (ne : a ≠ a') (hu : Arrives x a u)
    (hu' : Arrives x a' u) (hv : Arrives x a v) (hv' : Arrives x a' v) (first : headSide u = headSide v)
    (length : u.length = v.length) : u = v := by
  rcases v with _ | ⟨l, v⟩
  · exact headSide_eq_zero.1 first
  obtain ⟨u, rfl⟩ := headSide_eq_side.1 first
  rcases hx.prefix_or_prefix ne hu hu' hv hv' with p | p <;> rw [p.eq_of_length (by simp at length; omega)]

theorem arrives_subword (ne : x ≠ 1) (t k : ℕ) : Arrives x (dir (behind x t)) (subword x t k) :=
  ⟨_, _, isLift_position x t, dir_behind_ne ne t, rfl, by rw [toWord_ahead]; exact List.take_prefix ..⟩

theorem arrives_invRev_subword (ne : x ≠ 1) (t k : ℕ) : Arrives x (dir (ahead x (t + k))) (invRev (subword x t k)) :=
  ⟨_, _, (isLift_position x _).symm, (dir_behind_ne ne _).symm, rfl, _, (toWord_behind_add x t k).symm⟩

/-- Two pairs of threads that come together in the same way go on in the same way. -/
theorem subword_eq_of_start {n : ℕ} (hx : IsLoop n x) (pos : 0 < k) (hi : i + k ≤ x.norm) (hj : j + k ≤ x.norm)
    (si : subword x i k = subword x i' k) (sj : subword x j k = subword x j' k)
    (ne : dir (behind x i) ≠ dir (behind x i')) (h : dir (behind x i) = dir (behind x j))
    (h' : dir (behind x i') = dir (behind x j')) (first : dir (ahead x i) = dir (ahead x j)) :
    subword x i k = subword x j k :=
  have arrives := fun t => arrives_subword hx.ne_one t k
  hx.simple.eq_of_arrives ne (arrives i) (si ▸ arrives i') (h ▸ arrives j) (h' ▸ sj ▸ arrives j')
    (by rwa [← dir_ahead_eq x i pos, ← dir_ahead_eq x j pos]) (by rw [length_subword hi, length_subword hj])

/-- Two pairs of threads that part in the same way have come the same way. -/
theorem subword_eq_of_end {n : ℕ} (hx : IsLoop n x) (pos : 0 < k) (hi : i + k ≤ x.norm) (hj : j + k ≤ x.norm)
    (si : subword x i k = subword x i' k) (sj : subword x j k = subword x j' k)
    (ne : dir (ahead x (i + k)) ≠ dir (ahead x (i' + k))) (h : dir (ahead x (i + k)) = dir (ahead x (j + k)))
    (h' : dir (ahead x (i' + k)) = dir (ahead x (j' + k))) (last : dir (behind x (i + k)) = dir (behind x (j + k))) :
    subword x i k = subword x j k := by
  have arrives := fun t => arrives_invRev_subword hx.ne_one t k
  exact invRev_injective <| hx.simple.eq_of_arrives ne (arrives i) (si ▸ arrives i') (h ▸ arrives j) (h' ▸ sj ▸ arrives j')
    (by rwa [← dir_behind_eq pos hi, ← dir_behind_eq pos hj]) (by simp [invRev, length_subword hi, length_subword hj])

end BraidConjugacy
