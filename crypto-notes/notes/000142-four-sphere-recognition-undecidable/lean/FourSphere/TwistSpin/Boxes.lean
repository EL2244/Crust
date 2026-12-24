import FourSphere.TwistSpin.Lattice
import Shared.Algebra.Groups.FreeGroup

/-!
# Twenty-three boxes whose overlaps present the trefoil group

The next file shows that these open boxes cover the complement of a lattice trefoil. Here we work out the group that has
a generator for each overlap outside a spanning tree, and a relation for each triple overlap. Two of the overlaps are
called `a` and `b`. The triple overlaps express all the others as words in these, and then leave just the relation
`aba = bab`. Everything about the tables is checked by the kernel.
-/
namespace FourSphere.TwistSpin

open FreeGroup (of evalWord invRev reduce)

/-- The trefoil group `⟨a, b | aba = bab⟩`. -/
abbrev TrefoilGroup : Type := PresentedGroup (α := Fin 2) {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹}

/-- Each box is a product of three open intervals. The first four surround one end of the knot, and the next four the
other. -/
def box (i : Fin 23) : Triple (ℤ × ℤ) := List.getD (i := i) (fallback := 0)
  [((-1, 0), (-2, 2), (-2, 0)), ((-1, 2), (0, 2), (-2, 2)), ((-1, 0), (-2, 2), (0, 2)), ((-1, 0), (-2, 0), (-2, 2)),
   ((3, 4), (-2, 2), (-2, 0)), ((3, 4), (0, 2), (-2, 2)), ((3, 4), (-2, 2), (0, 2)), ((3, 4), (-2, 0), (-2, 2)),
   ((-1, 1), (-1, 0), (-1, 2)), ((-1, 3), (-1, 2), (0, 2)), ((-1, 4), (-2, -1), (-2, 2)),
   ((-1, 4), (-2, 2), (-2, -1)), ((-1, 4), (-2, 2), (1, 2)), ((-1, 4), (-1, 1), (-1, 0)), ((-1, 4), (1, 2), (-2, 2)),
   ((0, 1), (-2, 0), (-2, 1)), ((0, 3), (-2, 0), (-2, 0)), ((0, 4), (-2, 1), (0, 1)), ((1, 2), (-1, 2), (-1, 2)),
   ((1, 4), (-1, 0), (-1, 1)), ((2, 3), (-2, 2), (-2, 0)), ((2, 3), (0, 2), (-2, 2)), ((2, 4), (0, 1), (-1, 1))]

/-- Each interval of the box `i` begins before that of the box `j` ends. -/
abbrev Reaches (i j : Fin 23) : Prop :=
  (box i).1.1 < (box j).1.2 ∧ (box i).2.1.1 < (box j).2.1.2 ∧ (box i).2.2.1 < (box j).2.2.2

/-- The two boxes overlap. -/
def Meet (i j : Fin 23) : Prop := Reaches i j ∧ Reaches j i

instance : DecidableRel Meet := fun _ _ => instDecidableAnd

/-- A spanning tree of overlaps, with its root at the box 3. -/
def parent (i : Fin 23) : Fin 23 :=
  [3, 12, 3, 3, 10, 12, 10, 10, 3, 3, 3, 3, 3, 3, 12, 10, 10, 10, 12, 9, 10, 12, 9].getD i 0

private def a : Fin 2 × Bool := (0, true)
private def b : Fin 2 × Bool := (1, true)
private def A : Fin 2 × Bool := (0, false)
private def B : Fin 2 × Bool := (1, false)

/-- The overlaps whose words are not empty. Capital letters are inverses. -/
private def table : List ((ℕ × ℕ) × List (Fin 2 × Bool)) :=
  [((0, 1), [a]), ((0, 14), [a]), ((1, 11), [A]), ((1, 13), [A]), ((1, 17), [b]), ((4, 5), [a]), ((4, 13), [B, A]),
   ((4, 14), [a]), ((4, 19), [B]), ((4, 22), [a, B]), ((5, 11), [A]), ((5, 13), [B, A, B]), ((5, 22), [B]),
   ((6, 19), [B]), ((6, 22), [B]), ((7, 13), [B, A]), ((7, 19), [B]), ((8, 15), [b]), ((8, 16), [b]), ((8, 17), [b]),
   ((9, 15), [b]), ((9, 17), [b]), ((11, 14), [a]), ((11, 21), [a]), ((13, 15), [b]), ((13, 16), [b]),
   ((13, 18), [a]), ((13, 19), [a]), ((13, 20), [b]), ((13, 21), [b, a]), ((13, 22), [b, a]), ((14, 20), [A]),
   ((16, 18), [B, a]), ((16, 19), [B, a]), ((17, 18), [B]), ((17, 19), [B]), ((17, 21), [B]), ((17, 22), [B]),
   ((19, 20), [A, b]), ((20, 21), [a]), ((20, 22), [a])]

/-- The word that is read on passing from the box `i` to the box `j`. -/
def word (i j : Fin 23) : List (Fin 2 × Bool) :=
  if i ≤ j then (table.lookup (i.1, j.1)).getD [] else invRev ((table.lookup (j.1, i.1)).getD [])

/-- The triple overlaps `(i, j, k)` that give the word of `(i, k)` from those of `(i, j)` and `(j, k)`, in order. -/
private def deductions : List (Fin 23 × Fin 23 × Fin 23) :=
  [(0, 3, 8), (0, 3, 10), (0, 3, 11), (0, 3, 13), (1, 12, 14), (1, 12, 18), (2, 3, 8), (2, 3, 9), (2, 3, 10),
   (2, 3, 12), (2, 12, 14), (4, 10, 7), (5, 12, 14), (6, 10, 7), (6, 10, 17), (7, 6, 17), (8, 2, 9), (8, 2, 12),
   (8, 0, 13), (9, 2, 12), (9, 2, 14), (9, 12, 18), (9, 12, 21), (10, 0, 11), (10, 2, 12), (11, 10, 4), (11, 4, 7),
   (11, 10, 15), (11, 10, 16), (11, 10, 20), (12, 10, 6), (12, 6, 7), (14, 12, 6), (14, 1, 18), (14, 9, 21),
   (15, 10, 16), (15, 10, 17), (16, 10, 20), (18, 9, 19), (21, 9, 22), (1, 12, 2), (1, 2, 9), (5, 12, 6), (5, 6, 17),
   (11, 20, 14), (11, 14, 21), (14, 11, 0), (14, 11, 4), (20, 11, 21), (20, 21, 22), (0, 14, 1), (1, 0, 11),
   (1, 0, 13), (4, 14, 5), (5, 4, 11), (13, 1, 18), (13, 18, 19), (8, 13, 15), (8, 15, 16), (8, 15, 17), (9, 8, 15),
   (9, 8, 17), (13, 8, 16), (13, 16, 20), (13, 20, 21), (13, 20, 22), (16, 13, 18), (16, 13, 19), (17, 9, 1),
   (17, 1, 18), (17, 9, 19), (17, 9, 21), (17, 9, 22), (19, 17, 6), (19, 6, 7), (19, 13, 20), (22, 17, 5), (22, 5, 6),
   (4, 7, 19), (4, 5, 22), (5, 22, 13), (7, 19, 13), (13, 7, 4)]

/-- The overlaps whose words are known after `n` deductions. At first these are `a`, `b` and the tree. -/
private def known (n : ℕ) : List (Fin 23 × Fin 23) :=
  (20, 14) :: (13, 15) :: ((List.finRange 23).map (fun i => (parent i, i)) ++ (deductions.take n).map fun d =>
    (d.1, d.2.2))

private abbrev Known (n : ℕ) (i j : Fin 23) : Prop := (i, j) ∈ known n ∨ (j, i) ∈ known n

private theorem deductions_valid : ∀ n : Fin deductions.length, let d := deductions[n.1]
    (Known n d.1 d.2.1 ∧ Known n d.2.1 d.2.2) ∧ reduce (word d.1 d.2.1 ++ word d.2.1 d.2.2) = word d.1 d.2.2 := by
  decide +kernel

private theorem deductions_meet : ∀ n : Fin deductions.length, let d := deductions[n.1]
    Meet d.1 d.2.1 ∧ Meet d.2.1 d.2.2 ∧ Meet d.1 d.2.2 := by decide +kernel

private theorem deductions_complete : ∀ i j, Meet i j → i ≠ j → Known 83 i j := by decide +kernel

private theorem word_self : ∀ i, word i i = [] := by decide +kernel

private theorem word_swap : ∀ i j, Meet i j → word j i = invRev (word i j) := by decide +kernel

/-- Around each triple overlap one reads nothing, or a rotation of the relator or of its inverse. -/
private theorem word_triangle : ∀ i j, Meet i j → ∀ k, Meet j k → Meet i k →
    ∃ r ∈ [[], [a, b, a, B, A, B], [b, a, b, A, B, A]], ∃ n : Fin 6,
      reduce (word i j ++ word j k ++ invRev (word i k)) = r.drop n ++ r.take n := by decide +kernel

variable {H : Type} [Group H]

private theorem evalWord_reduce (f : Fin 2 → H) (w) : evalWord f (reduce w) = evalWord f w :=
  congrArg (FreeGroup.lift f) FreeGroup.reduce.self

theorem TrefoilGroup.braid : (.of 0 * .of 1 * .of 0 : TrefoilGroup) = .of 1 * .of 0 * .of 1 :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := of 0 * of 1 * of 0) (y := of 1 * of 0 * of 1) rfl

/-- The element of the trefoil group that is read on passing from the box `i` to the box `j`. -/
def passage (i j : Fin 23) : TrefoilGroup := evalWord .of (word i j)

/-- The relations of the triple overlaps hold in the trefoil group. -/
theorem passage_mul {i j k : Fin 23} (ij : Meet i j) (jk : Meet j k) (ik : Meet i k) :
    passage i j * passage j k = passage i k := by
  obtain ⟨r, hr, n, eq⟩ := word_triangle i j ij k jk ik
  have one : evalWord (G := TrefoilGroup) .of (r.take n ++ r.drop n) = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [List.take_append_drop]
    obtain rfl | rfl | rfl := hr
    · rfl
    · simpa [a, b, A, B, mul_assoc] using mul_inv_eq_one.2 TrefoilGroup.braid
    · simpa [a, b, A, B, mul_assoc] using mul_inv_eq_one.2 TrefoilGroup.braid.symm
  rw [FreeGroup.evalWord_append, mul_eq_one_iff_eq_inv] at one
  refine mul_inv_eq_one.1 ?_
  simpa [evalWord_reduce, one, passage, mul_assoc] using congrArg (evalWord (G := TrefoilGroup) .of) eq

theorem passage_parent (i : Fin 23) : passage (parent i) i = 1 :=
  congrArg (evalWord _) ((by decide +kernel : ∀ i, word (parent i) i = []) i)

/-- Both generators are read at an overlap. -/
theorem exists_passage (g : Fin 2) : ∃ i j, Meet i j ∧ passage i j = .of g := by
  obtain ⟨i, j, meet, eq⟩ := (by decide +kernel : ∀ g, ∃ i j, Meet i j ∧ word i j = [(g, true)]) g
  exact ⟨i, j, meet, by simp [passage, eq]⟩

/-- Going around either end of the knot reads the generator `a`. -/
theorem passage_around {i : Fin 23} (h : i = 0 ∨ i = 4) :
    passage i (i + 1) * passage (i + 1) (i + 2) * passage (i + 2) (i + 3) * passage (i + 3) i = .of 0 := by
  have : word i (i + 1) ++ word (i + 1) (i + 2) ++ word (i + 2) (i + 3) ++ word (i + 3) i = [(0, true)] := by
    obtain rfl | rfl := h <;> decide +kernel
  simp only [passage, ← FreeGroup.evalWord_append, this]
  simp

/-- **The overlaps present the trefoil group:** any solution of their relations comes from it. -/
theorem exists_hom_of_overlaps (h : Fin 23 → Fin 23 → H) (tree : ∀ i, h (parent i) i = 1)
    (mul : ∀ {i j k}, Meet i j → Meet j k → Meet i k → h i j * h j k = h i k) :
    ∃ f : TrefoilGroup →* H, ∀ i j, Meet i j → h i j = f (passage i j) := by
  let g : Fin 2 → H := ![h 20 14, h 13 15]
  have refl : ∀ i, Meet i i := by decide +kernel
  have diagonal (i) : h i i = 1 := by simpa using mul (refl i) (refl i) (refl i)
  have deduced (n : ℕ) : ∀ {i j}, Meet i j → Known n i j → h i j = evalWord g (word i j) := by
    induction n using Nat.strongRecOn with | _ n ih => ?_
    suffices forward : ∀ e ∈ known n, h e.1 e.2 = evalWord g (word e.1 e.2) by
      rintro i j meet (mem | mem)
      · exact forward _ mem
      · rw [word_swap j i meet.symm, FreeGroup.evalWord_invRev, ← forward _ mem]
        exact eq_inv_of_mul_eq_one_left ((mul meet meet.symm (refl i)).trans (diagonal i))
    simp only [known, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    refine ⟨(mul_one _).symm, (mul_one _).symm, fun i _ => ?_, fun d mem => ?_⟩
    · rw [tree, (by decide +kernel : ∀ i, word (parent i) i = []) i]; rfl
    · obtain ⟨m, lt, rfl⟩ := List.mem_take_iff_getElem.1 mem
      obtain ⟨ij, jk, ik⟩ := deductions_meet ⟨m, by omega⟩
      obtain ⟨⟨first, second⟩, eq⟩ := deductions_valid ⟨m, by omega⟩
      rw [← mul ij jk ik, ih m (by omega) ij first, ih m (by omega) jk second, ← FreeGroup.evalWord_append,
        ← evalWord_reduce]
      exact congrArg _ eq
  have all {i j} (meet : Meet i j) : h i j = evalWord g (word i j) := by
    obtain rfl | ne := eq_or_ne i j
    · rw [diagonal, word_self]; rfl
    · exact deduced _ meet (deductions_complete i j meet ne)
  obtain ⟨ij, jk, ik⟩ : Meet 13 4 ∧ Meet 4 5 ∧ Meet 13 5 := by decide +kernel
  have relator : evalWord g (reduce (word 13 4 ++ word 4 5 ++ invRev (word 13 5))) = 1 := by
    simp [evalWord_reduce, ← all ij, ← all jk, ← all ik, ← mul ij jk ik]
  refine ⟨PresentedGroup.toGroup (f := g) (by rintro _ rfl; exact relator), fun i j meet => ?_⟩
  simp [all meet, passage, FreeGroup.map_evalWord]

end FourSphere.TwistSpin
