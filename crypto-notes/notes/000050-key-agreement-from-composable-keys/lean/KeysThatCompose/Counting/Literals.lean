import KeysThatCompose.Counting.Subgroups
import KeysThatCompose.Derivations.Triples

/-!
# Literals about symmetries, and three inferences (Sections 9.1 and 9.3)

A *symmetry* is a combination of marks and a key that leaves Bob's tuple `w` unchanged. The literal `symmetry i j q`
says:

> some symmetry marks coordinate `i` once and marks nothing after it, and its key fixes the letters below `j` and sends
> `q` to `j`.

This is the paper's `Zᵢ(j + 1, q + 1)`, since our letters are numbered from zero. For `q = j` it is `Gⱼ₊₁(i)`. So
`symmetry i 2 2` says that a key hides mark `i`, and `symmetry i (n - 1) (n - 1)` that the mark is hidden without any
key. The inferences are the paper's (a), (c) and (d). We have no need of its literals `O`, which follow from
these by shifts.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Derivations Equiv Finset

variable {n : ℕ} {X : Type} [MulAction (Key n) X] {w : Tuple n X} {i i' : Coordinate n} {j j' q : Fin n}

def markAndSwap (i : Coordinate n) (j q : Fin n) : Tuple n (Key n) := marked (Pi.single i 1) (swap j q)

def symmetry (i : Coordinate n) (j q : Fin n) : Literal (Tuple n (Key n)) :=
  .of (markGroup i (Iic j)) 1 (markAndSwap i j q)

theorem symmetry_self (i : Coordinate n) (j : Fin n) : symmetry i j j = .of (markGroup i (Iic j)) 1 (mark i) := by
  rw [symmetry, markAndSwap, swap_self, mark_eq_marked]
  rfl

theorem swap_mem_fixing {A : Finset (Fin n)} (hj : 3 ≤ j.val ∧ j ∉ A) (hq : 3 ≤ q.val ∧ q ∉ A) : swap j q ∈ fixing A :=
  mem_fixing.2 fun _ hp => swap_apply_of_ne_of_ne (by grind) (by grind)

/-! ## (a) Which letter does the key send to the next place? -/

def splitCases (w : Tuple n X) (i : Coordinate n) (j : Fin n) :
    Inference (Tuple n (Key n)) (Tuple n X) (Option (Fin n)) :=
  .refine w (markGroup i (Iic j)) (((List.finRange n).filter fun q => j ≤ q).map some)
    fun τ => marked 0 (swap j (τ.getD j))

theorem mem_slots_splitCases {τ : Option (Fin n)} : τ ∈ (splitCases w i j).slots ↔ ∃ q, j ≤ q ∧ some q = τ := by
  simp [splitCases, Inference.refine]

/-- A key that fixes the letters up to `j` sends one of the remaining letters to the next letter `j'`. -/
theorem valid_splitCases {P : Literal (Tuple n (Key n))} (three : 2 ≤ j.val) (next : j'.val = j.val + 1) :
    (splitCases w i j').Valid w P (symmetry i j j) fun τ => symmetry i j' (τ.getD j') := by
  have fixes {q : Fin n} (hq : j' ≤ q) : swap j' q ∈ fixing (Iic j) :=
    swap_mem_fixing ⟨by omega, by rw [mem_Iic]; omega⟩ ⟨by omega, by rw [mem_Iic]; omega⟩
  have coset (q : Fin n) : markAndSwap i j' q = marked 0 (swap j' q) * mark i := by
    rw [mark_eq_marked, marked_mul (one_mem (fixing ∅)), zero_add, mul_one, markAndSwap]
  rw [symmetry_self]
  simp only [symmetry, coset]
  refine Inference.valid_refine (fun g => ⟨?_, ?_⟩) (fun τ hτ σ hσ mem => ?_) (mark i)
  · rintro ⟨t, d, ht, hd, rfl⟩
    obtain ⟨q, sends⟩ := d.surjective j'
    have later : j' ≤ q := by
      by_contra early
      exact early (sends.symm.trans (mem_fixing.1 hd q (.inr (mem_Iic.2 (by omega))))).le
    refine ⟨some q, by simpa using later, ?_⟩
    rw [Option.getD_some, marked_inv (fixes later), swap_inv, marked_mul (fixes later)]
    refine marked_mem (by simpa using ht) (mem_fixing.2 fun p hp => ?_)
    by_cases eq : p = j'
    · rw [eq, Perm.mul_apply, swap_apply_left, sends]
    · exact mem_fixing.1 (mul_mem hd (fixes later)) p (by rw [mem_Iic] at hp ⊢; omega)
  · rintro ⟨τ, hτ, t, d, ht, hd, eq⟩
    obtain ⟨q, later, rfl⟩ : ∃ q, j' ≤ q ∧ some q = τ := by simpa using hτ
    rw [← eq_mul_inv_iff_mul_eq.1 eq]
    exact mul_mem (marked_mem ht (fixing_antitone (Iic_subset_Iic.2 (by omega)) hd))
      (marked_mem (fun _ _ => rfl) (fixes later))
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hσ
    have fixed := ((mem_markGroup_iff i _).1 mem).1 j' (.inr (mem_Iic.2 le_rfl))
    simp only [marked_zero, Option.getD_some, Pi.mul_apply, Pi.inv_apply, swap_inv, Perm.mul_apply,
      swap_apply_left] at fixed
    exact congrArg some ((swap j' q).injective ((swap_apply_right j' q).trans fixed.symm))

/-! ## (c) Two keys send the same letter to the same place -/

def divide (i : Coordinate n) (j : Fin n) : Inference (Tuple n (Key n)) (Tuple n X) (Option (Fin n)) :=
  (Inference.chain (uniformIn (markGroup i (Iic j)))).shifted (mark i) 1

/-- Divide the symmetry with the later mark by the one with the earlier mark. The quotient fixes the letter `j`. -/
theorem valid_divide (earlier : i'.val < i.val) (three : 3 ≤ j.val) (moved : j < q) :
    (divide i j).Valid w (symmetry i' j q) (symmetry i j q) fun _ => symmetry i j j := by
  have fixes : swap j q ∈ fixing ∅ := swap_mem_fixing ⟨three, notMem_empty _⟩ ⟨by omega, notMem_empty _⟩
  rw [symmetry_self]
  refine (Inference.valid_chain _ 1 (markAndSwap i j q) (mark i)).shifted (.swap (Literal.shiftsTo_of ?_ ?_ (by simp)))
  · rintro _ ⟨t, d, ht, hd, rfl⟩
    rw [mark_eq_marked]
    exact (Subgroup.mem_normalizer_iff.1 (marked_mem_normalizer _ (one_mem _)) _).1
      (marked_mem (fun k hk => ht k (by omega)) hd)
  · rw [mark_eq_marked, markAndSwap, markAndSwap, marked_mul fixes, one_mul, marked_inv fixes,
      marked_mul (inv_mem fixes), mul_inv_cancel]
    exact marked_mem (fun k hk => by simp [show k ≠ i' from Fin.ne_of_val_ne (by omega)]) (one_mem _)

/-! ## (d) Two keys send the same letter to different places -/

/-- The first round of conjugating by the swap of `j'` and `q`. -/
def conjugate (w : Tuple n X) (i : Coordinate n) (j j' q : Fin n) :
    Inference (Triple (Tuple n (Key n))) (Triple (Tuple n X)) (Option (Fin n)) :=
  (Inference.pairUp w (uniformIn (markGroup (20 * n) (insert q (Iic j)))) (uniformIn (markGroup i (Iic j)))
    (markAndSwap i j q)).shifted (thrice (marked 0 (swap j' q))) 1

/-- The literal between the two rounds. -/
def conjugating (i : Coordinate n) (j j' q : Fin n) : Literal (Triple (Tuple n (Key n))) :=
  .paired (uniformIn (markGroup (20 * n) (insert q (Iic j)))) (uniformIn (markGroup i (Iic j))) (marked 0 (swap j' q))
    (markAndSwap i j q * marked 0 (swap j' q))

/-- The second round. -/
def conjugated (i : Coordinate n) (j j' q : Fin n) :
    Inference (Triple (Tuple n (Key n))) (Triple (Tuple n X)) (Option (Fin n)) :=
  .unpair (uniformIn (markGroup i (Iic j))) (marked 0 (swap j' q))

theorem markGroup_le_normalizer :
    markGroup (20 * n) (insert q (Iic j)) ≤ Subgroup.normalizer (markGroup i (Iic j)) := by
  rintro _ ⟨t, d, -, hd, rfl⟩
  exact marked_mem_normalizer t (fixing_antitone (subset_insert ..) hd)

theorem isMask_conjugating : IsMask (conjugating i j j' q).mask := isMask_pairedMask markGroup_le_normalizer

theorem shiftsTo_lift {G : Type} [Group G] {P P' : Literal G} {g : G} {flip : F2} (h : P.ShiftsTo P' g flip) :
    P.lift.ShiftsTo P'.lift (thrice g) flip := by
  intro _ lifted b
  obtain ⟨k, hk, rfl⟩ := Law.mem_support_map.1 lifted
  obtain ⟨k', hk', eq⟩ := h k hk b
  exact ⟨thrice k', Law.mem_support_map.2 ⟨k', hk', rfl⟩, congrArg thrice eq⟩

/-- Conjugate the symmetry that sends `q` to `j` by the one that sends it to the later letter `j'`. The marks of the
second cancel, wherever they are. -/
theorem valid_conjugate (three : 3 ≤ j.val) (earlier : j < j') (moved : j' < q) :
    (conjugate w i j j' q).Valid (thrice w) (symmetry i' j' q).lift (symmetry i j q).lift
      fun _ => conjugating i j j' q := by
  have fixes : swap j q ∈ fixing ∅ := swap_mem_fixing ⟨three, notMem_empty _⟩ ⟨by omega, notMem_empty _⟩
  have fixes' : swap j' q ∈ fixing ∅ := swap_mem_fixing ⟨by omega, notMem_empty _⟩ ⟨by omega, notMem_empty _⟩
  refine (Inference.valid_pairUp markGroup_le_normalizer ?_ _).shifted
    (shiftsTo_lift (.swap (Literal.shiftsTo_of ?_ ?_ (by simp))))
  · rintro _ ⟨t, d, -, hd, rfl⟩
    have same : d * swap j q * d⁻¹ = swap j q := by
      rw [← swap_apply_apply, mem_fixing.1 hd j (by simp), mem_fixing.1 hd q (by simp)]
    rw [commutatorElement_def, markAndSwap, marked_mul fixes, marked_inv hd, marked_mul (inv_mem hd), same]
    simp
  · rintro _ ⟨t, d, -, hd, rfl⟩
    rw [marked_mul hd, marked_inv fixes', swap_inv, marked_mul fixes']
    refine marked_mem_all _ (mem_fixing.2 fun p hp => ?_)
    rw [Perm.mul_apply, Perm.mul_apply, mem_fixing.1 hd (swap j' q p), swap_apply_self]
    simp only [mem_insert, mem_Iic, swap_apply_def] at hp ⊢
    grind
  · rw [markAndSwap, marked_mul fixes', swap_mul_self, one_mul]
    exact inv_mem (marked_mem_all _ (one_mem _))

/-- The conjugate sends `j'` to `j`, and `j'` is smaller than `q`. -/
theorem valid_conjugated {P : Literal (Triple (Tuple n (Key n)))} (three : 3 ≤ j.val) (earlier : j < j')
    (moved : j' < q) :
    (conjugated i j j' q).Valid (thrice w) P (conjugating i j j' q) fun _ => (symmetry i j j').lift := by
  have fixes : swap j q ∈ fixing ∅ := swap_mem_fixing ⟨three, notMem_empty _⟩ ⟨by omega, notMem_empty _⟩
  have fixes' : swap j' q ∈ fixing (Iic j) :=
    swap_mem_fixing ⟨by omega, by rw [mem_Iic]; omega⟩ ⟨by omega, by rw [mem_Iic]; omega⟩
  have conj : markAndSwap i j j' = (marked 0 (swap j' q))⁻¹ * (markAndSwap i j q * marked 0 (swap j' q)) := by
    have key := swap_apply_apply (swap j' q) j q
    rw [mem_fixing.1 fixes' j (by simp), swap_apply_right, swap_inv] at key
    rw [← mul_assoc, marked_inv fixes', markAndSwap, markAndSwap, marked_mul fixes, marked_mul fixes', swap_inv, key]
    simp
  rw [symmetry, conj]
  exact Inference.valid_unpair markGroup_le_normalizer (marked_mem_normalizer 0 fixes') _

/-! ## Without a key, anyone can see a mark -/

open Classical in
/-- Whether coordinate `i` of `y` differs from that of Bob's tuple. -/
def isMarked (w : Tuple n X) (i : Coordinate n) (y : Tuple n X) : F2 := if y i = w i then 0 else 1

theorem isMarked_eq {y : Tuple n X} {v : F2} (hi : i ∈ changed w) (last : j.val + 1 = n)
    (h : (symmetry i j j).HasType w y v) : isMarked w i y = v := by
  rw [symmetry_self] at h
  obtain ⟨g, hg, rfl⟩ := h
  have trivial : g i = 1 :=
    Equiv.ext fun p => ((mem_markGroup_iff i g).1 (mem_support_uniformIn.1 hg)).1 p (.inr (mem_Iic.2 (by omega)))
  have changes : cycle n • w i ≠ w i := by simpa [changed] using hi
  rcases F2.eq_zero_or_one v with rfl | rfl <;> simp [isMarked, Literal.of, trivial, mark, changes]

end KeysThatCompose.Counting
