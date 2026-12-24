import GoldreichFromLpn.Definitions
import Shared.Complexity.Math.F2

/-!
# Sensitive blocks of the tree (Section 4.1)

The voter is easy to turn on purpose and hard to turn by accident: at every input it has `3 ^ h` disjoint sensitive
blocks, while about `2 ^ h` coordinates meet all its small sensitive blocks.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Function

variable {a b t : ℕ}

/-- The indicator vector of a set of coordinates. -/
def indicator (B : Finset (Fin t)) : Str t := B.piecewise 1 0

theorem indicator_apply (B : Finset (Fin t)) (u : Fin t) : indicator B u = if u ∈ B then 1 else 0 := rfl

/-- `B` is a sensitive block of `f` at `z`. -/
def IsSensitive (f : Str t → F2) (z : Str t) (B : Finset (Fin t)) : Prop := f (z + indicator B) ≠ f z

instance (f : Str t → F2) (z : Str t) (B : Finset (Fin t)) : Decidable (IsSensitive f z B) :=
  inferInstanceAs (Decidable (_ ≠ _))

@[simp] theorem indicator_empty : indicator (∅ : Finset (Fin t)) = 0 := piecewise_empty ..

theorem indicator_support (w : Str t) : indicator {u | w u ≠ 0} = w := funext fun u => by
  rcases F2.eq_zero_or_one (w u) with h | h <;> simp [indicator_apply, h]

@[simp] theorem not_isSensitive_empty (f : Str t → F2) (z : Str t) : ¬IsSensitive f z ∅ := by simp [IsSensitive]

theorem IsSensitive.nonempty {f : Str t → F2} {z : Str t} {B : Finset (Fin t)} (h : IsSensitive f z B) : B.Nonempty :=
  nonempty_iff_ne_empty.2 fun empty => not_isSensitive_empty f z (empty ▸ h)

/-! ## The blocks of a composition -/

/-- The input of the `i`-th copy of the inner function. -/
def part (z : Str (a * b)) (i : Fin a) : Str b := fun j => z (finProdFinEquiv (i, j))

/-- The members of `B` that lie in the `i`-th copy. -/
def slice (B : Finset (Fin (a * b))) (i : Fin a) : Finset (Fin b) := {j | finProdFinEquiv (i, j) ∈ B}

/-- The union of one set from each copy. -/
def join (B : Fin a → Finset (Fin b)) : Finset (Fin (a * b)) :=
  {v | (finProdFinEquiv.symm v).2 ∈ B (finProdFinEquiv.symm v).1}

theorem compose_eq (f : Str a → F2) (g : Str b → F2) (z : Str (a * b)) : compose f g z = f fun i => g (part z i) := rfl

theorem part_add (z w : Str (a * b)) (i : Fin a) : part (z + w) i = part z i + part w i := rfl

theorem part_indicator (B : Finset (Fin (a * b))) (i : Fin a) : part (indicator B) i = indicator (slice B i) :=
  funext fun j => by simp [part, indicator_apply, slice]

@[simp] theorem mem_join {B : Fin a → Finset (Fin b)} {i : Fin a} {j : Fin b} :
    finProdFinEquiv (i, j) ∈ join B ↔ j ∈ B i := by
  simp only [join, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

@[simp] theorem slice_join (B : Fin a → Finset (Fin b)) (i : Fin a) : slice (join B) i = B i := by
  ext j
  simp [slice]

theorem card_eq_sum_slice (B : Finset (Fin (a * b))) : #B = ∑ i, #(slice B i) := by
  simp only [slice, card_filter]
  rw [← Fintype.sum_prod_type fun p : Fin a × Fin b => if finProdFinEquiv p ∈ B then 1 else 0,
    Equiv.sum_comp finProdFinEquiv fun v => if v ∈ B then 1 else 0]
  simp

/-- A block is sensitive if the copies that it turns form a sensitive block of the outer function. -/
theorem isSensitive_compose {f : Str a → F2} {g : Str b → F2} {z : Str (a * b)} {B : Finset (Fin (a * b))} :
    IsSensitive (compose f g) z B ↔
      IsSensitive f (fun i => g (part z i)) {i | IsSensitive g (part z i) (slice B i)} := by
  have turned : (fun i => g (part (z + indicator B) i)) =
      (fun i => g (part z i)) + indicator {i | IsSensitive g (part z i) (slice B i)} := by
    ext i
    have flip : ∀ x y : F2, x = y + if x ≠ y then 1 else 0 := by decide
    rw [part_add, part_indicator, Pi.add_apply, indicator_apply]
    simp only [mem_filter, mem_univ, true_and]
    exact flip _ _
  rw [IsSensitive, compose_eq, turned]
  rfl

theorem sortTree_induction {P : ℕ → ∀ t, (Str t → F2) → Prop} (leaf : P 0 1 fun z => z 0)
    (node : ∀ h t g, P h t g → P (h + 1) (4 * t) (compose sort g)) (h : ℕ) : P h (4 ^ h) (sortTree h) := by
  induction h with
  | zero => exact leaf
  | succ h ih =>
    have renamed (t : ℕ) (eq : 4 * 4 ^ h = t) :
        P (h + 1) t fun z => compose sort (sortTree h) fun i => z (i.cast eq) := by
      subst eq
      exact node _ _ _ ih
    exact renamed _ _

/-- **Equation (4.1).** -/
theorem sort_eq_polynomial : ∀ z, sort z = 1 + z 1 + z 2 + (z 0 + z 2) * (z 1 + z 3) := by decide +kernel

/-- **Lemma 4.3.** At every input, Ambainis's function has two sensitive coordinates, and the other two form a sensitive
block. -/
theorem sort_sensitive :
    ∀ z, #{u | IsSensitive sort z {u}} = 2 ∧ IsSensitive sort z ({u | IsSensitive sort z {u}} : Finset _)ᶜ := by
  decide +kernel

/-! ## Many disjoint blocks -/

/-- At every input, `f` has `N` pairwise disjoint sensitive blocks. -/
def HasBlocks (f : Str t → F2) (N : ℕ) : Prop :=
  ∀ z, ∃ B : Fin N → Finset (Fin t), (∀ α, IsSensitive f z (B α)) ∧ Pairwise (Disjoint on B)

theorem hasBlocks_sort : HasBlocks sort 3 := fun z => by
  obtain ⟨two, rest⟩ := sort_sensitive z
  obtain ⟨u, v, ne, pair⟩ := card_eq_two.1 two
  have single (w : Fin 4) (mem : w ∈ ({u, v} : Finset _)) : IsSensitive sort z {w} := by simpa [← pair] using mem
  rw [pair] at rest
  refine ⟨![{u}, {v}, {u, v}ᶜ], fun α => ?_, fun α β => ?_⟩
  · fin_cases α
    exacts [single u (by simp), single v (by simp), rest]
  · fin_cases α <;> fin_cases β <;> simp [onFun, ne, ne.symm]

/-- The numbers of blocks multiply under composition. -/
theorem HasBlocks.compose {f : Str a → F2} {g : Str b → F2} {M N : ℕ} (hf : HasBlocks f M) (hg : HasBlocks g N) :
    HasBlocks (compose f g) (M * N) := fun z => by
  obtain ⟨A, sensitiveA, disjointA⟩ := hf fun i => g (part z i)
  choose B sensitiveB disjointB using fun i => hg (part z i)
  let block (p : Fin M × Fin N) := join fun i => if i ∈ A p.1 then B i p.2 else ∅
  refine ⟨fun α => block (finProdFinEquiv.symm α), fun α => ?_,
    fun α β ne => disjoint_left.2 fun u hα hβ => ne (finProdFinEquiv.symm.injective ?_)⟩
  · simp only [isSensitive_compose]
    generalize finProdFinEquiv.symm α = p
    convert sensitiveA p.1
    ext i
    by_cases mem : i ∈ A p.1 <;> simp [block, mem, sensitiveB]
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u
    have mem {p} (h : finProdFinEquiv (i, j) ∈ block p) : i ∈ A p.1 ∧ j ∈ B i p.2 := by
      by_cases mem : i ∈ A p.1 <;> simpa [block, mem] using h
    exact Prod.ext (disjointA.eq (not_disjoint_iff.2 ⟨i, (mem hα).1, (mem hβ).1⟩))
      ((disjointB i).eq (not_disjoint_iff.2 ⟨j, (mem hα).2, (mem hβ).2⟩))

/-- **Lemma 4.4(a).** -/
theorem sortTree_hasBlocks (h : ℕ) : HasBlocks (sortTree h) (3 ^ h) :=
  sortTree_induction (P := fun h _ g => HasBlocks g (3 ^ h))
    (fun z => ⟨fun _ => {0}, fun _ => by simp [IsSensitive, indicator_apply], Subsingleton.pairwise (α := Fin 1)⟩)
    (fun h _ _ ih => pow_succ' 3 h ▸ hasBlocks_sort.compose ih) h

/-! ## Few coordinates meet all small blocks -/

/-- At every input, some set of at most `N` coordinates meets all the sensitive blocks of `f` that are smaller than
`size`. -/
def HasHittingSet (f : Str t → F2) (size N : ℕ) : Prop :=
  ∀ z, ∃ H : Finset (Fin t), #H ≤ N ∧ ∀ B, IsSensitive f z B → Disjoint B H → size ≤ #B

theorem hasHittingSet_one (f : Str t → F2) : HasHittingSet f 1 0 :=
  fun _ => ⟨∅, le_rfl, fun _ h _ => card_pos.2 h.nonempty⟩

theorem HasHittingSet.mono {f : Str t → F2} {size size' N N' : ℕ} (h : HasHittingSet f size N) (smaller : size' ≤ size)
    (more : N ≤ N') : HasHittingSet f size' N' := fun z =>
  let ⟨H, card, hits⟩ := h z
  ⟨H, card.trans more, fun B sensitive disjoint => smaller.trans (hits B sensitive disjoint)⟩

/-- A block that turns no sensitive child has to turn two children. So below the insensitive children it is enough to
meet the blocks of half the size. -/
theorem HasHittingSet.compose_sort {g : Str t → F2} {size M N : ℕ} (full : HasHittingSet g (2 * size) M)
    (half : HasHittingSet g size N) : HasHittingSet (compose sort g) (2 * size) (2 * M + 2 * N) := fun z => by
  let y : Str 4 := fun i => g (part z i)
  let S : Finset (Fin 4) := {i | IsSensitive sort y {i}}
  have child (i : Fin 4) : HasHittingSet g (if i ∈ S then 2 * size else size) (if i ∈ S then M else N) := by
    split_ifs
    exacts [full, half]
  choose H card hits using fun i => child i (part z i)
  refine ⟨join H, ?_, fun B sensitive disjoint => ?_⟩
  · have two : #S = 2 := (sort_sensitive y).1
    calc #(join H) ≤ ∑ i, if i ∈ S then M else N :=
        (card_eq_sum_slice _).trans_le (sum_le_sum fun i _ => by simpa using card i)
      _ = 2 * M + 2 * N := (sum_piecewise univ S (fun _ => M) fun _ => N).trans (by simp [card_univ_sdiff, two])
  · rw [isSensitive_compose] at sensitive
    set A : Finset (Fin 4) := {i | IsSensitive g (part z i) (slice B i)}
    have large (i : Fin 4) (mem : i ∈ A) : (if i ∈ S then 2 * size else size) ≤ #(slice B i) :=
      hits i _ (mem_filter.1 mem).2
        (disjoint_left.2 fun j inB inH => disjoint_left.1 disjoint (mem_filter.1 inB).2 (mem_join.2 inH))
    refine le_trans ?_
      ((sum_le_sum large).trans ((sum_le_sum_of_subset (subset_univ A)).trans (card_eq_sum_slice B).ge))
    rcases (Nat.succ_le_of_lt (card_pos.2 sensitive.nonempty)).eq_or_lt with one | two
    · obtain ⟨i, hi⟩ := card_eq_one.1 one.symm
      rw [hi, sum_singleton, ite_eq_left (mem_filter.2 ⟨mem_univ i, hi ▸ sensitive⟩)]
    · calc 2 * size ≤ ∑ _i ∈ A, size := by rw [sum_const]; exact Nat.mul_le_mul_right _ two
        _ ≤ _ := sum_le_sum fun i _ => by split_ifs <;> omega

/-- **Lemma 4.4(b).** -/
theorem sortTree_hasHittingSet (h l : ℕ) : HasHittingSet (sortTree h) (2 ^ (l + 1)) (2 ^ h * (h + 1) ^ l) := by
  refine sortTree_induction (P := fun h _ g => ∀ l, HasHittingSet g (2 ^ (l + 1)) (2 ^ h * (h + 1) ^ l))
    (fun l z => ⟨univ, by simp, fun B sensitive disjoint => ?_⟩) (fun h t g ih l => ?_) h l
  · obtain ⟨u, mem⟩ := sensitive.nonempty
    exact (disjoint_left.1 disjoint mem (mem_univ u)).elim
  · have full := ih l
    rw [pow_succ' 2 l] at full ⊢
    rcases l with _ | l
    · exact (full.compose_sort (hasHittingSet_one g)).mono le_rfl (le_of_eq (by ring))
    · refine (full.compose_sort (ih l)).mono le_rfl ?_
      calc _ = 2 ^ (h + 1) * ((h + 1) ^ l * (h + 1 + 1)) := by ring
        _ ≤ 2 ^ (h + 1) * ((h + 1 + 1) ^ l * (h + 1 + 1)) := by gcongr; omega

end GoldreichFromLpn
