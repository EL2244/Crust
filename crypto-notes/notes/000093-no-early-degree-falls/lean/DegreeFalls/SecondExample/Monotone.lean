import DegreeFalls.SecondExample.Layers
import DegreeFalls.SecondExample.Lists

/-!
# More variables and fewer marks (Lemma 10.2)

If a variable is added or loses its mark, the new ring `Λ_{s,t}` maps onto the old one, and the kernel consists of
shifted copies of old rings. So (Extension) applies.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ SecondExample

variable {F α β γ ι : Type} [Field F] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {k a l b k' a' l' b' : ℕ}

namespace RegOn
variable {f : ι → Λ F (α ⊕ γ)} {free unmarked free' unmarked' : Finset (α ⊕ γ)}

/-- The forms are regular on `Λ_{s,t}` in any degrees that the property covers. -/
theorem regular (reg : RegOn f free unmarked k a l b) (s t : ℕ) {T : Set (ℕ × ℕ)}
    (covered : ∀ d ∈ T, d.1 ≤ min a (k + s) ∧ d.2 ≤ min b (l + t)) :
    Regular bidegree (fun _ => (1, 1)) T (outside F (fewMarks free unmarked s t)) f univ :=
  (reg s t).mono covered

/-- In particular, the forms are regular up to `(a, b)` on the whole ring of the free variables. -/
theorem whole (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (reg : RegOn f free unmarked k a l b) :
    Regular bidegree (fun _ => (1, 1)) (Set.Iic (a, b)) (outside F {u | u ⊆ free}) f univ :=
  regular_of_same_monomials h (isLowerSet_Iic _) (reg.regular a b fun d ⟨(_ : d.1 ≤ a), (_ : d.2 ≤ b)⟩ => by omega)
    (isLowerSet_fewMarks free unmarked a b) (isLowerSet_Iic free)
    fun _ le => mem_fewMarks.trans (and_iff_left (marks_le_degree.trans le))

/-- The marks on the variables `x` are irrelevant if `k = 0`, and those on the variables `y` if `l = 0`. -/
theorem ignore_marks (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (reg : RegOn f free unmarked k a l b)
    (left : k = 0 ∨ unmarked.toLeft = unmarked'.toLeft) (right : l = 0 ∨ unmarked.toRight = unmarked'.toRight) :
    RegOn f free unmarked' k a l b := by
  refine fun s t => regular_of_same_monomials h (isLowerSet_Iic _) (reg s t) (isLowerSet_fewMarks _ _ s t)
    (isLowerSet_fewMarks _ _ s t) fun u le => ?_
  have split (U : Finset (α ⊕ γ)) : marks U u = (#(u.toLeft \ U.toLeft), #(u.toRight \ U.toRight)) := by
    rw [marks, degree_bidegree, toLeft_sdiff, toRight_sdiff]
  have h₁ := (marks_le_degree (U := unmarked)).trans le
  have h₂ := (marks_le_degree (U := unmarked')).trans le
  have left : k = 0 ∨ (marks unmarked u).1 = (marks unmarked' u).1 := left.imp_right fun e => by simp only [split, e]
  have right : l = 0 ∨ (marks unmarked u).2 = (marks unmarked' u).2 := right.imp_right fun e => by simp only [split, e]
  simp only [mem_fewMarks, Prod.le_def] at h₁ h₂ ⊢
  exact and_congr_right fun _ => by omega

variable [CharP F 2] {v : α ⊕ γ}

/-- A new variable `v`, marked or not. The kernel is `v` times an old ring. -/
private theorem add_variable (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (reg : RegOn f free unmarked k a l b)
    (hv : v ∉ free) : RegOn f (insert v free) unmarked k a l b := by
  intro s t
  have old (u : Finset (α ⊕ γ)) : u ⊆ free ↔ v ∉ u ∧ u ⊆ insert v free := by grind
  refine Regular.of_monomials (link := {u | u ⊆ free ∧ marks unmarked u + marks unmarked {v} ≤ (s, t)})
    (e := degree bidegree {v}) h (isLowerSet_fewMarks _ _ s t) {{v}} (fun _ e => by rw [mem_singleton.1 e]) (by simp)
    (fun μ hμ u => ?_) (fun u => ?_) ?_ (reg s t)
  · rw [mem_singleton.1 hμ, mem_fewMarks, Set.mem_ofPred_eq, old]
    by_cases mem : v ∈ u
    · simp [mem]
    · rw [marks_union (disjoint_singleton_right.2 mem), union_subset_iff]
      simp [mem]
  · simp only [mem_fewMarks, old, mem_singleton, forall_eq, singleton_subset_iff]
    tauto
  have small := marks_le_degree (U := unmarked) (u := {v})
  generalize marks unmarked {v} = m at small
  by_cases room : m ≤ (s, t)
  · convert reg.regular (s - m.1) (t - m.2) fun d hd => ?_ using 2
    · exact Set.ext fun u => (and_congr_right' (le_tsub_iff_right room).symm).trans mem_fewMarks.symm
    · simp only [mem_shift, Set.mem_Iic, Prod.le_def, Prod.fst_add, Prod.snd_add] at hd small
      omega
  · exact .of_no_multipliers fun _ _ _ _ => monomial_mem_outside fun hu => room (le_of_add_le_right hu.2)

/-- The variable `v` loses its mark. The kernel is a layer of multiples of `v` that had one mark too many. -/
private theorem remove_mark (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (reg : RegOn f free unmarked k a l b)
    (hv : v ∉ unmarked) : RegOn f free (insert v unmarked) k a l b := by
  intro s t
  have with_v {u : Finset (α ⊕ γ)} (mem : v ∈ u) : marks unmarked u = marks (insert v unmarked) u + bidegree v := by
    rw [marks, marks, sdiff_insert]
    exact (sum_erase_add _ _ (mem_sdiff.2 ⟨mem, hv⟩)).symm
  obtain ⟨c, m, side⟩ : ∃ c m : ℕ × ℕ,
      bidegree v = (1, 0) ∧ c = (s + 1, 0) ∧ m = (0, t) ∨ bidegree v = (0, 1) ∧ c = (0, t + 1) ∧ m = (s, 0) := by
    cases v
    exacts [⟨_, _, .inl ⟨rfl, rfl, rfl⟩⟩, ⟨_, _, .inr ⟨rfl, rfl, rfl⟩⟩]
  simp only [Prod.ext_iff] at side
  refine Regular.of_layer (U := unmarked) (free := free) h (isLowerSet_fewMarks _ _ s t) {v} c m (by omega)
    (disjoint_singleton_left.2 hv) (by rw [degree, sum_singleton, Prod.le_def]; omega) (fun u sub le => ?_)
    (fun u => ?_) (reg.regular _ _ fun d hd => ?_) (reg s t)
  · simp only [mem_fewMarks, with_v (singleton_subset_iff.1 sub), Prod.le_def, Prod.fst_add, Prod.snd_add] at le ⊢
    exact and_congr_right fun _ => by omega
  · by_cases mem : v ∈ u
    · simp only [mem_fewMarks, with_v mem, singleton_subset_iff, mem, true_and, Prod.le_def, Prod.fst_add, Prod.snd_add,
        and_assoc (a := u ⊆ free)]
      exact and_congr_right fun _ => by omega
    · simp [fewMarks, mem, sdiff_insert_of_notMem mem]
  · simp only [mem_shift, Set.mem_Iic, Prod.le_def, Prod.fst_add, Prod.snd_add] at hd
    omega

/-- **Lemma 10.2.** The property is preserved if variables are added or lose their marks. -/
theorem mono (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (reg : RegOn f free unmarked k a l b) (more : free ⊆ free')
    (fewer : unmarked ⊆ unmarked') : RegOn f free' unmarked' k a l b := by
  have in_free : Monotone (RegOn f · unmarked k a l b) :=
    monotone_iff_forall_le_insert.2 fun _ _ hv reg => add_variable h reg hv
  have in_unmarked : Monotone (RegOn f free' · k a l b) :=
    monotone_iff_forall_le_insert.2 fun _ _ hv reg => remove_mark h reg hv
  exact in_unmarked fewer (in_free more reg)

end RegOn

variable [Fintype α] [Fintype β] {f : ι → α × β → F} {X X' X₁ X₁' : Finset α} {Y Y' Y₁ Y₁' : Finset β}

/-- The property becomes weaker when a parameter decreases. -/
theorem Reg.of_le (reg : Reg f X X' Y Y' k a l b) (hk : min k' a' ≤ k) (ha : a' ≤ a) (hl : min l' b' ≤ l)
    (hb : b' ≤ b) : Reg f X X' Y Y' k' a' l' b' :=
  fun κ s t => (reg κ).regular s t fun d ⟨(_ : d.1 ≤ min a' (k' + s)), (_ : d.2 ≤ min b' (l' + t))⟩ => by omega

/-- There are no products of degree `0` in `x` or in `y`. -/
theorem Reg.of_zero (zero : a = 0 ∨ b = 0) : Reg f X X' Y Y' k a l b :=
  fun _ _ _ => .of_no_multipliers fun _ _ _ le => by
    simp only [Set.mem_Iic, Prod.le_def, Prod.fst_add, Prod.snd_add] at le
    omega

/-- Lemma 10.2 for all copies. The marks in `X` are irrelevant if `k = 0`, and those in `Y` if `l = 0`. -/
theorem Reg.mono [CharP F 2] (reg : Reg f X X' Y Y' k a l b) (hX : X ⊆ X₁) (hX' : k = 0 ∨ X' ⊆ X₁') (hY : Y ⊆ Y₁)
    (hY' : l = 0 ∨ Y' ⊆ Y₁') : Reg f X₁ X₁' Y₁ Y₁' k a l b := by
  intro κ
  have sub {X X₁ : Finset α} {Y Y₁ : Finset β} (hX : X ⊆ X₁) (hY : Y ⊆ Y₁) :
      X.disjSum ((univ : Finset (Fin κ)) ×ˢ Y) ⊆ X₁.disjSum (univ ×ˢ Y₁) :=
    disjSum_mono hX (product_subset_product Subset.rfl hY)
  refine ((reg κ).mono (graded_copies κ f) (sub hX hY)
    (sub (subset_union_left (s₂ := X₁')) (subset_union_left (s₂ := Y₁')))).ignore_marks (graded_copies κ f)
    (hX'.imp_right fun h => ?_) (hY'.imp_right fun h => ?_) <;> simp [union_eq_right.2 h]

end
end DegreeFalls
