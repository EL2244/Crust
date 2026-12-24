import DegreeFalls.Regularity.Rename
import DegreeFalls.SecondExample.NewVariables
import DegreeFalls.SecondExample.Reg

/-!
# Finitely many conditions make up `Reg`

The property `Reg(k, a; l, b)` speaks of every number of copies and every ring `Λ_{s,t}`. A syzygy of one multidegree
involves at most `b` copies, and the bounds `s > a` and `t > b` have no effect in these degrees. So it is enough to
consider `b` copies, `s ≤ a` and `t ≤ b`.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ

variable {F α β ι : Type} [Field F] {κ κ' : ℕ}

/-! ## Renaming the copies -/

/-- Moves the variables of each copy `c` to the copy `φ c`. -/
def recopy (φ : Fin κ → Fin κ') : Λ F (α ⊕ Fin κ × β) →ₐ[F] Λ F (α ⊕ Fin κ' × β) := rename (Sum.map id (Prod.map φ id))

theorem recopy_copies [Fintype α] [Fintype β] (φ : Fin κ → Fin κ') (f : ι → α × β → F) (p : Fin κ × ι) :
    recopy φ (copies κ f p) = copies κ' f (φ p.1, p.2) := by
  simp [recopy, copies, onCopy]

/-- Moves a list of multipliers along with the copies. -/
def push [Fintype ι] [DecidableEq ι] (φ : Fin κ → Fin κ') (u : Fin κ × ι → Λ F (α ⊕ Fin κ × β)) (p' : Fin κ' × ι) :
    Λ F (α ⊕ Fin κ' × β) :=
  ∑ p with (φ p.1, p.2) = p', recopy φ (u p)

theorem sum_push_mul [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] (φ : Fin κ → Fin κ') (f : ι → α × β → F)
    (u : Fin κ × ι → Λ F (α ⊕ Fin κ × β)) :
    ∑ p', push φ u p' * copies κ' f p' = recopy φ (∑ p, u p * copies κ f p) := by
  rw [map_sum, ← sum_fiberwise univ fun p : Fin κ × ι => (φ p.1, p.2)]
  refine sum_congr rfl fun p' _ => (sum_mul ..).trans (sum_congr rfl fun p hp => ?_)
  rw [map_mul, recopy_copies, (mem_filter.1 hp).2]

/-- The grading by the degree in `x` and the multiset of the copies. -/
def copyWeight : α ⊕ Fin κ × β → ℕ × Multiset (Fin κ)
  | .inl _ => (1, 0)
  | .inr p => (0, {p.1})

theorem degree_copyWeight (u : Finset (α ⊕ Fin κ × β)) :
    degree copyWeight u = (#u.toLeft, u.toRight.val.map Prod.fst) := by
  rw [degree, sum_sum_eq_sum_toLeft_add_sum_toRight, ← (u.toRight.val.map _).sum_map_singleton, Multiset.map_map]
  simp [copyWeight, ← prod_mk_sum]

/-! ## The rings `Λ_{s,t}` -/

variable [DecidableEq α] [DecidableEq β] {X X' : Finset α} {Y Y' : Finset β} {s t k a l b : ℕ}

/-- The monomials of `Λ_{s,t}`, for `κ` copies. -/
abbrev truncated (κ : ℕ) (X X' : Finset α) (Y Y' : Finset β) (s t : ℕ) : Set (Finset (α ⊕ Fin κ × β)) :=
  fewMarks (X.disjSum (univ ×ˢ Y)) (X'.disjSum (univ ×ˢ Y')) s t

theorem mem_truncated {u : Finset (α ⊕ Fin κ × β)} : u ∈ truncated κ X X' Y Y' s t ↔
    (u.toLeft ⊆ X ∧ u.toRight ⊆ univ ×ˢ Y) ∧ #(u.toLeft \ X') ≤ s ∧ #(u.toRight \ univ ×ˢ Y') ≤ t := by
  simp [fewMarks, toLeft_sdiff, toRight_sdiff, subset_disjSum]

theorem unrestricted_fewMarks {γ : Type} [DecidableEq γ] {free unmarked : Finset (α ⊕ γ)} {v : α ⊕ γ} (h : v ∈ free)
    (h' : v ∈ unmarked) : Unrestricted (fewMarks free unmarked s t) v :=
  fun u hu => ⟨insert_subset h hu.1, by rw [insert_sdiff_of_mem u h']; exact hu.2⟩

/-- The grading by the numbers of variables that are not free, of marked variables `x` and of marked variables `y`. -/
private def markWeight (X X' : Finset α) (Y Y' : Finset β) (v : α ⊕ Fin κ × β) : ℕ × ℕ × ℕ :=
  (if v ∉ X.disjSum (univ ×ˢ Y) then 1 else 0, if v ∉ X'.disjSum (univ ×ˢ Y') then bidegree v else 0)

theorem recopy_mem_outside (φ : Fin κ → Fin κ') {u : Λ F (α ⊕ Fin κ × β)}
    (hu : u ∈ outside F (truncated κ X X' Y Y' s t)) : recopy φ u ∈ outside F (truncated κ' X X' Y Y' s t) := by
  have graded (κ : ℕ) : truncated κ X X' Y Y' s t = {u | degree (markWeight X X' Y Y') u ≤ (0, s, t)} := by
    ext u
    have : degree (markWeight X X' Y Y') u =
        (#(u \ X.disjSum (univ ×ˢ Y)), degree bidegree (u \ X'.disjSum (univ ×ˢ Y'))) := by
      simp only [degree, markWeight, sdiff_eq_filter, card_filter, sum_filter]
      exact Prod.ext Prod.fst_sum Prod.snd_sum
    simp [fewMarks, this]
  rw [mem_outside_iff_supported (isLowerSet_fewMarks ..), ← truncated, graded] at hu ⊢
  exact rename_mem_piece (T := (Set.Iic (0, s, t))ᶜ) (by rintro (_ | _) <;> simp [markWeight, bidegree]) hu

/-! ## The conditions -/

variable [Fintype α] [Fintype β] [Fintype ι] {f : ι → α × β → F}

/-- With `κ` copies, the forms are regular on `Λ_{s,t}` up to the bidegree `(a, b)`. -/
def RegularCopies (f : ι → α × β → F) (X X' : Finset α) (Y Y' : Finset β) (κ s t a b : ℕ) : Prop :=
  Regular bidegree (fun _ => (1, 1)) (Set.Iic (a, b)) (outside F (truncated κ X X' Y Y' s t)) (copies κ f) univ

theorem trivialMod_push [DecidableEq ι] (φ : Fin κ → Fin κ') {u : Fin κ × ι → Λ F (α ⊕ Fin κ × β)}
    (trivial : TrivialMod (outside F (truncated κ X X' Y Y' s t)) (copies κ f) univ u) :
    TrivialMod (outside F (truncated κ' X X' Y Y' s t)) (copies κ' f) univ (push φ u) := by
  obtain ⟨U, symm, hU⟩ := trivial
  refine ⟨fun p' q' => ∑ p with (φ p.1, p.2) = p', push φ (U p) q',
    fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [symm]), fun p' _ => ?_⟩
  simp only [sum_mul]
  rw [sum_comm, push, ← sum_sub_distrib]
  exact sum_mem fun p _ => by rw [sum_push_mul, ← map_sub]; exact recopy_mem_outside φ (hU p (mem_univ p))

/-- It suffices to consider `b` copies: move a syzygy of one multidegree into them, and move it back. -/
theorem RegularCopies.all_copies (reg : RegularCopies f X X' Y Y' κ' s t a b) (enough : b ≤ κ') (κ : ℕ) :
    RegularCopies f X X' Y Y' κ s t a b := by
  classical
  have graded : Graded copyWeight (fun p => (1, {p.1})) (outside F (truncated κ X X' Y Y' s t)) (copies κ f) :=
    ⟨isHomogeneous_outside _ _,
      fun p => sum_mem fun q _ => Submodule.smul_mem _ _ (var_mul_var_mem (by simp [copyWeight])), by simp⟩
  refine (Regular.of_each_degree (T := {d | d.1 ≤ a ∧ d.2.card ≤ b}) graded fun d hd u hu syzygy => ?_).regrade
    fun _ _ _ _ => by simp [degree_copyWeight, Prod.le_def]
  have absent (p : Fin κ × ι) (h : p.1 ∉ d.2) : u p = 0 :=
    map_eq_of_supported LinearMap.id 0 (hu p (mem_univ p)) (by rintro m rfl; simp at h)
  by_cases empty : ∀ c, c ∉ d.2
  · exact .of_mem fun p _ => absent p (empty _) ▸ zero_mem _
  obtain ⟨φ, ψ, back⟩ : ∃ (φ : Fin κ → Fin κ') (ψ : Fin κ' → Fin κ), ∀ c ∈ d.2, ψ (φ c) = c := by
    obtain ⟨c₀, h₀⟩ : ∃ c, c ∈ d.2.toFinset := by simpa using empty
    obtain ⟨e⟩ : Nonempty (d.2.toFinset ↪ Fin κ') := Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans (hd.2.trans enough)
    refine ⟨fun c => e (if h : c ∈ d.2.toFinset then ⟨c, h⟩ else ⟨c₀, h₀⟩), Function.extend e Subtype.val fun _ => c₀,
      fun c hc => ?_⟩
    simp [e.injective.extend_apply, hc]
  have fixed (p : Fin κ × ι) : recopy ψ (recopy φ (u p)) = u p := by
    refine map_eq_of_supported ((recopy ψ).comp (recopy φ)).toLinearMap LinearMap.id (hu p (mem_univ p)) ?_
    rintro m rfl
    refine (map_prod ((recopy ψ).comp (recopy φ)) var m).trans (prod_congr rfl ?_)
    rintro (x | ⟨c, y⟩) hv
    · simp [recopy]
    · simp [recopy, back c (by simpa [degree_copyWeight] using .inl ⟨y, hv⟩)]
  have moved := reg (push φ u)
    (fun _ _ => sum_mem fun p _ => rename_mem_piece (w := bidegree) (by rintro (_ | _) <;> rfl) <|
      supported_mono (by rintro m rfl; simpa [degree_copyWeight, Prod.le_def] using hd) (hu p (mem_univ p)))
    (by rw [sum_push_mul]; exact recopy_mem_outside φ syzygy)
  convert trivialMod_push ψ moved using 1
  funext p
  simp only [push, map_sum, fixed]
  rw [sum_fiberwise_eq_sum_filter, sum_filter, ← sum_ite_eq_of_mem' univ p u (mem_univ p)]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q.1 ∈ d.2
  · simp [back _ h]
  · simp [absent q h]

/-- Finitely many conditions imply `Reg(k, a; l, b)`. -/
theorem reg_of_finitely_many
    (reg : ∀ p ∈ range (a + 1) ×ˢ range (b + 1),
      RegularCopies f X X' Y Y' b p.1 p.2 (min a (k + p.1)) (min b (l + p.2))) : Reg f X X' Y Y' k a l b := by
  intro κ s t
  refine (regular_of_same_monomials (graded_copies κ f) (isLowerSet_Iic _)
    ((reg (min s a, min t b) (by simp)).all_copies (min_le_left _ _) κ) (isLowerSet_fewMarks ..)
    (isLowerSet_fewMarks ..) fun u hu => ?_).mono (Set.Iic_subset_Iic.2 (Prod.mk_le_mk.2 (by omega)))
  have := card_le_card (sdiff_subset : u.toLeft \ X' ⊆ _)
  have := card_le_card (sdiff_subset : u.toRight \ univ ×ˢ Y' ⊆ _)
  simp only [degree_bidegree, Set.mem_Iic, Prod.mk_le_mk] at hu
  rw [mem_truncated, mem_truncated]
  exact and_congr_right fun _ => by omega

end
end DegreeFalls.SecondExample
