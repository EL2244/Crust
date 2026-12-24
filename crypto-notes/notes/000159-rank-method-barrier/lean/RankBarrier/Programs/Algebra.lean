import RankBarrier.Tools.RankRatio
import Shared.Algebra.MvPolynomial.Homogeneous

/-!
# Sums and products of branching programs

A program with several sources and sinks computes a matrix of forms. Programs multiply at no cost in width, and add at the
cost of adding their widths.
-/

namespace RankBarrier

open Matrix MvPolynomial

variable {F σ α α' β β' ι : Type} [Field F] {w w' e e' d : ℕ}

/-- `T` is a product of `e ≥ 1` matrices of linear forms, in which every inner dimension is at most `w`. -/
inductive IsProgram {β : Type} (w : ℕ) : ℕ → ∀ {α : Type}, Matrix α β (MvPolynomial σ F) → Prop
  | layer {α : Type} {M : Matrix α β (MvPolynomial σ F)} : IsLinear M → IsProgram w 1 M
  | cons {α ι : Type} [Fintype ι] {e : ℕ} {M : Matrix α ι (MvPolynomial σ F)} {T : Matrix ι β (MvPolynomial σ F)} :
    Fintype.card ι ≤ w → IsLinear M → IsProgram w e T → IsProgram w (e + 1) (M * T)

variable {M T T' : Matrix α β (MvPolynomial σ F)}

theorem IsLinear.zero : IsLinear (0 : Matrix α β (MvPolynomial σ F)) := fun _ _ => isHomogeneous_zero _ _ 1

theorem IsLinear.neg (h : IsLinear M) : IsLinear (-M) := fun i j => (h i j).neg

theorem IsLinear.scalar [DecidableEq α] {ℓ : MvPolynomial σ F} (h : IsHomogeneous ℓ 1) :
    IsLinear (ℓ • 1 : Matrix α α (MvPolynomial σ F)) := fun i j => by
  by_cases e : i = j <;> simp [e, h, isHomogeneous_zero]

theorem IsLinear.fromBlocks {B : Matrix α β' (MvPolynomial σ F)} {C : Matrix α' β (MvPolynomial σ F)}
    {D : Matrix α' β' (MvPolynomial σ F)} (hM : IsLinear M) (hB : IsLinear B) (hC : IsLinear C) (hD : IsLinear D) :
    IsLinear (fromBlocks M B C D) :=
  Sum.rec (fun i => Sum.rec (hM i) (hB i)) fun i => Sum.rec (hC i) (hD i)

theorem IsLinear.const_mul [Fintype α] (h : IsLinear M) (P : Matrix α' α F) : IsLinear (P.map (C (σ := σ)) * M) :=
  fun _ j => IsHomogeneous.sum _ _ _ fun k _ => (h k j).C_mul _

theorem IsLinear.mul_const [Fintype β] (h : IsLinear M) (Q : Matrix β β' F) : IsLinear (M * Q.map (C (σ := σ))) :=
  fun i _ => IsHomogeneous.sum _ _ _ fun k _ => (h i k).mul (isHomogeneous_C _ _)

namespace IsProgram

theorem mono (h : IsProgram w e T) (le : w ≤ w') : IsProgram w' e T := by
  induction h with
  | layer hM => exact layer hM
  | cons card hM _ ih => exact cons (card.trans le) hM ih

theorem isHomogeneous (h : IsProgram w e T) : ∀ i j, IsHomogeneous (T i j) e := by
  induction h with
  | layer hM => exact hM
  | cons _ hM _ ih => exact fun i j => IsHomogeneous.sum _ _ _ fun k _ => add_comm 1 _ ▸ (hM i k).mul (ih k j)

theorem zero (he : 1 ≤ e) : IsProgram w e (0 : Matrix α β (MvPolynomial σ F)) := by
  induction e, he using Nat.le_induction generalizing α with
  | base => exact layer .zero
  | succ e _ ih =>
    simpa using cons (M := (0 : Matrix α (Fin 0) (MvPolynomial σ F))) (by simp) .zero ih

theorem smul (h : IsProgram w e T) (c : F) : IsProgram w e (c • T) := by
  cases h with
  | layer hM => exact layer fun i j => (hM i j).smul c
  | cons card hM hT => rw [← Matrix.smul_mul]; exact cons card (fun i j => (hM i j).smul c) hT

theorem const_mul [Fintype α] (h : IsProgram w e T) (P : Matrix α' α F) : IsProgram w e (P.map (C (σ := σ)) * T) := by
  cases h with
  | layer hM => exact layer (hM.const_mul P)
  | cons card hM hT => rw [← Matrix.mul_assoc]; exact cons card (hM.const_mul P) hT

theorem submatrix (h : IsProgram w e T) (r : α' → α) (c : β' → β) : IsProgram w e (T.submatrix r c) := by
  induction h generalizing α' with
  | layer hM => exact layer fun _ _ => hM _ _
  | @cons _ _ _ _ M _ card hM _ ih => exact cons (M := M.submatrix r id) card (fun _ _ => hM _ _) (ih id)

theorem mul [Fintype β] {T' : Matrix β β' (MvPolynomial σ F)} (h : IsProgram w e T) (h' : IsProgram w e' T')
    (card : Fintype.card β ≤ w) : IsProgram w (e + e') (T * T') := by
  induction h with
  | layer hM => exact add_comm e' 1 ▸ cons card hM h'
  | cons card' hM _ ih => rw [Matrix.mul_assoc, Nat.add_right_comm]; exact cons card' hM ih

/-- To add two programs, place their first layers side by side and the rest above one another. -/
theorem add (h : IsProgram w e T) (h' : IsProgram w' e T') : IsProgram (w + w') e (T + T') := by
  classical
  induction e generalizing α with
  | zero => cases h
  | succ e ih =>
    rcases h with hM | @⟨_, ι, _, _, M, T, card, hM, hT⟩ <;>
      rcases h' with hM' | @⟨_, ι', _, _, M', T', card', hM', hT'⟩
    · exact layer fun i j => (hM i j).add (hM' i j)
    · cases hT'
    · cases hT
    · have stacked := ih (hT.const_mul (fromRows (1 : Matrix ι ι F) (0 : Matrix ι' ι F)))
        (hT'.const_mul (fromRows (0 : Matrix ι ι' F) (1 : Matrix ι' ι' F)))
      rw [← fromCols_mul_fromRows]
      refine cons (by simpa using add_le_add card card') (fun i => Sum.rec (hM i) (hM' i)) ?_
      convert stacked
      refine Matrix.ext fun i j => ?_
      cases i <;> simp [Matrix.mul_apply, Matrix.one_apply, apply_ite C]

/-- The matrices of a program can be padded to the same square size. -/
theorem exists_square (_ : Fintype α) [Fintype β] (h : IsProgram w e T) (P : Matrix (Fin w) α F) (Q : Matrix β (Fin w) F) :
    ∃ layers : List (Matrix (Fin w) (Fin w) (MvPolynomial σ F)),
      layers.length = e ∧ (∀ M ∈ layers, IsLinear M) ∧ layers.prod = P.map (C (σ := σ)) * T * Q.map (C (σ := σ)) := by
  classical
  induction h with
  | layer hM => exact ⟨[_], rfl, List.forall_mem_singleton.2 ((hM.const_mul P).mul_const Q), List.prod_singleton⟩
  | @cons _ ι _ _ M T card hM _ ih =>
    obtain ⟨E', E, one⟩ := rank_le_iff_exists_mul.1 ((rank_le_card_width (1 : Matrix ι ι F)).trans card)
    obtain ⟨layers, length, linear, prod⟩ := ih ‹_› E
    refine ⟨_ :: layers, by simp [length], List.forall_mem_cons.2 ⟨(hM.const_mul P).mul_const E', linear⟩, ?_⟩
    have : E'.map (C (σ := σ)) * E.map (C (σ := σ)) = 1 := by
      rw [← Matrix.map_mul, ← one, Matrix.map_one _ C.map_zero C.map_one]
    simp only [List.prod_cons, prod, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E'.map _), this, Matrix.one_mul]

/-- Any entry can then be moved to the corner. -/
theorem exists_corner [NeZero w] (h : IsProgram w e T) (i : α) (j : β) :
    ∃ layers : List (Matrix (Fin w) (Fin w) (MvPolynomial σ F)),
      layers.length = e ∧ (∀ M ∈ layers, IsLinear M) ∧ layers.prod 0 0 = T i j := by
  obtain ⟨layers, length, linear, prod⟩ :=
    (h.submatrix (fun _ : Unit => i) fun _ : Unit => j).exists_square inferInstance (.of fun _ _ => 1) (.of fun _ _ => 1)
  exact ⟨layers, length, linear, by simp [prod, Matrix.mul_apply]⟩

theorem hasProgram (h : IsProgram w e T) (hw : 0 < w) (i : α) (j : β) : HasProgram e w (T i j) :=
  have : NeZero w := ⟨hw.ne'⟩
  let ⟨layers, rest⟩ := h.exists_corner i j
  ⟨w, layers, 0, 0, le_rfl, rest⟩

theorem of_layers : ∀ {layers : List (Matrix (Fin w) (Fin w) (MvPolynomial σ F))}, 1 ≤ layers.length →
    (∀ M ∈ layers, IsLinear M) → IsProgram w layers.length layers.prod
  | [M], _, linear => by simpa using layer (linear M (by simp))
  | M :: M' :: rest, _, linear =>
    cons (by simp) (linear M (by simp)) (of_layers (layers := M' :: rest) (by simp) (List.forall_mem_cons.1 linear).2)

end IsProgram

/-! ## Programs for single forms -/

namespace HasProgram

variable {f g : MvPolynomial σ F} {s t k : ℝ}

theorem mono (h : HasProgram d s f) (le : s ≤ t) : HasProgram d t f :=
  let ⟨k, layers, i, j, width, rest⟩ := h
  ⟨k, layers, i, j, width.trans le, rest⟩

theorem exists_isProgram (h : HasProgram d s f) (hd : 1 ≤ d) :
    ∃ w : ℕ, 0 < w ∧ w ≤ s ∧ IsProgram w d (.of fun _ _ : Unit => f) := by
  obtain ⟨w, layers, i, j, width, rfl, linear, rfl⟩ := h
  exact ⟨w, i.pos, width, (IsProgram.of_layers hd linear).submatrix (fun _ => i) fun _ => j⟩

theorem isHomogeneous (h : HasProgram d s f) (hd : 1 ≤ d) : IsHomogeneous f d :=
  let ⟨_, _, _, program⟩ := h.exists_isProgram hd
  program.isHomogeneous () ()

theorem smul (h : HasProgram d s f) (hd : 1 ≤ d) (c : F) : HasProgram d s (c • f) :=
  let ⟨_, pos, le, program⟩ := h.exists_isProgram hd
  ((program.smul c).hasProgram pos () ()).mono le

/-- A sum of `k` forms of width `s` has width `ks`. -/
theorem of_mem_sums (hf : f ∈ sums k {g | HasProgram d s g}) (hd : 1 ≤ d) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    HasProgram d (k * s) f := by
  obtain ⟨j, hj, w, le, program⟩ := sums_induction (zero_le_one.trans hk) (hf := hf)
    (P := fun j f => ∃ w : ℕ, w ≤ j * s ∧ IsProgram w d (.of fun _ _ : Unit => f)) ⟨0, by simp, .zero hd⟩
    fun j f g hg ⟨w, le, program⟩ =>
      let ⟨w', _, le', program'⟩ := exists_isProgram hg hd
      ⟨w' + w, by push_cast; linarith, program'.add program⟩
  refine ((program.mono (le_max_left w 1)).hasProgram (by omega) () ()).mono ?_
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (le.trans (by gcongr)) (one_le_mul_of_one_le_of_one_le hk hs)

end HasProgram

end RankBarrier
