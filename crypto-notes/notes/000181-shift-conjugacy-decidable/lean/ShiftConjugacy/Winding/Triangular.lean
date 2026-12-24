import ShiftConjugacy.Obstruction
import ShiftConjugacy.Winding.Locality
/-!
# Adding and removing vertices

The base point of an orbit is chosen by the numbers of its vertices, so the residues of an equivalence depend on how the
two graphs are numbered. `HasResidue` makes the numberings explicit. If the old vertices keep their numbers, adding
sources or sinks has no residue. Removing a nilpotent block, whose cycles cancel by their signs, may have residues, but
they depend on that block alone.
-/
namespace ShiftConjugacy.SignGyration
open Finset Matrix
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- R is an equivalence, and has the residues `v` when `a` and `b` number the vertices. A change of numbering is the
step (I, A). -/
structure HasResidue (a : ι ↪ ℕ) (b : κ ↪ ℕ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ)
    (v : ∀ k, ZMod k) : Prop where
  equiv : IsEquivalence A B R
  eq : stepClass a (number ι) 1 A + residue A B R = v + stepClass b (number κ) 1 B

variable {a : ι ↪ ℕ} {b : κ ↪ ℕ} {c : μ ↪ ℕ} {A A' : Matrix ι ι ℤ} {B B' : Matrix κ κ ℤ} {C : Matrix μ μ ℤ}
  {R : Matrix ι κ ℤ} {R' : Matrix κ μ ℤ} {v w : ∀ k, ZMod k}

theorem exists_hasResidue (a : ι ↪ ℕ) (b : κ ↪ ℕ) (h : IsEquivalence A B R) : ∃ v, HasResidue a b A B R v :=
  ⟨_, h, (sub_add_cancel ..).symm⟩

theorem intertwine_mul (h : A * R = R * B) (h' : B * R' = R' * C) : A * (R * R') = R * R' * C := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- The left and right inverses of an equivalence may be found separately. -/
theorem isEquivalence_of_inverses {S S' : Matrix κ ι ℤ} {l l' : ℕ} (hR : A * R = R * B) (hS : B * S = S * A)
    (right : R * S = A ^ l) (left : S' * R = B ^ l') : IsEquivalence A B R := by
  refine ⟨B ^ l' * S, l' + l, hR, intertwine_mul (pow_mul_comm' ..).symm hS, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← pow_intertwine hR, Matrix.mul_assoc, right, pow_add]
  · rw [pow_add, ← left, Matrix.mul_assoc S', right, Matrix.mul_assoc, pow_intertwine hR, Matrix.mul_assoc]

namespace HasResidue

theorem unique (h : HasResidue a b A B R v) (h' : HasResidue a b A B R w) : v = w :=
  add_right_cancel (h.eq.symm.trans h'.eq)

theorem trans (h : HasResidue a b A B R v) (h' : HasResidue b c B C R' w) : HasResidue a c A C (R * R') (v + w) :=
  ⟨h.equiv.trans h'.equiv, by rw [residue_mul h.equiv h'.equiv, ← add_assoc, h.eq, add_assoc, h'.eq, add_assoc]⟩

theorem step (a : ι ↪ ℕ) (b : κ ↪ ℕ) {S : Matrix κ ι ℤ} (hA : R * S = A) (hB : S * R = B) :
    HasResidue a b A B R (stepClass a b R S) := by
  subst hA hB
  have one := stepClass_triangle a (number ι) (number κ) 1 R S
  have other := stepClass_triangle a b (number κ) R 1 S
  simp only [Matrix.one_mul, Matrix.mul_one] at one other
  exact ⟨⟨S, 1, .step R S⟩, by rw [residue_step, ← one, other]⟩

theorem renumber (a a' : ι ↪ ℕ) (A : Matrix ι ι ℤ) : HasResidue a a' A A 1 (stepClass a a' 1 A) :=
  step a a' (one_mul A) (mul_one A)

theorem one (a : ι ↪ ℕ) (A : Matrix ι ι ℤ) : HasResidue a a A A 1 0 := stepClass_one a A ▸ renumber a a A

theorem pow (h : HasResidue a a A A A v) (n : ℕ) : HasResidue a a A A (A ^ n) (n • v) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one a A
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.trans h

/-- A factor without residues can be cancelled. -/
theorem cancel (h : HasResidue a c A C (R * R') v) (h' : HasResidue b c B C R' 0) (hR : A * R = R * B) :
    HasResidue a b A B R v := by
  obtain ⟨S, l, e⟩ := h.equiv
  obtain ⟨S', l', e'⟩ := h'.equiv
  have hS := intertwine_mul e'.AR e.BS
  obtain ⟨w, hw⟩ := exists_hasResidue a b (isEquivalence_of_inverses (S' := B ^ l' * (R' * S)) (l' := l + l') hR hS
    ((Matrix.mul_assoc ..).symm.trans e.RS) (calc
      _ = R' * (S * (R * R')) * S' := by
        rw [Matrix.mul_assoc, pow_intertwine (intertwine_mul hS hR), ← e'.RS]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e.SR, ← pow_intertwine e'.AR, Matrix.mul_assoc, e'.RS, pow_add]))
  rwa [h.unique (hw.trans h'), add_zero]

end HasResidue

/-! ## Sources and sinks -/

/-- The matrix that embeds the vertices along `e`. Its transpose forgets the other vertices. -/
def inclusion {ι K : Type} [Zero K] [One K] (e : ι → κ) : Matrix ι κ K := of fun i j => if e i = j then 1 else 0

@[simp] theorem inclusion_mul {ι μ K : Type} [Semiring K] (e : ι → κ) (X : Matrix κ μ K) :
    inclusion e * X = X.submatrix e id := by
  ext i j; simp [inclusion, Matrix.mul_apply]

@[simp] theorem mul_transpose_inclusion {ι μ K : Type} [Semiring K] (e : ι → κ) (X : Matrix μ κ K) :
    X * (inclusion e)ᵀ = X.submatrix id e := by
  ext i j; simp [inclusion, Matrix.mul_apply]

omit [Fintype κ] in
theorem transpose_inclusion_mul {e : ι ↪ κ} (h : ∀ i ∉ Set.range e, ∀ j, B i j = 0) :
    (inclusion e)ᵀ * B.submatrix e id = B := by
  ext i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi; simp [inclusion, Matrix.mul_apply]
  · simp [inclusion, Matrix.mul_apply, h i hi, not_exists.1 hi]

/-- Removing vertices that no edge leaves has no residue. -/
theorem hasResidue_sinks (b : κ ↪ ℕ) (e : ι ↪ κ) (h : ∀ i ∉ Set.range e, ∀ j, B i j = 0) :
    HasResidue b (e.trans b) B (B.submatrix e e) (inclusion e)ᵀ 0 := by
  have step := HasResidue.step b (e.trans b) (transpose_inclusion_mul h) (mul_transpose_inclusion ..)
  have identity : (inclusion e)ᵀ.submatrix e (Function.Embedding.refl ι) = (1 : Matrix ι ι ℤ) := by
    ext i j; simp [inclusion, Matrix.one_apply, eq_comm]
  have numbers : (Function.Embedding.refl ι).trans (e.trans b) = e.trans b := rfl
  rwa [stepClass_submatrix e (.refl ι), identity, numbers, stepClass_one] at step
  exact fun j u v w s => ⟨⟨v s, by simpa [inclusion] using w.first s⟩, v s, rfl⟩

/-- Adding vertices that no edge enters has no residue. -/
theorem hasResidue_sources (b : κ ↪ ℕ) (e : ι ↪ κ) (h : ∀ j ∉ Set.range e, ∀ i, B i j = 0) :
    HasResidue (e.trans b) b (B.submatrix e e) B (inclusion e) 0 := by
  have step := HasResidue.step (e.trans b) b (B := B) (inclusion_mul e (B.submatrix id e))
    (by simpa using congrArg transpose (transpose_inclusion_mul (B := Bᵀ) h))
  have identity : (inclusion e).submatrix (Function.Embedding.refl ι) e = (1 : Matrix ι ι ℤ) := by
    ext i j; simp [inclusion, Matrix.one_apply]
  have numbers : (Function.Embedding.refl ι).trans (e.trans b) = e.trans b := rfl
  rwa [stepClass_submatrix (.refl ι) e, identity, numbers, stepClass_one] at step
  exact fun j u v w s => ⟨⟨u s, rfl⟩, u s, by simpa [inclusion] using w.first s⟩

/-- An acyclic graph that leads into the given one can be added a vertex at a time. -/
theorem hasResidue_acyclic (b : κ ↪ ℕ) (e : ι ↪ κ) (level : κ → ℕ)
    (h : ∀ j ∉ Set.range e, ∀ i, B i j ≠ 0 → i ∉ Set.range e ∧ level i < level j) :
    HasResidue (e.trans b) b (B.submatrix e e) B (inclusion e) 0 := by
  induction n : Fintype.card κ using Nat.strong_induction_on generalizing κ with
  | _ N ih =>
    by_cases all : ∀ j, j ∈ Set.range e
    · exact hasResidue_sources b e fun j hj => absurd (all j) hj
    obtain ⟨z, hz, least⟩ := Set.exists_min_image {j | j ∉ Set.range e} level (Set.toFinite _) (not_forall.1 all)
    let f := Function.Embedding.subtype (· ≠ z)
    let e' : ι ↪ {j // j ≠ z} := ⟨fun i => ⟨e i, fun h => hz ⟨i, h⟩⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
    have range (j : {j // j ≠ z}) : j ∈ Set.range e' ↔ j.1 ∈ Set.range e := exists_congr fun _ => Subtype.ext_iff
    have first := ih _ (n ▸ Fintype.card_subtype_lt (p := (· ≠ z)) (not_not.2 rfl)) (B := B.submatrix f f)
      (f.trans b) e' (level ∘ f) (fun j hj i => by rw [range] at hj ⊢; exact h j hj i) rfl
    have := first.trans (hasResidue_sources b f fun j hj i => by
      obtain rfl : j = z := not_not.1 fun ne => hj ⟨⟨j, ne⟩, rfl⟩
      exact not_not.1 fun ne => (h j hz i ne).2.not_ge (least i (h j hz i ne).1))
    rwa [inclusion_mul, add_zero] at this

/-! ## A nilpotent block -/

omit [DecidableEq ι] in
theorem exists_inOrder (a : ι ↪ ℕ) (κ : Type) [Fintype κ] : ∃ a' : ι ⊕ κ ↪ ℕ, InOrder a' ∧ .trans .inl a' = a := by
  have lt i j : a i < univ.sup a + 1 + number κ j := by have := le_sup (f := a) (mem_univ i); omega
  exact ⟨⟨Sum.elim a (univ.sup a + 1 + number κ ·),
    a.injective.sumElim (fun _ _ h => (number κ).injective (Nat.add_left_cancel h)) fun i j => (lt i j).ne⟩, lt, rfl⟩

/-- Steps on the second block extend to the whole matrix, with the same residues. -/
theorem hasResidue_second_block (h : SignedSteps B C R') {b : ι ⊕ κ ↪ ℕ} {c : ι ⊕ μ ↪ ℕ}
    (hb : InOrder b) (hc : InOrder c)
    (same : Function.Embedding.trans .inl b = .trans .inl c) : ∃ v, ∀ (A : Matrix ι ι ℤ) X,
      HasResidue b c (fromBlocks A X 0 B) (fromBlocks A (X * R') 0 C) (fromBlocks 1 0 0 R') v := by
  induction h with
  | @step _ _ _ _ _ _ _ _ R S _ _ hB hC =>
    refine ⟨stepClass (.trans .inr b) (.trans .inr c) R S, fun A X => ?_⟩
    convert HasResidue.step b c (R := fromBlocks 1 0 0 R) (S := fromBlocks A X 0 S) rfl rfl using 1
    · simp [fromBlocks_multiply, hB]
    · simp [fromBlocks_multiply, hC]
    · rw [stepClass_fromBlocks hb hc, same, stepClass_one, zero_add]
  | @trans _ ρ _ _ _ _ _ _ _ _ _ _ R _ _ _ ih ih' =>
    obtain ⟨m, hm, e⟩ := exists_inOrder (.trans .inl b) ρ
    obtain ⟨v, hv⟩ := ih hb hm e.symm
    obtain ⟨w, hw⟩ := ih' hm hc (e.trans same)
    exact ⟨v + w, fun A X => by simpa [fromBlocks_multiply, Matrix.mul_assoc] using (hv A X).trans (hw A (X * R))⟩

/-- A nilpotent second block Z is removed by steps that do not depend on the rest of the matrix. -/
theorem hasResidue_nilpotent_block {Z : Matrix μ μ ℤ} {l : ℕ} (nilpotent : Z ^ l = 0) {b : ι ⊕ μ ↪ ℕ} (hb : InOrder b) :
    ∃ v, ∀ (A : Matrix ι ι ℤ) X, HasResidue b (.trans .inl b) (fromBlocks A X 0 Z) A (inclusion Sum.inl)ᵀ v := by
  have empty : IsEquivalence Z (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 :=
    ⟨0, l, by simp, by simp, by simp [nilpotent], Matrix.ext fun i => i.elim0⟩
  obtain ⟨c, hc, same⟩ := exists_inOrder (.trans .inl b) (Fin 0)
  obtain ⟨v, steps⟩ := hasResidue_second_block empty.signedSteps hb hc same.symm
  refine ⟨v, fun A X => ?_⟩
  have both := (steps A X).trans (hasResidue_sinks c .inl (by simp))
  rw [same, add_zero, mul_transpose_inclusion] at both
  convert both using 1
  · rfl
  · ext (i | i) j <;> simp [inclusion, Matrix.one_apply, eq_comm]

section
variable {e : ι ↪ κ}

/-- The vertices that are removed. -/
abbrev Outside (e : ι ↪ κ) := {j // j ∉ Set.range e}

/-- All the vertices, with the removed ones listed last. -/
def outsideLast (e : ι ↪ κ) : ι ⊕ Outside e ↪ κ :=
  ⟨Sum.elim e Subtype.val, e.injective.sumElim Subtype.val_injective fun i j h => j.2 ⟨i, h⟩⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mem_range_outsideLast (j : κ) : j ∈ Set.range (outsideLast e) := by
  by_cases hj : j ∈ Set.range e
  exacts [hj.elim fun i h => ⟨.inl i, h⟩, ⟨.inr ⟨j, hj⟩, rfl⟩]

/-- If forgetting some vertices takes B to A, then B is block triangular. -/
theorem submatrix_outsideLast (h : B * (inclusion e)ᵀ = (inclusion e)ᵀ * A) :
    B.submatrix (outsideLast e) (outsideLast e) =
      fromBlocks A (B.submatrix e Subtype.val) 0 (B.submatrix Subtype.val Subtype.val) := by
  rw [mul_transpose_inclusion] at h
  ext (i | i) (j | j)
  · show B (e i) (e j) = A i j
    simpa [inclusion, Matrix.mul_apply] using congrFun₂ h (e i) j
  · rfl
  · show B i.1 (e j) = 0
    simpa [inclusion, Matrix.mul_apply, not_exists.1 i.2] using congrFun₂ h i.1 j
  · rfl

/-- If this is an equivalence, the forgotten block is nilpotent. -/
theorem nilpotent_outside (h : IsEquivalence B A (inclusion e)ᵀ) :
    ∃ l : ℕ, (B.submatrix Subtype.val Subtype.val : Matrix (Outside e) (Outside e) ℤ) ^ l = 0 := by
  obtain ⟨S, l, h⟩ := h
  have corner : (B.submatrix Subtype.val Subtype.val : Matrix (Outside e) (Outside e) ℤ) * inclusion Sum.inr =
      inclusion Sum.inr * B.submatrix (outsideLast e) (outsideLast e) := by
    rw [submatrix_outsideLast h.AR]; ext i (j | j) <;> simp [inclusion, Matrix.mul_apply]
  have reorder := hasResidue_sources (B := B) (number κ) (outsideLast e) fun j hj => absurd (mem_range_outsideLast j) hj
  have rows : (inclusion (outsideLast e)).submatrix Sum.inr id = (inclusion Subtype.val : Matrix (Outside e) κ ℤ) := rfl
  -- The outside rows of B^l = R S are zero.
  have power := pow_intertwine (intertwine_mul corner reorder.equiv.AR) l
  rw [inclusion_mul, ← h.RS, rows, inclusion_mul] at power
  refine ⟨l, Matrix.ext fun i j => ?_⟩
  simpa [inclusion, Matrix.mul_apply, not_exists.1 i.2, Subtype.val_inj] using congrFun₂ power i j.1

/-- **The residues of removing a nilpotent block, numbered last, depend only on that block.** -/
theorem HasResidue.of_same_block (h : HasResidue b (e.trans b) B A (inclusion e)ᵀ v)
    (last : ∀ i, ∀ j ∉ Set.range e, b (e i) < b j) (hB' : B' * (inclusion e)ᵀ = (inclusion e)ᵀ * A')
    (same : ∀ i ∉ Set.range e, ∀ j ∉ Set.range e, B' i j = B i j) :
    HasResidue b (e.trans b) B' A' (inclusion e)ᵀ v := by
  obtain ⟨l, nilpotent⟩ := nilpotent_outside h.equiv
  obtain ⟨w, remove⟩ := hasResidue_nilpotent_block nilpotent (b := (outsideLast e).trans b) fun i j => last i _ j.2
  have always {A' : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (hB' : B' * (inclusion e)ᵀ = (inclusion e)ᵀ * A')
      (same : ∀ i ∉ Set.range e, ∀ j ∉ Set.range e, B' i j = B i j) :
      HasResidue b (e.trans b) B' A' (inclusion e)ᵀ w := by
    have reorder := hasResidue_sinks (B := B') b (outsideLast e) fun j hj => absurd (mem_range_outsideLast j) hj
    have block : (B'.submatrix Subtype.val Subtype.val : Matrix (Outside e) (Outside e) ℤ) =
      B.submatrix Subtype.val Subtype.val := Matrix.ext fun i j => same _ i.2 _ j.2
    rw [submatrix_outsideLast hB', block] at reorder
    have both := reorder.trans (remove A' _)
    rwa [zero_add, mul_transpose_inclusion] at both
  rw [h.unique (always h.equiv.AR fun _ _ _ _ => rfl)]
  exact always hB' same

end

end ShiftConjugacy.SignGyration
