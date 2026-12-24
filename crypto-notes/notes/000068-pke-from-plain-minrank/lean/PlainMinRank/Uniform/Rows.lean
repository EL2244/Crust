import PlainMinRank.Uniform.SystematicForm
import PlainMinRank.Rules.Monotone

/-!
# From families to support learning (Step 7 of Proposition 12.2)

The `i`-th rows of all members of a family form one matrix. For the top rows, the term `L R j` makes these matrices truly uniform,
so they can join the public matrices. In the other rows that term is then a combination of public matrices, and only the term
`Y j X` is left, whose matrices have one column space.
-/

noncomputable section
namespace PlainMinRank.Uniform
open Complexity Matrix Noise Tests

variable {P K top bot T : Type} {m b : ℕ}

/-- Column `j` of matrix `i` is row `i` of member `j`. -/
def byRows : (Fin b → Matrix P (Fin m) F2) →+ (P → Mat m b) := .mk' (fun E i => .of fun c j => E j i c) fun _ _ => rfl

theorem byRows_onto : Function.Surjective (byRows : _ →+ (P → Mat m b)) := fun E => ⟨fun j => .of fun i c => E i c j, rfl⟩

theorem map_byRows_right [Finite P] (r : ℕ) : (right r).map byRows = (left r : Law (P → Mat m b)) := by
  rw [left, ← law_of_onto (fun X : Mat r m => Xᵀ) fun X => ⟨Xᵀ, rfl⟩, right, law_bind, Law.bind_map]
  refine Law.bind_congr _ fun X => ?_
  rw [withLeft, ← law_comp (law_of_surjective _ byRows_onto), withRight, law_map]
  exact law_congr fun Y => funext fun i => Matrix.ext fun c j => dotProduct_comm (Y j i) fun k => X k c

variable [Fintype K] [Fintype top] [Fintype bot] [AddCommGroup T] [Module F2 T]

/-- The new public matrices: all rows of the public families, and the top rows of the noisy codeword. -/
def publicRows (x : (K → top ⊕ bot → T) × (top ⊕ bot → T)) : K × (top ⊕ bot) ⊕ top → T :=
  Sum.elim (fun c => x.1 c.1 c.2) fun h => x.2 (.inl h)

/-- The instance of support learning. Its noisy codewords are the other rows, with their secrets made uniform by `s`. -/
def rowInstance (s : bot → K × (top ⊕ bot) ⊕ top → F2) (x : (K → top ⊕ bot → T) × (top ⊕ bot → T)) :=
  (publicRows x, fun i => x.2 (.inr i) + codeword (publicRows x) (s i))

/-- Noise in systematic form gives exactly an instance of support learning. -/
theorem law_rowInstance (F : Matrix bot top F2) (r : ℕ) :
    ((unif (top → Mat m b)).bind fun B => (unif _).bind fun s =>
      (noisyCodeword K ((left r).map fun E => Sum.elim B (fun i => codeword B (F i)) + E)).map (rowInstance s)) =
      noisyCodewords (K × (top ⊕ bot) ⊕ top) (left r) := by
  classical
  -- The combination `check i` of the rows cancels the term `L R j`.
  let check (i : bot) : top ⊕ bot → F2 := Sum.elim (F i) (Pi.single i 1)
  let θ (s : K → F2) (i : bot) : K × (top ⊕ bot) ⊕ top → F2 := Sum.elim (fun c => check i c.2 * s c.1) (F i)
  have recoin (s : K → F2) (X : Mat m r) := law_of_onto
    (fun x : (top → Mat m b) × (bot → K × (top ⊕ bot) ⊕ top → F2) × (K → top ⊕ bot → Mat m b) × (top ⊕ bot → Mat r b) =>
      (publicRows (x.2.2.1, codeword x.2.2.1 s + (Sum.elim x.1 (fun i => codeword x.1 (F i)) + fun i => X * x.2.2.2 i)),
        x.2.1 + θ s, fun i => codeword x.2.2.2 (check i)))
    (fun ⟨A, s', Q⟩ => ⟨(fun h => codeword (fun k i => A (.inl (k, i))) s (.inl h) + A (.inr h), s' + θ s,
      fun k i => A (.inl (k, i)), Sum.elim 0 Q), by
        refine Prod.ext (funext fun c => ?_) (Prod.ext (add_add_cancel_right _ _) (funext fun i => ?_))
        · rcases c with c | h <;> simp [publicRows, add_add_cancel_left]
        · simp [check, codeword_sumElim]⟩)
    (by simp only [publicRows]; affine)
  have target := (unif (K → F2)).bind_congr fun s => (unif (Mat m r)).bind_congr fun X =>
    law_comp (recoin s X) fun y => (y.1, fun i => codeword y.1 (y.2.1 i) + X * y.2.2 i)
  unfold noisyCodeword noisyCodewords left withLeft
  refine Eq.trans ?_ (target.trans (by same_law))
  same_law B s' Λ s X Q
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [rowInstance, Pi.add_apply, codeword_add]
  simp only [publicRows, θ, check, codeword, Fintype.sum_sum_type, Fintype.sum_prod_type_right, Sum.elim_inl, Sum.elim_inr,
    mul_smul, ← Finset.smul_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_add,
    Finset.sum_add_distrib, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul]
  cancel_pairs

/-- **Support learning from two-sided MinRank.** Of the `p` rows, `t` become public and `v` become noisy codewords. -/
theorem supportLearning_of_twoSided {𝒟 : Tests} {ε : ℝ} {p K K' a r t v : ℕ}
    (h : 𝒟.Near ε (twoSidedMinRank p m b K a r) (unif _)) (rows : t + v ≤ p) (hK : K * (t + v) + t ≤ K') (le : a ≤ t)
    (rare : 2 ^ a / 2 ^ t ≤ ε) : 𝒟.Near ((2 * t + 1) * (3 * ε)) (supportLearning m b K' r v) (unif _) := by
  obtain ⟨e⟩ : Nonempty (Fin t ⊕ Fin v ↪ Fin p) := Function.Embedding.nonempty_of_card_le (by simpa using rows)
  rw [twoSidedMinRank_eq] at h
  have hides := HidesCode.image h _ (restrict_onto (.refl (Fin b)) e (.refl (Fin m)))
  rw [map_restrict_twoSided] at hides
  rw [supportLearning_eq]
  refine Near.more_public (K := Fin K × (Fin t ⊕ Fin v) ⊕ Fin t) (Near.mono (near_of_systematic (a := a) (ε := ε)
    (fun E => (unif _).bind fun s => (noisyCodeword (Fin K) ((left r).map fun E' => byRows E + E')).map (rowInstance s))
    (fun x => ?_) (fun F => ?_) (by simpa using le) (by simpa using rare)) (by simp)) (by simpa using hK)
  · refine (Near.unif_process ((hides.plus (.pure x)).image byRows byRows_onto) (unif _) rowInstance (fun s y => ?_)
      (by unfold rowInstance publicRows; affine)).congr ?_ rfl
    · have (Y : _) : publicRows (fun k i => y.1 (.inl (k, i)), Sum.elim (fun h => y.1 (.inr h)) Y) = y.1 := by
        ext1 (_ | _) <;> rfl
      exact ⟨(fun k i => y.1 (.inl (k, i)), Sum.elim (fun h => y.1 (.inr h)) fun i => y.2 i + codeword y.1 (s i)), by
        simp only [rowInstance, this, Sum.elim_inr, add_add_cancel_right]⟩
    · rw [← map_byRows_right]
      unfold noisyCodeword twoSided plus
      same_law s Λ s' E E'
      simp only [map_add, add_right_comm (byRows E)]
  · rw [← law_rowInstance F, withLeft, ← law_of_surjective _ (byRows_onto (P := Fin t)), law_bind, law_bind]
    have (R : Fin b → Mat t m) :
        byRows (fun j => fromRows 1 F * R j) = Sum.elim (byRows R) fun i => codeword (byRows R) (F i) := by
      simp only [fromRows_mul, Matrix.one_mul]
      ext (i | i) c j
      · rfl
      · exact (Matrix.sum_apply c j Finset.univ fun h => F i h • byRows R h).symm
    simp only [this]

end PlainMinRank.Uniform
