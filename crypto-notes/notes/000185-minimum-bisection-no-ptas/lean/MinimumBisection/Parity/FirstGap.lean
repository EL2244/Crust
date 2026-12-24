import MinimumBisection.Parity.First

/-!
# The gap of the first system (Lemma 7.4(c) and (d))

We first work out how each test treats an assignment whose blocks are affine. The honest assignment is of this form.
Any other assignment is close to one, or pays for the distance in the affine test.
-/

noncomputable section

namespace MinimumBisection

open Finset
open Complexity (F2.eq_zero_or_one)

section Blocks
variable {X V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The assignment whose block at `x` is the affine function `y x + b x`. -/
def affineBlocks (y : X → Form (Quad V)) (b : X → ZMod 2) (u : X × Quad V) : ZMod 2 := y u.1 u.2 + b u.1

/-- The honest value of the variable `(x, p)` is `p (f x)`. -/
def honest (f : X → V) (u : X × Quad V) : ZMod 2 := u.2.1 (f u.1)

theorem honest_eq (f : X → V) : honest f = affineBlocks (fun x => ev (f x)) 0 := funext fun _ => (add_zero _).symm

/-- The honest bits for `p` and `p + 1` are opposite. -/
theorem honest_balanced [Fintype (X × Quad V)] (f : X → V) : Balanced (honest f) :=
  card_equiv ((Equiv.refl X).prodCongr (Equiv.addRight 1)) fun u => by
    simp only [mem_filter, mem_univ, true_and]
    exact add_eq_right.symm

private theorem two_reads (y : Form (Quad V)) (b : ZMod 2) (p r : Quad V) : y p + b + (y (p + r) + b) = y r := by
  rw [map_add]
  linear_combination CharTwo.add_self_eq_zero (y p + b)

private theorem ne_zero_iff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide

private theorem violates_four {U : Type} (A : U → ZMod 2) (a b c d : U) :
    Violates A ⟨![a, b, c, d], 0⟩ ↔ A a + A b + A c + A d = 1 := by
  rw [Violates, Fin.sum_univ_four, ← ne_zero_iff]
  rfl

variable (y : X → Form (Quad V)) (b : X → ZMod 2)

private theorem violates_pair (x : X) (p r : Quad V) (a : ZMod 2) :
    Violates (affineBlocks y b) ⟨![(x, p), (x, p + r)], a⟩ ↔ y x r ≠ a := by
  rw [Violates, Fin.sum_univ_two, ← two_reads (y x) (b x) p r]
  rfl

variable [Finite X] [Nonempty X] [Finite V]

theorem pr_affineTest_affineBlocks : (affineTest X V).pr (Violates (affineBlocks y b)) = 0 := by
  have bits : ∀ u v w b : ZMod 2, ¬u + b + (v + b) + (w + b) + (u + v + w + b) = 1 := by decide
  simp only [pr_affineTest, violates_four, affineBlocks, map_add, bits, Law.pr_false, Law.ex_const]

theorem pr_complementTest : (complementTest X V).pr (Violates (affineBlocks y b)) = (unif X).pr fun x => y x 1 ≠ 1 :=
  Law.ex_congr _ fun x => (Law.pr_congr _ fun p => violates_pair y b x p 1 1).trans (Law.ex_const ..)

theorem pr_productTest : (productTest X V).pr (Violates (affineBlocks y b)) = (unif X).ex fun x => onProducts (y x) :=
  Law.ex_congr _ fun x => Law.ex_congr _ fun l => Law.ex_congr _ fun l' =>
    (Law.pr_congr _ fun p => (violates_pair y b x p (Aff.times l l') 0).trans (ne_zero_iff _)).trans (Law.ex_const ..)

/-- An assignment fails the affine test with probability at least its distance from one with affine blocks. -/
theorem exists_affineBlocks_close (A : X × Quad V → ZMod 2) :
    ∃ y b, ((unif _).pr fun u => A u ≠ affineBlocks y b u) ≤ (affineTest X V).pr (Violates A) := by
  choose y b close using fun x => exists_affine_close fun p => A (x, p)
  exact ⟨y, b, by simp only [pr_unif_prod, pr_affineTest, violates_four]; exact Law.ex_mono _ close⟩

/-- The complement and product tests penalize the blocks that do not encode any symbol. -/
theorem penalty_of_invalid_blocks : 22 + 11 * (unif X).pr (fun x => ¬∃ z, y x = ev z) ≤
    33 * (complementTest X V).pr (Violates (affineBlocks y b)) + 88 * (productTest X V).pr (Violates (affineBlocks y b)) := by
  classical
  have block (x : X) : 22 + 11 * (if ¬∃ z, y x = ev z then 1 else 0) ≤
      33 * (if y x 1 ≠ 1 then 1 else 0) + 88 * onProducts (y x) := by
    have nonneg : 0 ≤ onProducts (y x) := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
    by_cases one : y x 1 ≠ 1
    · rw [ite_eq_left one]
      split_ifs <;> linarith
    rw [ite_eq_right one]
    by_cases valid : ∃ z, y x = ev z
    · rw [ite_eq_right (not_not.2 valid), valid.choose_spec, onProducts_ev]
      norm_num
    · rw [ite_eq_left valid]
      linarith [le_onProducts (fun zero => one (by simp [zero])) valid]
  have := (unif X).ex_mono block
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul] at this
  rwa [pr_complementTest, pr_productTest, Law.pr_eq, Law.pr_eq]

end Blocks

variable {F X : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  {S : Law (QuadraticConstraint F X)} {y : X → Form (Quad (Fin 4 → F))} {f : X → Fin 4 → F}

omit [Fintype F] in
theorem violates_valuesEquation (b : X → ZMod 2) {x : Fin 11 → X} (valid : ∀ i, y (x i) = ev (f (x i))) (r p) :
    Violates (affineBlocks y b) (valuesEquation x r p) ↔ ∑ i, (r i).1 (f (x i)) = 1 := by
  have value (i : Fin 11) : ∑ c, affineBlocks y b (x i, p i + ![0, nonzero (r i)] c) =
      (r i).1 (f (x i)) + correction (r i) := calc
    _ = y (x i) (nonzero (r i)) := by rw [Fin.sum_univ_two, ← two_reads _ (b (x i)) (p i)]; simp [affineBlocks]
    _ = _ := by unfold nonzero correction; split_ifs with h <;> simp [valid, h]
  rw [valuesEquation, violates_ofTable, sum_congr rfl fun i _ => value i, sum_add_distrib, ← ne_zero_iff]
  exact not_congr add_eq_right

open Classical in
/-- If the blocks of a constraint encode symbols, its test fails never or half of the time, as the symbols satisfy the
constraint or not. -/
theorem pr_constraintTest_pure (b : X → ZMod 2) {s : QuadraticConstraint F X}
    (valid : ∀ i, y (s.point i) = ev (f (s.point i))) :
    (constraintTest (.pure s)).pr (Violates (affineBlocks y b)) = if s.Holds f then 0 else 1 / 2 := by
  let value : F := ∑ i, (s.Q i).1 (f (s.point i))
  let bit : Form F := Algebra.traceForm (ZMod 2) F value
  have reads (c : F) : ∑ i, (traceBit c (s.Q i)).1 (f (s.point i)) = bit c := by
    simp only [traceBit, ← map_sum, ← mul_sum]
    exact congrArg _ (mul_comm ..)
  have : (constraintTest (.pure s)).pr (Violates (affineBlocks y b)) = (unif F).pr fun c => bit c = 1 :=
    (unif F).ex_congr fun c =>
      (Law.pr_congr _ fun p => (violates_valuesEquation b valid _ p).trans (by rw [reads])).trans (Law.ex_const ..)
  rw [this]
  split_ifs with h
  · exact Law.pr_eq_zero _ fun c => by simp [bit, show value = 0 from h]
  · exact pr_form_eq_one fun zero => h ((traceForm_nondegenerate (ZMod 2) F).1 value (DFunLike.congr_fun zero))

theorem pr_constraintTest (S : Law (QuadraticConstraint F X)) (event) :
    (constraintTest S).pr event = S.ex fun s => (constraintTest (.pure s)).pr event := rfl

variable [Finite X] [Nonempty X]

/-- **Lemma 7.4(c).** The honest assignment violates nothing but a quarter of the product equations. -/
theorem firstSystem_complete (holds : ∀ s ∈ S.support, s.Holds f) : violated (firstSystem S) (honest f) = 22 / 512 := by
  have passes : (constraintTest S).pr (Violates (affineBlocks (fun x => ev (f x)) 0)) = 0 := by
    rw [pr_constraintTest, S.ex_congr_support fun s hs =>
      (pr_constraintTest_pure (f := f) 0 fun _ => rfl).trans (ite_eq_left (holds s hs)), Law.ex_const]
  rw [violated_firstSystem, honest_eq, pr_affineTest_affineBlocks, pr_complementTest, pr_productTest, passes]
  norm_num [onProducts_ev]

variable {γ : ℝ} (uniform : ∀ i, S.map (·.point i) = unif X) (sound : ∀ f, γ ≤ S.pr fun s => ¬s.Holds f)
include uniform sound

/-- Decode the valid blocks. The constraint test notices the constraints that the result violates, unless they meet an
invalid block. -/
theorem le_pr_constraintTest (y : X → Form (Quad (Fin 4 → F))) (b : X → ZMod 2) :
    γ / 2 ≤ (constraintTest S).pr (Violates (affineBlocks y b)) + 11 * (unif X).pr fun x => ¬∃ z, y x = ev z := by
  classical
  choose! f decodes using fun x (h : ∃ z, y x = ev z) => h
  let invalid (s : QuadraticConstraint F X) : Prop := ∃ i, ¬∃ z, y (s.point i) = ev z
  have few : S.pr invalid ≤ Fintype.card (Fin 11) * (unif X).pr fun x => ¬∃ z, y x = ev z :=
    S.pr_exists_le_card_mul_const fun i => by rw [← uniform i, Law.pr_map]
  have each (s : QuadraticConstraint F X) : (if ¬s.Holds f then 1 else 0) / 2 ≤
      (constraintTest (.pure s)).pr (Violates (affineBlocks y b)) + if invalid s then 1 else 0 := by
    by_cases h : invalid s
    · rw [ite_eq_left h]
      split_ifs <;> linarith [(constraintTest (.pure s)).pr_nonneg (Violates (affineBlocks y b))]
    · rw [ite_eq_right h, pr_constraintTest_pure b fun i => decodes _ (not_not.1 (not_exists.1 h i))]
      by_cases holds : s.Holds f <;> simp [holds]
  have total := S.ex_mono each
  rw [Law.ex_div_const, Law.ex_add, ← Law.pr_eq, ← Law.pr_eq, ← pr_constraintTest] at total
  rw [Fintype.card_fin] at few
  push_cast at few
  linarith [sound f]

/-- **Lemma 7.4(d).** If every table violates a fraction `γ` of the constraints, every assignment does worse than the
honest one by `γ / 1024`. -/
theorem firstSystem_sound (A : Var F X → ZMod 2) : 22 / 512 + γ / 1024 ≤ violated (firstSystem S) A := by
  obtain ⟨y, b, affine⟩ := exists_affineBlocks_close A
  have complement := UniformVariables.pr_violates_le (T := complementTest X _) (test_uniform uniform .complement) A
  have product := UniformVariables.pr_violates_le (T := productTest X _) (test_uniform uniform .product) A
  have constraint := UniformVariables.pr_violates_le (T := constraintTest S) (test_uniform uniform .constraint) A
  push_cast at complement product constraint
  rw [violated_firstSystem]
  linarith [complement (affineBlocks y b), product (affineBlocks y b), constraint (affineBlocks y b),
    penalty_of_invalid_blocks y b, le_pr_constraintTest uniform sound y b,
    (unif _).pr_nonneg fun u => A u ≠ affineBlocks y b u]

end MinimumBisection
