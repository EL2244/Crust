import QuantumIdealCipher.SymbolicExecution.ExactVectors
import QuantumIdealCipher.Background.EvenStates

/-! # Testing half of each word

Fix a subspace of the words. Let a uniformity test ask only whether a sum, in the Hadamard basis, lies in this subspace,
and an equality test whether it lies in the orthogonal complement. Then all tests commute. A state can be expanded in
coset states, on each of which every test has a definite outcome, and a circuit only permutes these. This is Stage 1 of
the paper's proof. We list each coset state several times, which saves choosing representatives. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {C W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (R : Submodule F2 (Word n))

/-- The words that a modified test takes for zero. -/
def half : TestKind → Submodule F2 (Word n)
  | .equality => R.perp
  | .uniformity => R

/-- The modified tests of one kind that the words `x` pass. -/
def nearlyZero (kind : TestKind) (x : W → Word n) : Submodule F2 (Form W) := (half R kind).comap (combine x)

/-! ## Coset states -/

/-- A coset state is named by values of the words in the standard basis and in the Hadamard basis. -/
abbrev Coset (W : Type) (n : ℕ) : Type := TestKind → W → Word n

/-- The modified tests that a coset state passes. -/
def Coset.pattern (p : Coset W n) : Pattern W := fun kind => nearlyZero R kind (p kind)

/-- The effect of a matrix on the names of the coset states. -/
def Coset.move (M : (Matrix W W F2)ˣ) : Equiv.Perm (Coset W n) where
  toFun p kind := act (kind.matrix M) (p kind)
  invFun p kind := act (kind.matrix M)⁻¹ (p kind)
  left_inv _ := funext fun _ => act_inv_act _ _
  right_inv _ := funext fun _ => act_act_inv _ _

theorem Coset.move_one (p : Coset W n) : Coset.move 1 p = p := funext fun kind => by simp [move, TestKind.matrix_one]

/-- The uniform superposition of the tuples of words that equality tests take for zero. -/
def window : Ket (W → Word n) := evenOver fun x => ∀ i, x i ∈ R.perp

/-- The amplitudes of a state on the coset states: a Fourier transform through a sliding window. -/
def cosets : Matrix (Coset W n) (W → Word n) ℂ := of fun p x => fourier n (p .uniformity) x * window R (p .equality + x)

theorem isIsometry_cosets : IsIsometry (cosets R : Matrix (Coset W n) _ ℂ) := by
  refine isIsometry_of_normSq fun φ => ?_
  let pair : (W → Word n) × (W → Word n) ≃ Coset W n :=
    { toFun p := fun | .equality => p.1 | .uniformity => p.2
      invFun p := (p .equality, p .uniformity)
      left_inv _ := rfl
      right_inv _ := funext fun kind => by cases kind <;> rfl }
  have slice (z : W → Word n) :
      (fun ξ => ((cosets R *ᵥ φ) ∘ pair) (z, ξ)) = fourier n *ᵥ fun x => window R (z + x) * φ x := by
    funext ξ
    simp only [Function.comp_apply, mulVec, dotProduct, cosets, of_apply, mul_assoc, pair, Equiv.coe_fn_mk]
  have unit (x : W → Word n) : ∑ z, ‖window R (z + x)‖ ^ 2 = 1 :=
    (Equiv.sum_comp (Equiv.addRight x) fun z => ‖window R z‖ ^ 2).trans (isState_evenOver ⟨0, fun _ => zero_mem _⟩)
  rw [← normSq_comp_equiv _ pair, normSq_eq_sum_fst]
  simp only [slice, isUnitary_fourier.normSq_mulVec]
  simp only [normSq, norm_mul, mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, unit, one_mul]

/-- In the Hadamard basis, a coset state has no amplitude outside its coset. A shift within the window changes the sign
of every term of such an amplitude. -/
theorem cosets_mul_fourier_eq_zero {p : Coset W n} {x : W → Word n} {i : W} (outside : p .uniformity i + x i ∉ R) :
    ∑ z, cosets R p z * fourier n z x = 0 := by
  obtain ⟨g, hg, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := R) outside
  let d : W → Word n := Pi.single i g
  have inside (j : W) : d j ∈ R.perp := by by_cases same : j = i <;> simp [d, same, hg]
  have shift (z : W → Word n) : window R (p .equality + (z + d)) = window R (p .equality + z) := by
    rw [← add_assoc]
    exact evenOver_congr (forall_congr' fun j => Submodule.add_mem_iff_left _ (inside j))
  have pairing (χ : W → Word n) : ∑ j, χ j ⬝ᵥ d j = χ i ⬝ᵥ g :=
    (Finset.sum_eq_single i (fun j _ other => by simp [d, other]) (by simp)).trans (by simp [d])
  have sign : phase (p .uniformity i ⬝ᵥ g) * phase (x i ⬝ᵥ g) = -1 := by
    rw [← phase.map_add_eq_mul, ← add_dotProduct, one, phase_one]
  have negated : ∑ z, cosets R p z * fourier n z x = -∑ z, cosets R p z * fourier n z x := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.addRight d)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [cosets, of_apply, Equiv.coe_addRight, shift, fourier_symm _ x, fourier_add, pairing]
    linear_combination (fourier n (p .uniformity) z * window R (p .equality + z) * fourier n x z) * sign
  linear_combination negated / 2

/-- In either basis, a coset state is supported on one coset. -/
theorem mem_half_of_ne_zero {kind : TestKind} {p : Coset W n} {x : W → Word n}
    (amplitude : (cosets R * kind.basis n : Matrix (Coset W n) (W → Word n) ℂ) p x ≠ 0) (i : W) :
    p kind i + x i ∈ half R kind := by
  cases kind
  · rw [TestKind.basis, Matrix.mul_one] at amplitude
    exact of_evenOver_ne_zero (right_ne_zero_of_mul amplitude) i
  · exact by_contra fun outside => amplitude (cosets_mul_fourier_eq_zero R outside)

/-- The outcomes of the modified tests can be read before or after passing to coset states. -/
theorem cosets_mulVec_pattern (kind : TestKind) (φ : Submodule F2 (Form W) → Ket (W → Word n)) (p : Coset W n) :
    (cosets R *ᵥ kind.basis n *ᵥ fun x => φ (nearlyZero R kind x) x) p =
      (cosets R *ᵥ kind.basis n *ᵥ φ (p.pattern R kind)) p := by
  rw [mulVec_mulVec, mulVec_mulVec]
  refine Finset.sum_congr rfl fun x _ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun amplitude => ?_)
  refine congrArg (φ · x) (Submodule.ext fun a => ?_)
  have sum : combine (p kind) a + combine x a ∈ half R kind :=
    add_combine (p kind) x a ▸ combine_mem _ (mem_half_of_ne_zero R amplitude) a
  exact ⟨fun ha => ((half R kind).add_mem_iff_left ha).1 sum, fun ha => ((half R kind).add_mem_iff_right ha).1 sum⟩

theorem fourier_act (M : (Matrix W W F2)ˣ) (χ x : W → Word n) :
    fourier n (act (TestKind.uniformity.matrix M) χ) (act M x) = fourier n χ x := by
  have columns (χ x : W → Word n) : ∑ i, χ i ⬝ᵥ x i = ∑ j, (fun i => χ i j) ⬝ᵥ fun i => x i j := Finset.sum_comm
  have column (M : (Matrix W W F2)ˣ) (x : W → Word n) (j) : (fun i => act M x i j) = M.val *ᵥ fun i => x i j :=
    funext fun i => combine_apply x _ j
  simp only [fourier_apply, columns, column, TestKind.matrix, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    M.inv_mul, one_mulVec]

theorem window_act (M : (Matrix W W F2)ˣ) (x : W → Word n) : window R (act M x) = window R x :=
  evenOver_congr ⟨fun h i => congrFun (act_inv_act M x) i ▸ combine_mem _ h _, fun h _ => combine_mem _ h _⟩

/-- A matrix permutes the coset states. -/
theorem cosets_mulVec_move (M : (Matrix W W F2)ˣ) (φ : Ket (W → Word n)) (p : Coset W n) :
    (cosets R *ᵥ φ) (Coset.move M p) = (cosets R *ᵥ fun x => φ (act M x)) p := by
  refine (Fintype.sum_equiv ⟨act M, act M⁻¹, act_inv_act M, act_act_inv M⟩ _ _ fun x => congrArg (· * _) ?_).symm
  have sum : act M (p .equality) + act M x = act M (p .equality + x) := funext fun i => (add_combine _ _ _).symm
  change fourier n _ x * window R _ =
    fourier n (act _ (p .uniformity)) (act M x) * window R (act M (p .equality) + act M x)
  rw [fourier_act, sum, window_act]

/-- A state of all the registers, expanded in coset states. -/
def expand (ψ : Ket (C × (W → Word n))) : Ket (C × Coset W n) := fun z => (cosets R *ᵥ fun x => ψ (z.1, x)) z.2

theorem expand_eq [Fintype C] [DecidableEq C] (ψ : Ket (C × (W → Word n))) : expand R ψ = (1 : Op C) ⊗ₖ cosets R *ᵥ ψ :=
  funext fun z => (one_kronecker_mulVec _ ψ z).symm

theorem normSq_expand [Fintype C] [DecidableEq C] (ψ : Ket (C × (W → Word n))) : normSq (expand R ψ) = normSq ψ := by
  rw [expand_eq, (isUnitary_one.kronecker (isIsometry_cosets R)).normSq_mulVec]

/-! ## The circuit with the modified tests -/

def Step.halfRun (S : Step C W) (z : C × Coset W n) : C × Coset W n :=
  (S.next (fun kind a => a ∈ z.2.pattern R kind) z.1, Coset.move (S.matrix z.1) z.2)

/-- The modified circuit, as a map of the coset states. The paper calls it `T_H`. -/
def TestCircuit.halfRun (T : TestCircuit C W) (z : C × Coset W n) : C × Coset W n :=
  T.foldl (fun z S => S.halfRun R z) z

theorem TestCircuit.halfRun_snoc (T : TestCircuit C W) (S : Step C W) (z : C × Coset W n) :
    halfRun R (T ++ [S]) z = S.halfRun R (T.halfRun R z) := List.foldl_append

theorem Step.halfRun_injective (S : Step C W) : Function.Injective (S.halfRun R) := by
  rintro ⟨c, p⟩ ⟨c', p'⟩ same
  obtain ⟨control, words⟩ := Prod.mk.inj same
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
  · obtain rfl : c = c' := π.injective control
    exact congrArg _ ((Coset.move _).injective words)
  · obtain rfl : p = p' := (Coset.move 1).injective words
    exact congrArg (·, p) (Step.next_injective _ _ control)

theorem TestCircuit.halfRun_injective (T : TestCircuit C W) : Function.Injective (T.halfRun R) := by
  induction T with
  | nil => exact fun _ _ same => same
  | cons S T ih => exact ih.comp (S.halfRun_injective R)

/-- The modified circuit permutes the coset states. -/
def TestCircuit.halfPerm [Finite C] (T : TestCircuit C W) : Equiv.Perm (C × Coset W n) :=
  .ofBijective _ (T.halfRun_injective R).bijective_of_finite

/-- The modified circuit follows the pattern of a coset state. -/
theorem TestCircuit.halfRun_eq (T : TestCircuit C W) (z : C × Coset W n) :
    T.halfRun R z = ((T.follow z.1 (z.2.pattern R)).control, Coset.move (T.follow z.1 (z.2.pattern R)).matrix z.2) := by
  induction T using List.reverseRecOn with
  | nil => exact Prod.ext rfl (Coset.move_one _).symm
  | append_singleton T S ih =>
    have pattern (M kind a) : a ∈ (Coset.move M z.2).pattern R kind ↔ pullBack kind M a ∈ z.2.pattern R kind :=
      iff_of_eq (congrArg (· ∈ half R kind) (combine_act _ _ _))
    rw [halfRun_snoc, ih, follow_snoc]
    refine Prod.ext ?_ (funext fun kind => ?_)
    · simp [Step.halfRun, Step.next_eq, Execution.step, Execution.tree, pattern]
    · simp [Step.halfRun, Execution.step, Coset.move, TestKind.matrix_mul, act_mul]

end QuantumIdealCipher
