import QuantumIdealCipher.Definitions.Indifferentiability
import Shared.Quantum.Compressed.Stateful

/-! # Simulators whose memory grows

Call number `j` takes the memory from `M j` to `M (j + 1)` and sets aside some junk in `G j`, which is never touched
again. So the call is given by one operator `K j g` for each value `g` of the junk; these are its Kraus operators.

* They determine what a distinguisher sees, wherever the memory and the junk are kept (`Keeps.behaves`).
* A small change in them changes it little (`Behaves.close`).

For both we compute the probability of accepting by a recursion over the queries, in which the junk is measured as soon
as it is set aside (`value`). -/

noncomputable section
namespace QuantumIdealCipher.Growth
open Matrix Shared.Quantum
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-- No distinguisher with `q` queries who measures her interface tells `S` from `T`, whatever her second oracle is. -/
def Same (S T : StatefulOracle Q) (q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (O : Op R) (D : QueryAlgorithm (Q ⊕ R) Bool), D.queries ≤ q →
    measuredAcceptance D S O = measuredAcceptance D T O

/-- She tells them apart with advantage at most `ε`. -/
def Close (S T : StatefulOracle Q) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (O : Op R), IsUnitary O → ∀ D : QueryAlgorithm (Q ⊕ R) Bool, D.queries ≤ q →
    |measuredAcceptance D S O - measuredAcceptance D T O| ≤ ε

variable (D : QueryAlgorithm (Q ⊕ R) Bool) (O : Op R)

/-! ## One query -/

section Query
variable {M M' M'' ι : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] [Fintype M''] [DecidableEq M'']
  [Fintype ι] (t : ℕ)

/-- The part of the state that goes to the simulator, for one value of the workspace. -/
def slice (w : D.Work) (ψ : Ket (((Q ⊕ R) × D.Work) × M)) : Ket (Q × M) := fun p => ψ ((.inl p.1, w), p.2)

/-- `A` on the queries that go to the simulator, and zero on the others. -/
def onFirst : Matrix (Q × M') (Q × M) ℂ →ₗ[ℂ] Matrix (((Q ⊕ R) × D.Work) × M') (((Q ⊕ R) × D.Work) × M) ℂ where
  toFun A := of fun y x =>
    y.1.1.elim (fun p => x.1.1.elim (fun q => if y.1.2 = x.1.2 then A (p, y.2) (q, x.2) else 0) 0) 0
  map_add' _ _ := by ext ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp [ite_add_zero]
  map_smul' _ _ := by ext ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp

theorem onFirst_mulVec (A : Matrix (Q × M') (Q × M) ℂ) (ψ) :
    onFirst D A *ᵥ ψ = fun y => y.1.1.elim (fun p => (A *ᵥ slice D y.1.2 ψ) (p, y.2)) 0 := by
  funext ⟨⟨p, w⟩, m⟩
  cases p <;> simp [onFirst, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, slice]

/-- Query number `t` goes to the simulator, which applies `A`. -/
def first (A : Matrix (Q × M') (Q × M) ℂ) := D.step t ⊗ₖ (1 : Op M') * onFirst D A

/-- Query number `t` goes to the oracle `O`. -/
def second (M : Type) [DecidableEq M] := (D.step t * either (0 : Op Q) O ⊗ₖ (1 : Op D.Work)) ⊗ₖ (1 : Op M)

theorem second_mulVec (ψ) : second D O t M *ᵥ ψ =
    D.step t ⊗ₖ (1 : Op M) *ᵥ fun y => y.1.1.elim 0 (O *ᵥ fun r => ψ ((.inr r, y.1.2), y.2)) := by
  rw [second, ← Matrix.mul_one (1 : Op M), mul_kronecker_mul, Matrix.mul_one, ← mulVec_mulVec]
  refine congrArg _ (funext fun ⟨⟨p, w⟩, m⟩ => ?_)
  rw [kronecker_one_mulVec, kronecker_one_mulVec]
  cases p <;> simp [either, mulVec, dotProduct, Fintype.sum_sum_type]

theorem measuredState_true (S : StatefulOracle Q) (l : List Bool) :
    measuredState D S O (true :: l) = first D l.length (S.call (l.count true)) *ᵥ measuredState D S O l := by
  rw [measuredState, first, ← mulVec_mulVec, onFirst_mulVec]
  refine congrArg _ (workSlice_ext fun w => funext fun ⟨p, m⟩ => ?_)
  rw [workSlice_onOuter, mulVec, dotProduct]
  simp only [workSlice, proj_mulVec]
  cases p <;> simp [either, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, slice]

theorem measuredState_false (S : StatefulOracle Q) (l : List Bool) :
    measuredState D S O (false :: l) = second D O l.length _ *ᵥ measuredState D S O l := by
  rw [measuredState, second_mulVec]
  refine congrArg _ (workSlice_ext fun w => funext fun ⟨p, m⟩ => ?_)
  rw [workSlice_onOuter, mulVec, dotProduct]
  simp only [workSlice, proj_mulVec]
  cases p <;> simp [either, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.one_apply]

theorem sum_normSq_first (A : ι → Matrix (Q × M') (Q × M) ℂ) (ψ) :
    ∑ g, normSq (first D t (A g) *ᵥ ψ) = ∑ w, ∑ g, normSq (A g *ᵥ slice D w ψ) := by
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) Finset.sum_comm
  rw [first, ← mulVec_mulVec, ((D.step_isUnitary t).kronecker isUnitary_one).normSq_mulVec, onFirst_mulVec]
  simpa [normSq, Fintype.sum_prod_type, Fintype.sum_sum_type] using Finset.sum_comm

theorem normSq_second (hO : IsUnitary O) (ψ) : ∑ w, normSq (slice D w ψ) + normSq (second D O t M *ᵥ ψ) = normSq ψ := by
  have kept (w m) := hO.normSq_mulVec fun r => ψ ((.inr r, w), m)
  simp only [normSq] at kept
  rw [second_mulVec, ((D.step_isUnitary t).kronecker isUnitary_one).normSq_mulVec]
  simpa [normSq, Fintype.sum_prod_type_right, Fintype.sum_sum_type, kept, Finset.sum_add_distrib, slice] using
    Finset.sum_comm

/-- A bound on the simulator's operators is a bound on their effect in the experiment. -/
theorem sum_normSq_first_le {A : ι → Matrix (Q × M') (Q × M) ℂ} {c : ℝ} (nonneg : 0 ≤ c)
    (h : ∀ v, ∑ g, normSq (A g *ᵥ v) ≤ c * normSq v) (ψ) : ∑ g, normSq (first D t (A g) *ᵥ ψ) ≤ c * normSq ψ := by
  have part : ∑ w, normSq (slice D w ψ) ≤ normSq ψ :=
    (le_add_of_nonneg_right (normSq_nonneg _)).trans_eq (normSq_second D 1 t isUnitary_one ψ)
  calc ∑ g, normSq (first D t (A g) *ᵥ ψ)
    _ ≤ ∑ w, c * normSq (slice D w ψ) := (sum_normSq_first D t A ψ).trans_le (Finset.sum_le_sum fun w _ => h _)
    _ ≤ c * normSq ψ := (Finset.mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left part nonneg)

theorem first_mul_memory (A : Matrix (Q × M'') (Q × M') ℂ) (V : Matrix M' M ℂ) (ψ) :
    first D t A *ᵥ (1 : Op _) ⊗ₖ V *ᵥ ψ = first D t (A * (1 : Op Q) ⊗ₖ V) *ᵥ ψ := by
  have sliced (w) : slice D w ((1 : Op _) ⊗ₖ V *ᵥ ψ) = (1 : Op Q) ⊗ₖ V *ᵥ slice D w ψ :=
    funext fun p => by simp only [slice, one_kronecker_mulVec]
  simp only [first, ← mulVec_mulVec, onFirst_mulVec, sliced]

theorem first_memory_mul (A : Matrix (Q × M') (Q × M) ℂ) (V : Matrix M'' M' ℂ) (ψ) :
    first D t ((1 : Op Q) ⊗ₖ V * A) *ᵥ ψ = (1 : Op _) ⊗ₖ V *ᵥ first D t A *ᵥ ψ := by
  simp only [first, ← mulVec_mulVec, onFirst_mulVec, one_kronecker_mulVec_comm]
  refine congrArg _ (funext fun ⟨⟨p, w⟩, m⟩ => ?_)
  cases p <;> simp only [one_kronecker_mulVec, Sum.elim_inl, Sum.elim_inr]
  exact (congrFun (mulVec_zero V) m).symm

end Query

/-! ## All queries -/

variable {M G J : ℕ → Type} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)] [∀ j, Fintype (G j)] [∀ j, Fintype (J j)]
  (K : ∀ j, G j → Matrix (Q × M (j + 1)) (Q × M j) ℂ)

/-- The junk of the first `j` calls. -/
@[reducible] def Past (G : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | j + 1 => G j × Past G j

instance fintypePast : ∀ j, Fintype (Past G j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => letI := fintypePast j; inferInstanceAs (Fintype (G j × Past G j))

instance (j : ℕ) : DecidableEq (Past G j) := Classical.decEq _

theorem sum_past_zero {A : Type} [AddCommMonoid A] (f : Past G 0 → A) :
    ∑ h ∈ @Finset.univ _ (fintypePast 0), f h = f () := Fintype.sum_unique f

theorem sum_past_succ {A : Type} [AddCommMonoid A] {j : ℕ} (f : Past G (j + 1) → A) :
    ∑ h ∈ @Finset.univ _ (fintypePast (j + 1)), f h = ∑ h, ∑ g, f (g, h) := Fintype.sum_prod_type_right f

/-- For its first `q` calls, `S` is the growing simulator `K`, started from `blank`. The isometry `V j h` says how it
keeps the memory `M j` and the junk `h`. -/
structure Keeps (blank : M 0) (S : StatefulOracle Q) (q : ℕ) (V : ∀ j, Past G j → Matrix S.Memory (M j) ℂ) : Prop where
  isometry : ∀ j ≤ q, IsIsometry (of fun x (p : M j × Past G j) => V j p.2 x p.1)
  start : ∀ x, S.start x = V 0 () x blank
  call : ∀ j < q, ∀ h, S.call j * (1 : Op Q) ⊗ₖ V j h = ∑ g, (1 : Op Q) ⊗ₖ V (j + 1) (g, h) * K j g

/-- The probability of accepting after `r` more queries, from a state after `t` queries of which `j` were calls. -/
def value : (r t j : ℕ) → Ket (((Q ⊕ R) × D.Work) × M j) → ℝ
  | 0, _, _, ψ => outcomeProb ψ fun z => D.output z.1 = true
  | r + 1, t, j, ψ => ∑ g, value r (t + 1) (j + 1) (first D t (K j g) *ᵥ ψ) + value r (t + 1) j (second D O t _ *ᵥ ψ)

/-- The probability that the measurements so far have the outcomes `l`, and that `D` accepts after `r` more queries. -/
def acceptanceAfter (S : StatefulOracle Q) (r : ℕ) (l : List Bool) : ℝ :=
  ∑ later : Fin r → Bool, outcomeProb (measuredState D S O (List.ofFn later ++ l)) fun z => D.output z.1 = true

theorem acceptanceAfter_succ (S : StatefulOracle Q) (r : ℕ) (l : List Bool) :
    acceptanceAfter D O S (r + 1) l = acceptanceAfter D O S r (true :: l) + acceptanceAfter D O S r (false :: l) := by
  rw [acceptanceAfter, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [acceptanceAfter, List.ofFn_succ', -List.ofFn_succ, Fin.snocEquiv]

/-- Up to `q` queries, a distinguisher sees in `S` the growing simulator `K`. -/
def Behaves (blank : M 0) (S : StatefulOracle Q) (q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (O : Op R) (D : QueryAlgorithm (Q ⊕ R) Bool), D.queries ≤ q →
    measuredAcceptance D S O = value D O K D.queries 0 0 (tensor D.start (ket blank))

/-- Without queries, the oracles do not matter. -/
theorem Behaves.zero (blank : M 0) {S : StatefulOracle Q} (state : IsState S.start) : Behaves K blank S 0 := by
  intro R _ _ O D none
  have alone {A : Type} [Fintype A] {ψ : Ket A} (h : IsState ψ) :
      outcomeProb (tensor D.start ψ) (fun z => D.output z.1 = true) = outcomeProb D.start (D.output · = true) := by
    simpa [h.normSq_eq] using outcomeProb_tensor D.start ψ (D.output · = true) fun _ => True
  rw [measuredAcceptance, Nat.le_zero.1 none, Fintype.sum_unique, List.ofFn_zero]
  exact (alone state).trans (alone (isState_ket blank)).symm

namespace Keeps
variable {K} {S : StatefulOracle Q} {q : ℕ} {blank : M 0} {V : ∀ j, Past G j → Matrix S.Memory (M j) ℂ}
  (keeps : Keeps K blank S q V)
include keeps

/-- Parts of the state with different junk do not interfere. -/
theorem outcomeProb_sum {j : ℕ} (hj : j ≤ q) (ψ : Past G j → Ket (((Q ⊕ R) × D.Work) × M j)) :
    outcomeProb (∑ h, (1 : Op _) ⊗ₖ V j h *ᵥ ψ h) (fun z => D.output z.1 = true) =
      ∑ h, outcomeProb (ψ h) fun z => D.output z.1 = true := by
  have same := (keeps.isometry j hj).outcomeProb_fst (fun z => ψ z.2.2 (z.1, z.2.1)) (D.output · = true)
  refine Eq.trans (congrArg (outcomeProb · _) (funext fun z => ?_)) (same.trans ?_)
  · simp only [Finset.sum_apply, one_kronecker_mulVec]
    exact (Fintype.sum_prod_type_right fun p : M j × Past G j => V j p.2 z.2 p.1 * ψ p.2 (z.1, p.1)).symm
  · rw [outcomeProb, ← (Equiv.prodAssoc _ _ _).sum_comp, Fintype.sum_prod_type_right]
    rfl

theorem acceptanceAfter_eq (r : ℕ) {l : List Bool} {j : ℕ} (ψ : Past G j → Ket (((Q ⊕ R) × D.Work) × M j))
    (count : l.count true = j) (room : j + r ≤ q) (state : measuredState D S O l = ∑ h, (1 : Op _) ⊗ₖ V j h *ᵥ ψ h) :
    acceptanceAfter D O S r l = ∑ h, value D O K r l.length j (ψ h) := by
  induction r generalizing l j with
  | zero =>
    rw [acceptanceAfter, Fintype.sum_unique, List.ofFn_zero, List.nil_append, state]
    exact keeps.outcomeProb_sum D room ψ
  | succ r ih =>
    have called : measuredState D S O (true :: l) =
        ∑ h ∈ @Finset.univ _ (fintypePast _), (1 : Op _) ⊗ₖ V (j + 1) h *ᵥ first D l.length (K j h.1) *ᵥ ψ h.2 := by
      rw [measuredState_true, state, count, mulVec_sum, sum_past_succ]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [first_mul_memory, keeps.call j (by omega), ← first_memory_mul]
      simp only [first, map_sum, Matrix.mul_sum, sum_mulVec]
    have passed : measuredState D S O (false :: l) = ∑ h, (1 : Op _) ⊗ₖ V j h *ᵥ second D O l.length _ *ᵥ ψ h := by
      simp only [measuredState_false, state, mulVec_sum, second, one_kronecker_mulVec_comm]
    rw [acceptanceAfter_succ, ih _ (by simp [count]) (by omega) called, ih _ (by simp [count]) (by omega) passed,
      sum_past_succ, ← Finset.sum_add_distrib]
    rfl

/-- **The Kraus operators determine what a distinguisher sees.** -/
theorem behaves : Behaves K blank S q := by
  intro R _ _ O D few
  have start : measuredState D S O [] =
      ∑ h ∈ @Finset.univ _ (fintypePast 0), (1 : Op _) ⊗ₖ V 0 h *ᵥ tensor D.start (ket blank) := by
    rw [sum_past_zero, kronecker_mulVec_tensor, one_mulVec, mulVec_ket, ← funext keeps.start]
    rfl
  have all := (keeps.acceptanceAfter_eq D O D.queries (j := 0) _ rfl (by omega) start).trans (sum_past_zero _)
  simpa only [acceptanceAfter, List.append_nil, measuredAcceptance, List.length_nil] using all

end Keeps

/-! ## Small changes -/

/-- No probability is lost. -/
def Lossless : Prop := ∀ j v, ∑ g, normSq (K j g *ᵥ v) = normSq v

/-- Each call of `K'` is within `ε` of the call of `K`, with more junk in a fixed state `χ`. -/
def Near (K' : ∀ j, G j × J j → Matrix (Q × M (j + 1)) (Q × M j) ℂ) (ε : ℝ) : Prop :=
  ∀ j, ∃ χ, IsState χ ∧ ∀ v, ∑ g, normSq ((K' j g - χ g.2 • K j g.1) *ᵥ v) ≤ ε ^ 2 * normSq v

variable {K O} {K' : ∀ j, G j × J j → Matrix (Q × M (j + 1)) (Q × M j) ℂ} {ε : ℝ}

theorem Lossless.normSq_eq (h : Lossless K) (hO : IsUnitary O) (t j ψ) :
    ∑ g, normSq (first D t (K j g) *ᵥ ψ) + normSq (second D O t _ *ᵥ ψ) = normSq ψ := by
  simp only [sum_normSq_first, h j, normSq_second D O t hO]

theorem value_smul (c : ℂ) (r t j ψ) : value D O K r t j (c • ψ) = ‖c‖ ^ 2 * value D O K r t j ψ := by
  induction r generalizing t j ψ with
  | zero => exact outcomeProb_smul ..
  | succ r ih => simp only [value, mulVec_smul, ih, mul_add, Finset.mul_sum]

/-- The triangle inequality for a sum over the junk and one more term. -/
theorem abs_branches_le {ι : Type} [Fintype ι] {a a' b : ι → ℝ} {c c' d : ℝ} (h : ∀ i, |a' i - a i| ≤ b i)
    (h' : |c' - c| ≤ d) : |∑ i, a' i + c' - (∑ i, a i + c)| ≤ ∑ i, b i + d :=
  dist_add_add_le_of_le (E := ℝ) (dist_sum_sum_le_of_le _ fun i _ => h i) h'

/-- A bound on a difference of squares that is itself a sum of squares, so that it adds up over branches. -/
theorem abs_norm_sq_sub_le (pos : 0 < ε) (u' u : ℂ) :
    |‖u'‖ ^ 2 - ‖u‖ ^ 2| ≤ ε * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖u' - u‖ ^ 2 := by
  have near : |‖u'‖ - ‖u‖| ≤ ‖u' - u‖ := abs_norm_sub_norm_le u' u
  have mean : 2 * ‖u‖ * ‖u' - u‖ ≤ ε * ‖u‖ ^ 2 + ε⁻¹ * ‖u' - u‖ ^ 2 := two_mul_le_add_mul_sq pos
  calc |‖u'‖ ^ 2 - ‖u‖ ^ 2|
    _ = (‖u'‖ + ‖u‖) * |‖u'‖ - ‖u‖| := by rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * ‖u‖ + ‖u' - u‖) * ‖u' - u‖ :=
      mul_le_mul (by linarith [le_of_abs_le near]) near (abs_nonneg _) (by positivity)
    _ ≤ ε * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖u' - u‖ ^ 2 := by linarith

variable (h : Lossless K) (hO : IsUnitary O) (pos : 0 < ε)
include h hO pos

/-- The probability of accepting is continuous in the state. -/
theorem abs_value_sub_value_le (r t j ψ' ψ) :
    |value D O K r t j ψ' - value D O K r t j ψ| ≤ ε * normSq ψ + (1 + ε⁻¹) * normSq (ψ' - ψ) := by
  induction r generalizing t j ψ ψ' with
  | zero =>
    simp only [value, outcomeProb, normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine dist_sum_sum_le_of_le (E := ℝ) _ fun z _ => ?_
    split_ifs
    · exact abs_norm_sq_sub_le pos ..
    · rw [dist_self]
      positivity
  | succ r ih =>
    refine (abs_branches_le (fun g => ih ..) (ih ..)).trans_eq ?_
    rw [← h.normSq_eq D hO t j ψ, ← h.normSq_eq D hO t j (ψ' - ψ)]
    simp only [mulVec_sub, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- Changing one call changes the probability by at most `3ε`. -/
theorem Near.one_call (near : Near K K' ε) (small : ε ≤ 1) (r t j ψ) :
    |∑ g, value D O K r (t + 1) _ (first D t (K' j g) *ᵥ ψ) - ∑ g, value D O K r (t + 1) _ (first D t (K j g) *ᵥ ψ)| ≤
      3 * ε * normSq ψ := by
  obtain ⟨χ, state, close⟩ := near j
  let φ (g : G j × J j) := χ g.2 • (first D t (K j g.1) *ᵥ ψ)
  have spread (F : G j → ℝ) : ∑ g : G j × J j, ‖χ g.2‖ ^ 2 * F g.1 = ∑ g, F g := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, show ∑ u, ‖χ u‖ ^ 2 = 1 from state, one_mul]
  have weight : ∑ g, normSq (φ g) ≤ 1 * normSq ψ := by
    simp only [φ, normSq_smul, spread fun g => normSq (first D t (K j g) *ᵥ ψ)]
    exact sum_normSq_first_le D t zero_le_one (fun v => by rw [h j, one_mul]) ψ
  have defect : ∑ g, normSq (first D t (K' j g) *ᵥ ψ - φ g) ≤ ε ^ 2 * normSq ψ := by
    simpa only [φ, first, map_sub, map_smul, Matrix.mul_sub, Matrix.mul_smul, sub_mulVec, smul_mulVec] using
      sum_normSq_first_le D t (sq_nonneg ε) close ψ
  calc _ = |∑ g, value D O K r (t + 1) _ (first D t (K' j g) *ᵥ ψ) - ∑ g, value D O K r (t + 1) _ (φ g)| := by
        simp only [φ, value_smul, spread fun g => value D O K r (t + 1) _ (first D t (K j g) *ᵥ ψ)]
    _ ≤ ε * ∑ g, normSq (φ g) + (1 + ε⁻¹) * ∑ g, normSq (first D t (K' j g) *ᵥ ψ - φ g) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact dist_sum_sum_le_of_le (E := ℝ) _ fun g _ => abs_value_sub_value_le D h hO pos ..
    _ ≤ ε * (1 * normSq ψ) + (1 + ε⁻¹) * (ε ^ 2 * normSq ψ) := by gcongr
    _ = (2 + ε) * ε * normSq ψ := by
      field_simp
      ring
    _ ≤ 3 * ε * normSq ψ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) pos.le) (normSq_nonneg ψ)

/-- The hybrid argument: we change the later calls first. -/
theorem Near.abs_value_sub_le (near : Near K K' ε) (small : ε ≤ 1) (h' : Lossless K') (r t j ψ) :
    |value D O K' r t j ψ - value D O K r t j ψ| ≤ 3 * r * ε * normSq ψ := by
  induction r generalizing t j ψ with
  | zero => simp [value]
  | succ r ih =>
    have later := abs_branches_le (fun g => ih (t + 1) _ (first D t (K' j g) *ᵥ ψ)) (ih (t + 1) j (second D O t _ *ᵥ ψ))
    rw [← Finset.mul_sum, ← mul_add, h'.normSq_eq D hO] at later
    have now := near.one_call D h hO pos small r t j ψ
    rw [← add_sub_add_right_eq_sub _ _ (value D O K r (t + 1) j (second D O t _ *ᵥ ψ))] at now
    refine ((abs_sub_le _ _ _).trans (add_le_add later now)).trans_eq ?_
    push_cast
    ring

omit hO in
/-- **An error of `ε` in each call gives an advantage of at most `3qε`.** -/
theorem Behaves.close {S T : StatefulOracle Q} {q : ℕ} {blank : M 0} (hS : Behaves K' blank S q)
    (hT : Behaves K blank T q) (near : Near K K' ε) (small : ε ≤ 1) (h' : Lossless K') : Close S T q (3 * q * ε) := by
  intro R _ _ O hO D few
  rw [hS R O D few, hT R O D few]
  refine (near.abs_value_sub_le D h hO pos small h' ..).trans ?_
  rw [D.start_isState.tensor (isState_ket _), mul_one]
  gcongr

end QuantumIdealCipher.Growth
