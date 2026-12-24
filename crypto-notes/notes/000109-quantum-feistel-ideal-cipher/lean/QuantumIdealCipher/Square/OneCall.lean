import QuantumIdealCipher.Square.Requests

/-! # One call, from formal variables to amplitudes

Suppose that the square commutes on the symbolic states that a guard accepts, and that the real circuit takes these to
states that the next guard accepts. Then both hold approximately on quantum states, by the guarded forms of the theorem
on symbolic execution. The first corresponds to inequality (13.3) of the paper, on the accepted part of the state. The
second takes the place of its Lemma 9.6, from which the paper concludes in (13.2) that the real database is nearly
always good. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {Z P C W V : Type} {n : ℕ}

/-- Bounds on the costs of circuits: `small` for those of the real world and the guards, and `large` for the others. -/
structure Budget where
  (large small : TestKind → ℝ)
  one_le : ∀ kind, 1 ≤ small kind
  small_le : ∀ kind, small kind ≤ large kind

namespace Budget
variable (budget : Budget) (n : ℕ)

/-- The error of the square. -/
def error : ℝ := errorBound n (8 * budget.large ·)

/-- The amplitude that one query moves out of the accepted states. -/
def leak : ℝ := errorBound n (8 * budget.small ·)

theorem leak_pos : 0 < budget.leak n := by
  have := budget.one_le .equality
  have := budget.one_le .uniformity
  unfold leak errorBound
  positivity

end Budget

/-- The symmetries of the memory, which leave the words of a query where they are. -/
def Symmetries.besideQuery (G : Symmetries C W) (P : Type) : Symmetries C (P ⊕ W) :=
  fun c c' τ => ∃ τ₀, G c c' τ₀ ∧ τ = .sumCongr (.refl P) τ₀

theorem atRequest_mem {G : Symmetries C W} {C₀ : Set C} {ψ : Ket (Registers Z P n × Registers C W n)}
    (h : ∀ q, G.Invariant C₀ fun m => ψ (q, m)) (z : Z) : (G.besideQuery P).Invariant C₀ (atRequest ψ z) := by
  constructor
  · rintro c c' _ ⟨τ, symmetry, rfl⟩ x
    exact (h (z, x ∘ .inl)).symmetric c c' τ symmetry (x ∘ .inr)
  · exact fun s outside => (h (z, s.2 ∘ .inl)).support (s.1, s.2 ∘ .inr) outside

variable [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W]

variable (P C W) in
/-- The circuits that take part in one query with a fixed request. -/
structure Square where
  /-- Turns the memory of the real world into that of the ideal world. -/
  Ψ : TestCircuit C W
  /-- These recognize the memories of the real world that we understand, before the query and after it. -/
  (guard next : Guard C W)
  /-- These answer the query in the two worlds. -/
  (real ideal : TestCircuit C (P ⊕ W))

namespace Square
variable [Fintype C] (sq : Square P C W)

/-- The circuit that goes once around the square. The paper calls it `T₀`. -/
def around : TestCircuit C (P ⊕ W) :=
  sq.Ψ.place (besideQuery P) ++ sq.ideal ++ (sq.Ψ.place (besideQuery P)).inv ++ sq.real.inv

/-- The square commutes on the symbolic state `s`, up to the symmetries `G`. -/
structure CommutesAt [AddCommGroup V] [Module F2 V] (G : Symmetries C W) (K : Submodule F2 V) (s : C × (P ⊕ W → V)) :
    Prop where
  alike : (G.besideQuery P).Alike K s (sq.around.run K s)
  /-- The guard accepts the state that comes back. -/
  again : (sq.guard.besideQuery P).accepts K (sq.around.run K s)
  /-- The next guard accepts what the real circuit makes of the state. -/
  next : (sq.next.besideQuery P).accepts K (sq.real.run K s)

/-- The square commutes on every symbolic state from `C₀` that the guard accepts. -/
def Commutes (G : Symmetries C W) (C₀ : Set C) : Prop :=
  ∀ K : Submodule F2 FormalSum, K.FG → ∀ s, s.1 ∈ C₀ → (sq.guard.besideQuery P).accepts K s → sq.CommutesAt G K s

/-- The circuits keep to the budget. The ideal circuit need only do so from the control values in `C₁`, which for us are
those with few cipher entries. -/
structure Within (budget : Budget) (C₁ : Set C) : Prop where
  guard_preserves : sq.guard.circuit.Preserves C₁
  map_preserves : sq.Ψ.Preserves C₁
  guard : ∀ kind, sq.guard.circuit.cost kind ≤ budget.small kind
  next : ∀ kind, sq.next.circuit.cost kind ≤ budget.small kind
  real : ∀ kind, sq.real.cost kind ≤ budget.small kind
  map : ∀ kind, sq.Ψ.cost kind ≤ budget.large kind
  ideal : sq.ideal.Costs C₁ .univ budget.large

theorem cost_besideQuery {T : TestCircuit C W} {kind : TestKind} {a : ℝ} (h : T.cost kind ≤ a) :
    (T.place (besideQuery P)).cost kind ≤ a := (T.cost_placeIf ..).trans h

variable [DecidableEq C] {sq} {G : Symmetries C W} {C₀ C₁ : Set C} {budget : Budget} {φ : Ket (Registers C (P ⊕ W) n)}

/-- The two ways from the real world to the ideal world nearly agree on the accepted part of a symmetric state. -/
theorem Commutes.error_le (commutes : sq.Commutes G C₀) (within : sq.Within budget C₁) (subset : C₀ ⊆ C₁)
    (symmetric : (G.besideQuery P).Invariant C₀ φ) :
    ‖sq.ideal.op n *ᵥ (sq.Ψ.place (besideQuery P)).op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ -
      (sq.Ψ.place (besideQuery P)).op n *ᵥ sq.real.op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ‖₂ ≤
      budget.error n * ‖φ‖₂ := by
  have costs : sq.around.Costs C₁ .univ _ :=
    ((within.map_preserves.besideQuery.costs.append within.ideal).append (TestCircuit.preserves_univ _).costs).append
      (TestCircuit.preserves_univ _).costs
  have fixed : ‖sq.around.op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ - (sq.guard.besideQuery P).op n *ᵥ φ‖₂ ≤
      budget.error n * ‖φ‖₂ := by
    refine Guard.almost_fixes subset within.guard_preserves.besideQuery costs (fun kind => ?_) (fun kind => ?_)
      (fun K fg s hs accepted => ?_) symmetric
    · linarith [budget.one_le kind, budget.small_le kind]
    · simp only [TestCircuit.cost_inv, Guard.besideQuery]
      linarith [cost_besideQuery (P := P) (within.map kind), cost_besideQuery (P := P) (within.guard kind),
        within.real kind, budget.small_le kind]
    · exact ⟨(commutes K fg s hs accepted).alike, (commutes K fg s hs accepted).again⟩
  have cancel (T : TestCircuit C (P ⊕ W)) (φ) : T.op n *ᵥ (T.op n)ᴴ *ᵥ φ = φ := by
    rw [mulVec_mulVec, T.isUnitary_op.mul_conjTranspose, one_mulVec]
  rw [← sq.real.isUnitary_op.norm₂_mulVec, ← (sq.Ψ.place (besideQuery P)).isUnitary_op.norm₂_mulVec] at fixed
  simpa only [around, TestCircuit.op_append, TestCircuit.op_inv, ← mulVec_mulVec, mulVec_sub, cancel] using fixed

/-- The next guard accepts nearly all that the real circuit makes of the accepted part. This error is smaller than that
of the square, because it does not involve the ideal world. -/
theorem Commutes.leak_le (commutes : sq.Commutes G C₀) (within : sq.Within budget C₁)
    (symmetric : (G.besideQuery P).Invariant C₀ φ) :
    ‖sq.real.op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ -
      (sq.next.besideQuery P).op n *ᵥ sq.real.op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ‖₂ ≤ budget.leak n * ‖φ‖₂ := by
  -- The real circuit and the next guard together are a guard.
  let ahead : Guard C (P ⊕ W) := ⟨sq.real ++ (sq.next.besideQuery P).circuit, sq.next.verdict⟩
  have kept : ‖ahead.op n *ᵥ (sq.guard.besideQuery P).op n *ᵥ φ - (sq.guard.besideQuery P).op n *ᵥ φ‖₂ ≤
      budget.leak n * ‖φ‖₂ := by
    refine Guard.almost_implies (fun kind => ?_) (fun kind => ?_) (fun K fg s hs accepted => ?_) symmetric
    · linarith [budget.one_le kind]
    · simp only [ahead, TestCircuit.cost_append, Guard.besideQuery]
      linarith [cost_besideQuery (P := P) (within.next kind), cost_besideQuery (P := P) (within.guard kind),
        within.real kind]
    · rw [Guard.accepts, TestCircuit.run_append]
      exact (commutes K fg s hs accepted).next
  have after (χ) : sq.real.op n *ᵥ ahead.op n *ᵥ χ = (sq.next.besideQuery P).op n *ᵥ sq.real.op n *ᵥ χ := by
    simp only [ahead, Guard.op, TestCircuit.op_append, conjTranspose_mul, mulVec_mulVec, ← Matrix.mul_assoc,
      sq.real.isUnitary_op.mul_conjTranspose, Matrix.one_mul]
    rfl
  rwa [norm₂_sub_comm, ← sq.real.isUnitary_op.norm₂_mulVec, mulVec_sub, after] at kept

end Square

/-- **The error of one call**, with the request in superposition. -/
theorem mirrors_of_commutes [Fintype Z] [DecidableEq Z] [Fintype C] [DecidableEq C] {Ψ : TestCircuit C W}
    {g g' : Guard C W} {real ideal : Z → TestCircuit C (P ⊕ W)} {G : Symmetries C W} {C₀ C₁ : Set C} {budget : Budget}
    (commutes : ∀ z, (Square.mk Ψ g g' (real z) (ideal z)).Commutes G C₀)
    (within : ∀ z, (Square.mk Ψ g g' (real z) (ideal z)).Within budget C₁) (subset : C₀ ⊆ C₁) :
    Mirrors (fun _ => {φ | G.Invariant C₀ φ}) (Ψ.op n) (g.op n) (g'.op n) (budget.error n) (budget.leak n)
      (callOp n real) (callOp n ideal) := by
  have bySummands {φ ψ : Ket (Registers Z P n × Registers C W n)} {c : ℝ}
      (h : ∀ z, ‖atRequest φ z‖₂ ≤ c * ‖atRequest ψ z‖₂) : normSq φ ≤ c ^ 2 * normSq ψ := by
    rw [normSq_eq_sum_atRequest φ, normSq_eq_sum_atRequest ψ, mul_sum]
    exact sum_le_sum fun z _ => by simpa only [mul_pow, norm₂_sq] using pow_le_pow_left₀ (norm₂_nonneg _) (h z) 2
  refine ⟨fun ψ symmetric => bySummands fun z => ?_, fun ψ symmetric => bySummands fun z => ?_⟩ <;>
    simp only [atRequest_sub, onMemory_one, onMemory_mul, atRequest_callOp, atRequest_onMemory, atRequest_guard]
  · exact (commutes z).error_le (within z) subset (atRequest_mem symmetric z)
  · exact (commutes z).leak_le (within z) (atRequest_mem symmetric z)

end QuantumIdealCipher
