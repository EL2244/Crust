import RigidMatrices.Round.Lifting
import RigidMatrices.Round.Operations

/-!
# Running a test on decomposed families

The instructions of a test are cheap, however many there are. Only its claims are written out, at `O(k)` equations each.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {K V : Type} [Field K] [Fintype K] {φ : Format} {C : ℕ} {pre post : MatrixProperty K φ V}

/-- One instruction can be put before a test, at no cost. -/
theorem Testable.instruction (h : Testable C pre post) (i : Instruction φ V) :
    Testable C (fun _ S x => ∀ y, i.Step S.tables 0 x y → pre S y)
      fun _ S x => ∃ y, i.Step S.tables S.error x y ∧ post S y := by
  classical
  cases i with
  | set target op =>
    refine (implementable_operation op (h.comp fun v => if v = target then .inr 0 else .inl v)).rename id
      (fun _ _ _ holds z result => holds _ ⟨z 0, result, ?_⟩)
      fun _ _ _ ⟨z, result, holds⟩ => ⟨_, ⟨z 0, result, ?_⟩, holds⟩
    all_goals exact funext fun _ => apply_ite ..
  | lift targets source =>
    refine (implementable_lift source (h.comp fun v => (targets v).elim (.inl v) .inr)).rename id
      (fun _ _ _ holds z lift => holds _ ⟨z, lift.1, lift.2, ?_⟩)
      fun _ _ _ ⟨z, lift, holds⟩ => ⟨_, ⟨z, lift.1, lift.2, ?_⟩, holds⟩
    all_goals exact funext fun v => by cases targets v <;> rfl

/-- So can a program. -/
theorem Testable.program (h : Testable C pre post) (p : List (Instruction φ V)) :
    Testable C (fun _ S x => ∀ y, Runs S.tables 0 x p y → pre S y)
      fun _ S x => ∃ y, Runs S.tables S.error x p y ∧ post S y := by
  induction p generalizing pre post with
  | nil => exact h.rename id (fun _ _ x holds => holds x rfl) fun _ _ x holds => ⟨x, rfl, holds⟩
  | cons i p ih =>
    exact (ih (h.instruction i)).rename id (fun _ _ _ holds x' runs y step => holds y ⟨x', runs, step⟩)
      fun _ _ _ ⟨x', runs, y, step, holds⟩ => ⟨y, ⟨x', runs, step⟩, holds⟩

/-- A claim takes `O(k)` equations for each batch. Here no factor that depends on `k` is ignored. A register is given by
its sparse part and the addresses of its factors. -/
theorem expressible_claim {Γ : Type} [Context Γ] (code : CodeName) (S : Stages K φ Γ)
    (H : ∀ γ, Fin φ.length → Fin (S γ).batches → (S γ).SparsePart × ℕ × ℕ) (hS : Accessible S) (hH : Accessible H) :
    Expressible (fun γ => (S γ).languageWith 0) (fun γ => 2 ^ (S γ).κ * (S γ).batches) (fun _ => 0) fun γ y => ∀ w σ ℓ,
      (S γ).tables.Member code fun k => Register.value ⟨(H γ k w).1, y (H γ k w).2.1, y (H γ k w).2.2⟩ σ ℓ := by
  refine (Expressible.all (n := fun γ => (S γ).batches) (w := fun γ => 2 ^ (S γ).κ * (0 + 1))
    (v := fun γ => 2 ^ (S γ).κ * 0) (by checkable) ?_).absorb (.const 2) (fun γ => ?_) (by simp)
  · simp only [forall_bits (κ := (S _).κ)]
    refine .all (w := fun _ => 0) (v := fun _ => 0) (by checkable) (.member (by checkable) code fun k => ?_)
    exact isTerm_value _ _ _ _
  · have := Nat.le_mul_of_pos_left (S γ).batches (Nat.two_pow_pos (S γ).κ)
    rw [Nat.zero_add, Nat.mul_one, Nat.mul_add_one, Nat.mul_comm (S γ).batches]
    omega

variable (K φ) in
/-- The constant does not depend on where the claim is used, because the bound above was for all registers at once. -/
theorem testable_claim (code : CodeName) :
    ∃ C, Testable (K := K) (φ := φ) C (fun _ S => S.tables.Member code) fun _ S => S.tables.Member code := by
  obtain ⟨c, R, h⟩ := expressible_claim
    (Γ := Σ x : Σ ν : ℕ, Stage K φ (logOrder ν), Fin φ.length → Fin x.2.batches → x.2.SparsePart × ℕ × ℕ)
    code (·.1.2) (·.2) (by checkable) (by checkable)
  refine ⟨2 ^ c, fun _ S H => ∀ w σ ℓ, S.tables.Member code fun k => (H k w).value σ ℓ, fun _ _ _ _ holds => holds,
    fun Γ _ S H hS hH => ?_, fun _ _ _ _ _ _ => .of_ready fun _ _ holds => holds⟩
  choose G a b hG ha hb same using hH
  obtain rfl := funext same
  refine ⟨c, (ExpressibleBy.comp (L := fun x => x.1.2.language) ⟨R, h.checks, h.sound, h.complete⟩
    (fun γ => ⟨⟨logOrder γ, S γ⟩, fun k w => (G k γ w, a k γ w, b k γ w)⟩) (by checkable) fun _ => rfl).mono
    (fun γ => ?_) (by simp)⟩
  exact Nat.add_le_add_left (m := _ * _)
    ((Nat.pow_le_pow_left (Nat.le_add_left 2 (S γ).κ) c).trans (Nat.le_mul_of_pos_right _ (S γ).steps.succ_pos)) _

variable (K φ) in
/-- **The cost of a test is `O(k)` for each of its claims,** whatever its program. -/
theorem testable_test : ∃ C, ∀ {α : Type} {m : ℕ} (t : Test φ α m), Testable (K := K) (m * C)
    (fun _ S x => ∀ y, Runs S.tables 0 (x ∘ t.input) t.program y → t.Passes S.tables y)
    fun _ S x => ∃ y, Runs S.tables S.error (x ∘ t.input) t.program y ∧ t.Passes S.tables y := by
  choose C claim using testable_claim K φ
  have le (code) : C code ≤ ∑ code, C code := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  refine ⟨∑ code, C code, fun t => ?_⟩
  have claims := Testable.all fun i => ((claim (t.code i)).of_le (le _)).comp (t.claimed i)
  exact (claims.program t.program).comp t.input

end RigidMatrices.Round
