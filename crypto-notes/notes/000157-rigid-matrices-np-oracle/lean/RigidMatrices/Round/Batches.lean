import RigidMatrices.Claims.Statement
import RigidMatrices.Round.Tests

/-!
# Many equations for the price of a few

A batch of `g` equations is checked by one test, whose number of claims does not depend on `g`. So a batch costs `C k`
equations of the new system, for a constant `C` that does not depend on `g` either. The size `g` of a batch has the part
that the degree `t` of the norm has in the paper.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {K V α β : Type} [Field K] [Fintype K]

/-! ## Helper matrices -/

section
variable {Γ : Type} [Context Γ] {φ : Format} {C m : ℕ} {pre post : MatrixProperty K φ (V ⊕ Fin m)} {S : Stages K φ Γ}

/-- A condition on matrices is in NP. -/
def MatrixProperty.InNP (P : MatrixProperty K φ V) : Prop :=
  ∀ ⦃Γ : Type⦄ [Context Γ] (S : Stages K φ Γ) (x : V → ∀ γ, (S γ).Matrix),
    PolyAccessible S → (∀ v, PolyAccessible (x v)) → RigidMatrices.InNP fun γ => P (S γ) (x · γ)

variable (pre) in
/-- For every member of the families, the helpers `z` suit the matrices in the registers `H`. -/
def Helps {ν : ℕ} {S : Stage K φ ν} (H : V → Register S) (z : Fin m → S.OldFamily) : Prop :=
  ∀ σ ℓ, pre S (Sum.elim (fun v => (H v).value σ ℓ) (z · σ ℓ))

theorem helps_inNP (inNP : pre.InNP) (H : V → ∀ γ, Register (S γ)) (z : ∀ γ, Fin m → (S γ).OldFamily)
    (hS : PolyAccessible S := by checkable) (hH : ∀ v, PolyAccessible (H v) := by checkable)
    (hz : PolyAccessible z := by checkable) : InNP fun γ => Helps pre (H · γ) (z γ) := by
  have member := inNP (fun x : Σ x : Σ γ, BitVec (S γ).κ, BitVec (S x.1).j => S x.1.1)
    (fun v x => Sum.elim (fun v => (H v x.1.1).value x.1.2 x.2) (z x.1.1 · x.1.2 x.2) v) (by checkable)
    (by rintro (v | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> checkable)
  exact .forall_few (n := fun γ => 2 ^ (S γ).κ) (by checkable) (by checkable) <|
    .forall_few (n := fun x => 2 ^ (S x.1).j) (by checkable) (by checkable) member

/-- The prover finds helper matrices with the oracle, and decomposes them. -/
theorem attains_helpers (inNP : pre.InNP) (H : V → ∀ γ, Register (S γ)) (hS : PolyAccessible S := by checkable)
    (hH : ∀ v, PolyAccessible (H v) := by checkable) : Attains S fun γ =>
      (∃ z, Helps pre (H · γ) z) → ∃ Z : Fin m → Register (S γ), Helps pre (H · γ) fun k => (Z k).value := by
  have split : Attains (fun x : Σ γ, Fin m → (S γ).OldFamily => S x.1) fun x => ∀ k σ ℓ, Splits (S x.1).κ (x.2 k σ ℓ) :=
    .finite fun _ => .splits_old _
  refine .search _ (split.mono fun x split helps => ?_) (by checkable) (helps_inNP inNP _ _)
  choose Z same _ using fun k => Register.exists_of_splits (split k)
  exact ⟨Z, by simpa only [same] using helps⟩

/-- A test may ask for helper matrices, at no cost. -/
theorem Testable.helpers (h : Testable C pre post) (inNP : pre.InNP) :
    Testable C (fun _ S x => ∃ z, pre S (Sum.elim x z)) fun _ S x => ∃ z, post S (Sum.elim x z) := by
  have values {ν} {S : Stage K φ ν} (H : V → Register S) (Z : Fin m → Register S) (σ ℓ) :
      (fun v => (Sum.elim H Z v).value σ ℓ) = Sum.elim (fun v => (H v).value σ ℓ) fun k => (Z k).value σ ℓ :=
    Sum.comp_elim (Register.value · σ ℓ) H Z
  have recognizable : Recognizable (V := V ⊕ Fin m) fun _ _ H =>
      ∀ w, Helps pre (fun v => H (.inl v) w) fun k => (H (.inr k) w).value := by
    intro Γ _ S H hS hH
    have new := reads_new hH
    exact .forall_few (n := fun γ => (S γ).batches) (by checkable) (by checkable) <|
      helps_inNP (S := fun x : Σ γ, Fin (S γ).batches => S x.1) inNP _ fun x k => (H (.inr k) x.1 x.2).value
  have guessed := Enforceable.guess h (fun _ _ H => ∃ z, Helps pre H z)
    (fun _ _ H Z => Helps pre H fun k => (Z k).value) recognizable fun _ _ S H hS hH => .loop (attains_helpers inNP _)
  refine guessed.rename id (fun _ _ H _ can => ⟨?_, fun Z honest σ ℓ => values H Z σ ℓ ▸ honest σ ℓ⟩)
    fun _ _ H _ ⟨Z, holds⟩ σ ℓ => ⟨_, values H Z σ ℓ ▸ holds σ ℓ⟩
  choose z helps using can
  exact ⟨fun k σ ℓ => z σ ℓ k, helps⟩

end

/-! ## Batches -/

variable (claims : FewClaims K)

/-- The tables of the stage are valid, and have `O(log N)` places. -/
def Stage.Valid {ν : ℕ} (S : Stage K claims.φ ν) : Prop := S.n ≤ claims.c * (ν + 1) ∧ claims.Valid S.tables

/-- A batch of any number of instances of `P` costs `C k` equations, once `k` is large. -/
def Batched (P : MatrixProperty K claims.φ α) : Prop :=
  ∃ C, ∀ g, 0 < g → ∃ κ₀, Testable (V := Fin g × α) C (fun _ S x => S.Valid claims ∧ ∀ i, P S fun a => x (i, a))
    fun _ S x => S.Valid claims → κ₀ ≤ S.κ → ∀ i, P S fun a => x (i, a)

variable {claims}

omit [Field K] [Fintype K] in
/-- For large `k`, the error of a product cannot bridge any fixed fraction of `N`. -/
theorem Stage.mul_error_lt {φ : Format} {ν gap : ℕ} (S : Stage K φ ν) (large : 4 * gap ≤ S.κ) :
    gap * S.error < 2 ^ ν := by
  have pos : 0 < 2 ^ ν / 2 ^ S.κ :=
    Nat.div_pos (Nat.pow_le_pow_right two_pos (by have := S.κ_le; omega)) (Nat.two_pow_pos _)
  calc _ = 4 * gap * (2 ^ ν / 2 ^ S.κ) := by rw [Stage.error]; ring
    _ < 2 ^ S.κ * (2 ^ ν / 2 ^ S.κ) := Nat.mul_lt_mul_of_pos_right (large.trans_lt Nat.lt_two_pow_self) pos
    _ ≤ _ := Nat.mul_div_le ..

/-- The oracle can check that the tables are valid, and that a condition holds for each member of a batch. -/
theorem batch_inNP [Data α] [Word α] [Finite α] {P : Condition K claims.φ α} (inNP : ConditionInNP P) {g : ℕ}
    (place : Fin g × α → V) :
    MatrixProperty.InNP fun _ S x => S.Valid claims ∧ ∀ i, P S.tables fun a => x (place (i, a)) := by
  intro Γ _ S x hS hx
  have few : Logarithmic fun γ : {γ // (S γ).n ≤ claims.c * (logOrder γ + 1)} => (S γ.1).n := ⟨_, Subtype.property⟩
  refine (Checks.andThen (P := fun γ => (S γ).n ≤ claims.c * (logOrder γ + 1))
    (Q := fun γ _ => claims.Valid (S γ).tables ∧ ∀ i, P (S γ).tables fun a => x (place (i, a)) γ) (by checkable)
    ?_).congr fun _ => by simp only [Stage.Valid, exists_prop, and_assoc]
  exact (claims.valid_inNP (by checkable) few (by checkable)).and <| .forall_finite fun _ =>
    inNP (by checkable) few (by checkable) (.of_forall fun _ => by checkable)

namespace Batched

variable {P Q : MatrixProperty K claims.φ α}

theorem congr (h : Batched claims P) (same : ∀ ⦃ν⦄ (S : Stage K claims.φ ν) x, Q S x ↔ P S x) : Batched claims Q :=
  (funext fun _ => funext₂ fun S x => propext (same S x) : Q = P) ▸ h

theorem comp (h : Batched claims P) (f : α → β) : Batched claims fun _ S (x : β → _) => P S fun a => x (f a) :=
  Exists.imp (fun _ h g pos => (h g pos).imp fun _ h => h.comp (Prod.map id f)) h

theorem and : Batched claims P → Batched claims Q → Batched claims fun _ S x => P S x ∧ Q S x := by
  refine fun ⟨C, hP⟩ ⟨C', hQ⟩ => ⟨C + C', fun g pos => ?_⟩
  obtain ⟨κ₀, hP⟩ := hP g pos
  obtain ⟨κ₁, hQ⟩ := hQ g pos
  exact ⟨κ₀ + κ₁, (hP.and hQ).rename id (fun _ _ _ ⟨valid, holds⟩ => ⟨⟨valid, (holds · |>.1)⟩, valid, (holds · |>.2)⟩)
    fun _ _ _ holds valid large i => ⟨holds.1 valid (by omega) i, holds.2 valid (by omega) i⟩⟩

/-- **The reductions to claims that the algebra provides can be run on decomposed families.** -/
theorem of_reduces [Data α] [Word α] [Finite α] {P : Condition K claims.φ α}
    (h : ReducesToClaims claims.Valid P claims.claims) : Batched claims fun _ S => P S.tables := by
  obtain ⟨helpers, Helped, batching, inNP⟩ := h
  obtain ⟨C, testable⟩ := testable_test K claims.φ
  refine ⟨claims.claims * C, fun g pos => ?_⟩
  obtain ⟨t, gap, correct⟩ := batching.exists_test g pos
  -- Run the test on the batch and its helpers,
  let place (p : Fin g × (α ⊕ Fin helpers)) : Fin g × α ⊕ Fin (g * helpers) :=
    p.2.map (p.1, ·) fun k => finProdFinEquiv (p.1, k)
  have helped : Testable (V := Fin g × α ⊕ Fin (g * helpers)) (claims.claims * C)
      (fun _ S x => S.Valid claims ∧ ∀ i, Helped S.tables fun a => x (place (i, a)))
      fun _ S x => S.Valid claims → 4 * gap ≤ S.κ → ∀ i, P S.tables fun a => x (.inl (i, a)) :=
    (testable t).rename place (fun _ _ _ ⟨valid, helped⟩ _ runs => (correct valid.2 runs).1 rfl helped)
      fun _ S _ ⟨_, runs, passes⟩ valid large => (correct valid.2 runs).2 (S.mul_error_lt large) passes
  -- and let the prover find the helpers.
  refine ⟨4 * gap, (helped.helpers (batch_inNP inNP place)).rename id (fun _ S x ⟨valid, holds⟩ => ?_)
    fun _ _ _ ⟨_, holds⟩ => holds⟩
  choose z helps using fun i => batching.exists_helpers valid.2 (holds i)
  refine ⟨fun k => z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, valid, fun i => ?_⟩
  refine (congrArg (Helped S.tables) (funext ?_)).mp (helps i)
  rintro (a | k) <;> simp only [place, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, id]

/-- An equality is a sum with zero. -/
theorem equality : Batched claims fun _ _ (x : Fin 2 → _) => x 0 = x 1 := by
  obtain ⟨C, batched⟩ := of_reduces claims.sum
  refine ⟨C, fun g pos => (batched g pos).imp fun κ₀ h => ?_⟩
  have sums : Testable (K := K) (φ := claims.φ) (V := Fin g × Fin 2 ⊕ Fin 1) C
      (fun _ S x => S.Valid claims ∧ ∀ i, x (.inr 0) + x (.inl (i, 0)) = x (.inl (i, 1)))
      fun _ S x => S.Valid claims → κ₀ ≤ S.κ → ∀ i, x (.inr 0) + x (.inl (i, 0)) = x (.inl (i, 1)) :=
    h.rename (fun p : Fin g × Fin 3 => (![.inr 0, .inl (p.1, 0), .inl (p.1, 1)] : Fin 3 → Fin g × Fin 2 ⊕ Fin 1) p.2)
      (fun _ _ _ holds => by exact holds) fun _ _ _ holds => by exact holds
  exact (implementable_operation .zero sums).rename id
    (fun _ _ _ holds z (zero : z 0 = 0) => by simpa [zero] using holds)
    fun _ _ _ ⟨z, (zero : z 0 = 0), holds⟩ => by simpa [zero] using holds

end Batched

end RigidMatrices.Round
