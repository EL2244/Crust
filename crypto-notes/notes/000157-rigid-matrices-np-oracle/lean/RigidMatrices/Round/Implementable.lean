import RigidMatrices.Round.Sums

/-!
# Implementing an operation

From here on we forget how a family is decomposed, and speak of the matrices that the registers hold. As in the paper,
a gadget *implements* an operation if it reduces every claim on the result to a claim on a new register.
-/

noncomputable section

namespace RigidMatrices.Round

variable {K V V' : Type} [Field K] [Fintype K] {φ : Format} {C C' m m' : ℕ}

/-- Four products of thin factors have at most this rank. It bounds the error of a product. -/
def Stage.error {ν : ℕ} (S : Stage K φ ν) : ℕ := 4 * (2 ^ ν / 2 ^ S.κ)

/-- A condition on matrices that are indexed by `V`. -/
abbrev MatrixProperty (K : Type) (φ : Format) (V : Type) : Type := ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), (V → S.Matrix) → Prop

/-- `Enforceable`, for conditions on matrices that are to hold for every member of the families. -/
def Testable (C : ℕ) (pre post : MatrixProperty K φ V) : Prop :=
  Enforceable C (fun _ S (H : V → _) => ∀ σ ℓ, pre S fun v => Register.value (H v) σ ℓ)
    fun _ S H => ∀ σ ℓ, post S fun v => Register.value (H v) σ ℓ

namespace Testable

variable {pre post pre' post' : MatrixProperty K φ V}

theorem of_le (h : Testable C pre post) (le : C ≤ C') : Testable C' pre post := Enforceable.of_le h le

/-- The matrices can be renamed, and the conditions replaced by a stronger and a weaker one. -/
theorem rename {pre post : MatrixProperty K φ V'} (h : Testable C pre post) (f : V' → V)
    (before : ∀ ⦃ν⦄ (S : Stage K φ ν) x, pre' S x → pre S fun v => x (f v))
    (after : ∀ ⦃ν⦄ (S : Stage K φ ν) (x : V → _), (post S fun v => x (f v)) → post' S x) : Testable C pre' post' :=
  Enforceable.rename h f (fun _ S _ _ holds σ ℓ => before S _ (holds σ ℓ))
    fun _ S _ _ holds σ ℓ => after S _ (holds σ ℓ)

theorem comp {pre post : MatrixProperty K φ V'} (h : Testable C pre post) (f : V' → V) :
    Testable C (fun _ S x => pre S fun v => x (f v)) fun _ S (x : V → _) => post S fun v => x (f v) :=
  h.rename f (fun _ _ _ => id) fun _ _ _ => id

theorem and (h : Testable C pre post) (h' : Testable C' pre' post') :
    Testable (C + C') (fun _ S x => pre S x ∧ pre' S x) fun _ S x => post S x ∧ post' S x :=
  (Enforceable.and h h').rename id (fun _ _ _ _ holds => ⟨fun σ ℓ => (holds σ ℓ).1, fun σ ℓ => (holds σ ℓ).2⟩)
    fun _ _ _ _ holds σ ℓ => ⟨holds.1 σ ℓ, holds.2 σ ℓ⟩

theorem all {P : Fin m → MatrixProperty K φ V} (h : ∀ i, Testable C (P i) (P i)) :
    Testable (m * C) (fun _ S x => ∀ i, P i S x) fun _ S x => ∀ i, P i S x := by
  induction m with
  | zero =>
    exact (Enforceable.nothing.of_le (Nat.zero_le _)).rename id (fun _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ _ i => i.elim0
  | succ m ih =>
    rw [Nat.succ_mul]
    exact ((ih fun i => h i.succ).and (h 0)).rename id (fun _ _ _ holds => ⟨fun i => holds i.succ, holds 0⟩)
      fun _ _ _ holds => Fin.cases holds.2 holds.1

end Testable

/-- Cheap gadgets compute matrices `z` from the matrices `x`. The honest prover gets `Result` without error, and any
prover with an error of low rank. -/
def Implementable (Result : ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), ℕ → (V → S.Matrix) → (Fin m → S.Matrix) → Prop) : Prop :=
  ∀ ⦃C pre post⦄, Testable (V := V ⊕ Fin m) C pre post →
    Testable C (fun _ S x => ∀ z, Result S 0 x z → pre S (Sum.elim x z))
      fun _ S x => ∃ z, Result S S.error x z ∧ post S (Sum.elim x z)

/-- Cheap gadgets add registers that are `Honest` if the prover is, and `Checked` in any case. -/
def Supplies (Honest Checked : ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), (V → Register S) → (Fin m → Register S) → Prop) : Prop :=
  ∀ ⦃C pre post⦄, Enforceable (V := V ⊕ Fin m) C pre post →
    Enforceable C (fun _ S H => ∀ Z, Honest S H Z → pre S (Sum.elim H Z))
      fun _ S H => ∃ Z, Checked S H Z ∧ post S (Sum.elim H Z)

theorem Supplies.nothing : Supplies (K := K) (φ := φ) (V := V) (m := 0) (fun _ _ _ _ => True) fun _ _ _ _ => True := by
  have same {A : Type} (H : V → A) : (fun v => H (Sum.elim id Fin.elim0 v)) = Sum.elim H Fin.elim0 :=
    funext (Sum.rec (fun _ => rfl) fun i => i.elim0)
  exact fun _ _ _ h => h.rename (Sum.elim id Fin.elim0) (fun _ _ H _ holds => same H ▸ holds _ trivial)
    fun _ _ H _ holds => ⟨Fin.elim0, trivial, same H ▸ holds⟩

/-- Every operation is implemented in the same way: the prover supplies some registers, and each result is a sum. -/
theorem Supplies.implementable {Honest Checked}
    (supplies : Supplies (K := K) (φ := φ) (V := V) (m := m') Honest Checked)
    {Result : ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), ℕ → (V → S.Matrix) → (Fin m → S.Matrix) → Prop}
    (terms : Fin m → List (Summand φ (V ⊕ Fin m')))
    (sparse : ∀ ⦃ν⦄ (S : Stage K φ ν) G k σ ℓ, S.Ready → Sparse (2 ^ (ν / 8)) (knownSum (S := S) (terms k) G σ ℓ))
    (complete : ∀ ⦃ν⦄ (S : Stage K φ ν) H Z σ ℓ, S.tables.Lifts → Honest S H Z →
      Result S 0 (fun v => (H v).value σ ℓ) fun k => sumOf (terms k) (Sum.elim H Z) σ ℓ)
    (sound : ∀ ⦃ν⦄ (S : Stage K φ ν) H Z σ ℓ, S.tables.Lifts → Checked S H Z →
      Result S S.error (fun v => (H v).value σ ℓ) fun k => sumOf (terms k) (Sum.elim H Z) σ ℓ) :
    Implementable Result := by
  intro C pre post h
  have values {ν} {S : Stage K φ ν} (H : (V ⊕ Fin m') ⊕ Fin m → Register S) (σ ℓ) :
      (fun v => (H (Sum.map .inl id v)).value σ ℓ) =
        Sum.elim (fun v => (H (.inl (.inl v))).value σ ℓ) fun k => (H (.inr k)).value σ ℓ :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  -- The later gadgets ignore the supplied registers.
  have later := h.comp (Sum.map (Sum.inl (β := Fin m')) id)
  simp only [Testable, values] at later
  refine (supplies (later.sums terms)).rename id ?_ ?_
  · refine fun _ S H ready holds Z honest => ⟨fun k σ ℓ => sparse S _ k σ ℓ ready, fun Y sums σ ℓ => ?_⟩
    refine holds σ ℓ (fun k => (Y k).value σ ℓ) ?_
    simpa only [sums, id] using complete S H Z σ ℓ ready.lifts honest
  · rintro _ S H lifts ⟨Z, checked, Y, sums, holds⟩ σ ℓ
    refine ⟨fun k => (Y k).value σ ℓ, ?_, holds σ ℓ⟩
    simpa only [sums, id] using sound S H Z σ ℓ lifts checked

end RigidMatrices.Round
