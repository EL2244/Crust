import TwoWeak.Circuits.Substitution

/-!
# Building factors into a distinguisher

Lemma 8.4: a distinguisher for a product becomes a distinguisher for one factor, which evaluates the other factors itself. This
file treats functions and unitaries, for which each oracle of a product is the product of the oracles of the factors.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
variable {Name G : Type} [Group G] {A : Access Name G} {δ : ℝ} {s c Q : ℕ} {a b : G} {p : G → ℝ}

/-- The constant that the `O` hides in Lemmas 8.4 and 8.5. -/
@[irreducible] def overhead : ℕ := 10 ^ 4

theorem overhead_pos : 0 < overhead := by simp [overhead]

theorem overhead_sq : overhead ^ 2 = 10 ^ 8 := by norm_num [overhead]

namespace Access

/-- `g` is a product of elements that have circuits for their oracles, and the sizes of these circuits add up to at most `c`. -/
inductive IsWord (A : Access Name G) (δ : ℝ) : ℕ → G → Prop
  | one {c : ℕ} : IsWord A δ c 1
  | member {c : ℕ} {g : G} : 0 < c → (∀ a, A.arity a ≤ c) → (∀ a, A.Realizes δ (fun _ => A.oracle g a) (c + c) 0) → IsWord A δ c g
  | mul {c c' : ℕ} {g g' : G} : IsWord A δ c g → IsWord A δ c' g' → IsWord A δ (c + c') (g * g')

theorem IsWord.mono {c' : ℕ} (h : A.IsWord δ c a) (le : c ≤ c') : A.IsWord δ c' a := by
  simpa only [Nat.add_sub_cancel' le, mul_one] using h.mul (.one (c := c' - c))

theorem IsWord.eq_one_or_arity_le (h : A.IsWord δ c a) : a = 1 ∨ 0 < c ∧ ∀ name, A.arity name ≤ c := by
  induction h with
  | one => exact .inl rfl
  | member pos arity _ => exact .inr ⟨pos, arity⟩
  | mul _ _ ih ih' =>
    rcases ih with rfl | ⟨_, arity⟩
    · exact ih'.imp (by simp +contextual) fun ⟨_, arity⟩ => ⟨by omega, fun name => (arity name).trans (by omega)⟩
    · exact .inr ⟨by omega, fun name => (arity name).trans (by omega)⟩

theorem HasCircuitSize.isWord {μ : Law G} (h : A.HasCircuitSize c μ) (pos : 0 < c) : ∀ g ∈ μ.support, A.IsWord δ c g :=
  fun g mem => .member pos (fun a => (h g mem a).1) fun a =>
    let ⟨C, size, exact⟩ := (h g mem a).2
    .const ⟨C, size, C.depthAtMost_length, exact⟩

/-- A query to `a g b` can be answered with two queries to `g`, at a cost proportional to the sizes of `a` and `b`. -/
def AllowsWiring (A : Access Name G) : Prop :=
  ∀ ⦃δ : ℝ⦄ ⦃c : ℕ⦄ ⦃a b : G⦄, 0 < c → (∀ name, A.arity name ≤ c) → A.IsWord δ c a → A.IsWord δ c b →
    ∀ name, A.Realizes δ (fun g => A.oracle (a * g * b) name) (overhead * c) 2

/-- **Lemma 8.4.** With twice as many queries to `g`, a slightly larger distinguisher runs the given one on `a g b`. -/
theorem IsTest.wire (h : A.IsTest s Q p) (wiring : A.AllowsWiring) (ha : A.IsWord δ c a) (hb : A.IsWord δ c b) :
    A.IsNearTest δ (s + Q * (overhead * c)) (2 * Q) fun g => p (a * g * b) := by
  by_cases large : 0 < c ∧ ∀ name, A.arity name ≤ c
  · exact (h.substitute (wiring large.1 large.2 ha hb)).mono le_rfl (Nat.mul_comm Q 2).le
  · rw [ha.eq_one_or_arity_le.resolve_right large, hb.eq_one_or_arity_le.resolve_right large]
    exact ⟨p, h.mono (by omega) (by omega), fun g => by simp only [one_mul, mul_one, sub_self, abs_zero]; positivity⟩

/-- Suppose that each oracle of a product is the product of the oracles of the factors, in the same or in the reverse order. -/
theorem allowsWiring_of_multiplicative (unitary : A.HasUnitaryOracles) (one : ∀ name, A.oracle 1 name = 1)
    (mul : ∀ name, (∀ g h, A.oracle (g * h) name = A.oracle g name * A.oracle h name) ∨
      ∀ g h, A.oracle (g * h) name = A.oracle h name * A.oracle g name) : A.AllowsWiring := by
  intro δ c a b pos _ ha hb name
  have product {x y : G → G} {s s' q q' : ℕ} (hx : A.Realizes δ (fun g => A.oracle (x g) name) s q)
      (hy : A.Realizes δ (fun g => A.oracle (y g) name) s' q') :
      A.Realizes δ (fun g => A.oracle (x g * y g) name) (s + s') (q + q') := by
    rcases mul name with mul | mul <;> simp only [mul]
    exacts [hx.mul hy, (hy.mul hx).mono (by omega) (by omega)]
  have word {c : ℕ} {a : G} (h : A.IsWord δ c a) : A.Realizes δ (fun _ => A.oracle a name) (c + c) 0 := by
    induction h with
    | one => exact one name ▸ Realizes.one.mono (Nat.zero_le _) le_rfl
    | member _ _ circuits => exact circuits name
    | mul _ _ ih ih' => exact (product ih ih').mono (by omega) le_rfl
  exact (product (product (word ha) (.query unitary name)) (word hb)).mono (by rw [overhead]; omega) (by omega)

end Access

theorem allowsWiring_functionGroupAccess (n ℓ : ℕ) : (functionGroupAccess n ℓ).AllowsWiring := by
  refine Access.allowsWiring_of_multiplicative (isLawful_functionGroupAccess n ℓ).unitary (fun _ => ?_)
    fun _ => .inr fun f f' => ?_
  · rw [← onQubits_one, ← basisMap_id]
    exact congrArg (onQubits ∘ basisMap) (funext fun z => Prod.ext rfl (add_zero z.2))
  · simp only [← onQubits_mul, standardOracle, basisMap_mul_basisMap]
    exact congrArg (onQubits ∘ basisMap) (funext fun z => Prod.ext rfl (add_assoc z.2 _ _).symm)

theorem allowsWiring_unitaryAccess (S : Set UnitaryOracle) (n : ℕ) : (unitaryAccess S n).AllowsWiring := by
  have one (form : Form) : form.of (1 : Unitary n).1 = 1 := by cases form <;> simp [Form.of]
  have mul (form : Form) : (∀ U V : Unitary n, form.of (U * V).1 = form.of U.1 * form.of V.1) ∨
      ∀ U V : Unitary n, form.of (U * V).1 = form.of V.1 * form.of U.1 := by
    cases form
    exacts [.inl fun _ _ => rfl, .inr fun U V => conjTranspose_mul U.1 V.1,
      .inl fun U V => Matrix.map_mul (f := starRingEnd ℂ) (L := U.1) (M := V.1), .inr fun U V => transpose_mul U.1 V.1]
  refine Access.allowsWiring_of_multiplicative (hasUnitaryOracles_unitaryAccess S n) (fun _ => ?_) fun name => ?_
  · simp only [one, ite_self, controlled_one, onQubits_one]
  · refine (mul name.1.form).imp ?_ ?_ <;> intro mul U V <;> simp only [← onQubits_mul, controlled_mul, mul] <;>
      exact congrArg (onQubits ∘ controlled) (funext fun _ => by split_ifs <;> simp)

end TwoWeak
