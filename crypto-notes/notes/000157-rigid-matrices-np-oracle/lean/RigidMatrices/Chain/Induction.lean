import RigidMatrices.Chain.Counter
import RigidMatrices.Prover.Rules

/-!
# An induction of exponential length

Suppose that the values of a counter that have proofs form an unbroken chain from zero, and that the prover can add one
link to any chain. It has no time to add all the links. But it can find the last one by binary search, and try to add
just one more. So every value has a proof, or the prover aborts.
-/

noncomputable section

namespace RigidMatrices

/-- The value `i` is zero, or the value before it has the property `P`. -/
def Follows {l : ℕ} (P : (Fin l → Bool) → Prop) (i : Fin l → Bool) : Prop :=
  (∀ k, i k = false) ∨ ∃ before, IsSuccessor before i ∧ P before

/-- An unbroken chain contains all values below any of its links. -/
theorem of_unbroken {l : ℕ} {P : (Fin l → Bool) → Prop} (unbroken : ∀ i, P i → Follows P i) {i k : Fin l → Bool}
    (link : P i) (le : Nat.ofBits k ≤ Nat.ofBits i) : P k := by
  obtain ⟨gap, e⟩ := Nat.exists_eq_add_of_le le
  induction gap generalizing i with
  | zero => exact ofBits_injective e ▸ link
  | succ gap ih =>
    obtain zero | ⟨before, successor, link⟩ := unbroken i link
    · have : Nat.ofBits i = 0 := Nat.zero_of_testBit_eq_false (by simp [Nat.testBit_ofBits, zero])
      omega
    · have := successor.ofBits_eq
      exact ih link (by omega) (by omega)

variable {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} {Γ : Type} [Context Γ] {l : Γ → ℕ}
  {Valid : Γ → Prop} {P : ∀ γ, (Fin (l γ) → Bool) → Prop}

/-- **Induction along a counter**, on the inputs that are `Valid`. -/
theorem OrAborts.counter_induction (hl : PolyAccessible l) (small : PolySize l)
    (hP : InNP fun x : Σ γ, Fin (l γ) → Bool => P x.1 x.2) (unbroken : ∀ γ, Valid γ → ∀ i, P γ i → Follows (P γ) i)
    (step : OrAborts Hard fun x : Σ γ, Fin (l γ) → Bool => Valid x.1 → Follows (P x.1) x.2 → P x.1 x.2) :
    OrAborts Hard fun γ => Valid γ → ∀ i, P γ i := by
  -- The prover starts the chain at zero.
  have start : OrAborts Hard fun γ => Valid γ → ∃ i, P γ i :=
    (step.comp (fun γ => ⟨γ, fun _ => false⟩) (by checkable) fun _ => rfl).mono
      fun _ step valid => ⟨_, step valid (.inl fun _ => rfl)⟩
  -- It can go on from any one link.
  have next : OrAborts Hard fun x : Σ γ, Fin (l γ) → Bool =>
      (∃ i, IsSuccessor x.2 i) → Valid x.1 → P x.1 x.2 → ∃ i, IsSuccessor x.2 i ∧ P x.1 i :=
    .search (by checkable) (by checkable) <|
      (step.comp (fun y : Σ x : Σ γ, Fin (l γ) → Bool, Fin (l x.1) → Bool => ⟨y.1.1, y.2⟩) (by checkable)
        fun _ => rfl).mono fun y step successor valid link => ⟨y.2, successor, step valid (.inr ⟨_, successor, link⟩)⟩
  -- It does so from the last link, which therefore has no value above it.
  have finish : OrAborts Hard fun γ => (∃ i, P γ i) → Valid γ → ∀ k, P γ k := by
    refine .largest hl small hP (next.mono fun ⟨γ, i⟩ next link last valid k => ?_)
    refine of_unbroken (unbroken γ valid) link (not_lt.1 fun above => ?_)
    obtain ⟨i', successor, link'⟩ := next (exists_isSuccessor above) valid link
    exact (last i' link').not_gt (successor.ofBits_eq ▸ Nat.lt_succ_self _)
  exact start.combine finish fun _ start finish valid => finish (start valid) valid

end RigidMatrices
