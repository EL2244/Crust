import Shared.Quantum.Circuits.Implementable

/-! # Controlled circuits

A circuit is controlled by controlling each of its gates. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {ι ι' κ μ : Type} [Fintype κ] {G G' : Set QGate}

/-- Applies `U c` to the qubits `ι` when the qubits `κ` hold `c`. -/
def selectedBy (U : (κ → Bool) → Op (ι → Bool)) : Op (κ ⊕ ι → Bool) :=
  of fun y x => controlled U (y ∘ Sum.inl, y ∘ Sum.inr) (x ∘ Sum.inl, x ∘ Sum.inr)

theorem selectedBy_onWires (w : ι ↪ ι') (U : (κ → Bool) → Op (ι → Bool)) :
    (selectedBy fun c => onWires w (U c)) = onWires ((Embedding.refl κ).sumMap w) (selectedBy U) := by
  ext y x
  have coe : ⇑((Embedding.refl κ).sumMap w) = Sum.map id w := rfl
  have agree : (∀ i, i ∉ Set.range ((Embedding.refl κ).sumMap w) → y i = x i) ↔
      ∀ i, i ∉ Set.range w → (y ∘ Sum.inr) i = (x ∘ Sum.inr) i := by simp [coe]
  by_cases h : ∀ i, i ∉ Set.range w → (y ∘ Sum.inr) i = (x ∘ Sum.inr) i
  · rw [onWires_of_agree _ (selectedBy U) (agree.2 h)]
    exact if_congr Iff.rfl (onWires_of_agree w _ h) rfl
  · rw [onWires_of_not_agree _ (selectedBy U) (mt agree.1 h)]
    exact ite_eq_right_iff.2 fun _ => onWires_of_not_agree w _ h

variable [Fintype ι]

theorem selectedBy_one : (selectedBy fun _ : κ → Bool => (1 : Op (ι → Bool))) = 1 := by
  ext y x
  rw [selectedBy, controlled_one]
  exact if_congr (Equiv.sumArrowEquivProdArrow κ ι Bool).injective.eq_iff rfl rfl

/-- `U`, controlled by one more qubit. -/
def withControl (U : Op (ι → Bool)) : Op (Unit ⊕ ι → Bool) := selectedBy fun c => if c () then U else 1

theorem withControl_one : withControl (1 : Op (ι → Bool)) = 1 := by simp only [withControl, ite_self, selectedBy_one]

theorem withControl_onWires [Fintype ι'] (w : ι ↪ ι') (U : Op (ι → Bool)) :
    withControl (onWires w U) = onWires ((Embedding.refl Unit).sumMap w) (withControl U) := by
  simp only [withControl, ← selectedBy_onWires, apply_ite (onWires w), onWires_one]

variable [DecidableEq ι] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

theorem selectedBy_mul (U V : (κ → Bool) → Op (ι → Bool)) : selectedBy U * selectedBy V = selectedBy fun c => U c * V c := by
  ext y x
  refine Eq.trans ?_ (congrFun (congrFun (controlled_mul U V) _) _)
  exact (Equiv.sumArrowEquivProdArrow κ ι Bool).sum_comp fun z =>
    controlled U (y ∘ Sum.inl, y ∘ Sum.inr) z * controlled V z (x ∘ Sum.inl, x ∘ Sum.inr)

theorem selectedBy_mulVec (U : (κ → Bool) → Op (ι → Bool)) (ψ : Ket (κ ⊕ ι → Bool)) (y : κ ⊕ ι → Bool) :
    (selectedBy U *ᵥ ψ) y = (U (y ∘ Sum.inl) *ᵥ fun x => ψ (Sum.elim (y ∘ Sum.inl) x)) (y ∘ Sum.inr) := by
  refine Eq.trans ?_ (controlled_mulVec U (fun z => ψ (Sum.elim z.1 z.2)) (y ∘ Sum.inl, y ∘ Sum.inr))
  exact ((Equiv.sumArrowEquivProdArrow κ ι Bool).symm.sum_comp fun z => selectedBy U y z * ψ z).symm

theorem isUnitary_selectedBy {U : (κ → Bool) → Op (ι → Bool)} (h : ∀ c, IsUnitary (U c)) : IsUnitary (selectedBy U) := by
  have adjoint : (selectedBy U)ᴴ = selectedBy fun c => (U c)ᴴ :=
    Matrix.ext fun y x => congrFun (congrFun (conjTranspose_controlled U) (y ∘ Sum.inl, y ∘ Sum.inr)) (x ∘ Sum.inl, x ∘ Sum.inr)
  rw [IsUnitary, IsIsometry, adjoint, selectedBy_mul, ← selectedBy_one]
  exact congrArg selectedBy (funext h)

theorem implements_selectedBy {V : (κ → Bool) → Op (ι ⊕ μ → Bool)} {U : (κ → Bool) → Op (ι → Bool)}
    (h : ∀ c, Implements (V c) (U c)) :
    Implements (onWires (Equiv.sumAssoc κ ι μ).symm.toEmbedding (selectedBy V)) (selectedBy U) := by
  refine implements_iff.2 fun y b x => ?_
  have assoc (y : κ ⊕ ι → Bool) (b : μ → Bool) :
      Sum.elim y b ∘ (Equiv.sumAssoc κ ι μ).symm = Sum.elim (y ∘ Sum.inl) (Sum.elim (y ∘ Sum.inr) b) := by
    ext (_ | _ | _) <;> rfl
  rw [onWires_equiv_apply, assoc, assoc]
  simp [selectedBy, controlled_apply, implements_iff.1 (h _)]

theorem withControl_mul (U V : Op (ι → Bool)) : withControl (U * V) = withControl U * withControl V := by
  simp only [withControl, selectedBy_mul]
  exact congrArg selectedBy (funext fun c => by split_ifs <;> simp)

variable {U : Op (ι → Bool)} {s a d : ℕ}

/-- If each gate can be controlled at the cost `c`, then a circuit can be controlled at `c` times its size. -/
theorem Implementable.control {c b : ℕ} (h : Implementable G U s a d)
    (gates : ∀ g ∈ G, Implementable G' (withControl g.matrix) c b c) : Implementable G' (withControl U) (c * s) (a + b) (c * s) := by
  have circuit (C : QCircuit G (ι ⊕ Fin a)) : Implementable G' (withControl C.op) (c * C.length) b (c * C.length) := by
    induction C with
    | nil => exact Implementable.one.congr withControl_one.symm
    | cons g C ih =>
      rw [QCircuit.op_cons, withControl_mul, PlacedGate.op, withControl_onWires]
      exact (ih.mul ((gates _ g.mem).onWires _)).mono le_rfl (max_self b).le le_rfl
  obtain ⟨C, size, -, hC⟩ := h
  refine (((circuit C).onWires _).hide (implements_selectedBy fun c => ?_)).mono (Nat.mul_le_mul_left c size) (by simp)
    (Nat.mul_le_mul_left c size)
  split_ifs
  exacts [hC, implements_one]

/-- A unitary on at most `k` qubits is one gate of `gatesOn k`. -/
theorem implementable_gatesOn {k : ℕ} (hU : IsUnitary U) (few : Fintype.card ι ≤ k) : Implementable (gatesOn k) U 1 a 1 := by
  let e := Fintype.equivFin ι
  have mem : QGate.mk _ (onWires e.toEmbedding U) ∈ gatesOn k := ⟨few, hU.onWires _⟩
  refine (Implementable.gate mem e.symm.toEmbedding).congr ((onWires_onWires ..).trans ?_)
  rw [show e.toEmbedding.trans e.symm.toEmbedding = Embedding.refl ι from Embedding.ext e.symm_apply_apply, onWires_refl]

theorem Implementable.control_gatesOn {k : ℕ} (h : Implementable (gatesOn k) U s a d) :
    Implementable (gatesOn (k + 1)) (withControl U) s a s :=
  (h.control (c := 1) (b := 0) fun g hg => implementable_gatesOn
    (isUnitary_selectedBy fun c => by split_ifs; exacts [hg.2, isUnitary_one]) (by have := hg.1; simp; omega)).mono
    (by omega) le_rfl (by omega)

end Shared.Quantum
