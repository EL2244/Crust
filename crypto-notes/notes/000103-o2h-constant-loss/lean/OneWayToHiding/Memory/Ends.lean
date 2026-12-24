import OneWayToHiding.Memory.Clock

/-! # Preparing the registers, and measuring them -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m n : ℕ} {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

/-! ## One gate on each ancilla -/

def product (φ : W → Ket Bool) : Ket (W → Bool) := fun c => ∏ w, φ w (c w)

theorem onQubit_product (w : W) (M : Op Bool) (ψ : Ket (Q → Bool)) (φ : W → Ket Bool) :
    onQubit (.inr w) (fun _ => M) *ᵥ sideBySide ψ (product φ) = sideBySide ψ (product (update φ w (M *ᵥ φ w))) := by
  refine ext_elim fun z c => ?_
  have split (χ : Ket Bool) (v : Bool) : product (update φ w χ) (update c w v) = χ v * ∏ w' ∈ Finset.univ.erase w, φ w' (c w') := by
    rw [product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), update_self, update_self]
    exact congrArg _ (Finset.prod_congr rfl fun w' h => by simp only [update_of_ne (Finset.ne_of_mem_erase h)])
  have before := split (φ w)
  have after := split (M *ᵥ φ w) (c w)
  rw [update_eq_self] at before after
  simp only [onQubit_mulVec, Sum.update_elim_inr, sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr, before, after, Sum.elim_inr]
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

def onEach (U : W → Op Bool) : Program a b (Q ⊕ W) := Finset.univ.toList.map fun w => .gate (onQubit (.inr w) fun _ => U w)

theorem onEach_zeros {U : W → Op Bool} (unitary : ∀ w, IsUnitary (U w)) (O side : Oracle a b) (S : Set (Bits a))
    (ψ : Ket (Q → Bool)) :
    (onEach U).op O side S *ᵥ sideBySide ψ zeros = sideBySide ψ (product fun w => U w *ᵥ ket false) := by
  have some {L : List W} (nodup : L.Nodup) (φ : W → Ket Bool) :
      Program.op O side S (L.map fun w => .gate (onQubit (.inr w) fun _ => U w)) *ᵥ sideBySide ψ (product φ) =
        sideBySide ψ (product fun w => if w ∈ L then U w *ᵥ φ w else φ w) := by
    induction L generalizing φ with
    | nil => simp
    | cons w L ih =>
      obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
      rw [List.map_cons, Program.op_cons, (isGate_onQubit [] (by simp) (by simp) (fun _ _ _ => rfl) fun _ => unitary w).op_gate,
        ← mulVec_mulVec, onQubit_product, ih nodup]
      congr 2; funext w'
      by_cases e : w' = w <;> simp [e, fresh]
  have start : (zeros : Ket (W → Bool)) = product fun _ => ket false := funext fun c => by
    simp [zeros, product, ket_apply, Fintype.prod_boole, funext_iff]
  simp only [onEach, start, some (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ, ite_true]

/-! ## Preparing -/

theorem norm_plus_sq : ‖plus‖ ^ 2 = 2⁻¹ := by
  rw [plus, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le]

def spread : Op Bool := of fun y x => if y && x then -plus else plus

theorem isUnitary_spread : IsUnitary spread := by
  have real : (starRingEnd ℂ) plus = plus := Complex.conj_ofReal _
  have half : plus * plus = 2⁻¹ := invSqrtTwo_mul_self
  refine Matrix.ext ?_
  rintro (_ | _) (_ | _) <;> norm_num [Matrix.mul_apply, spread, real, half]

def isAnswer : Work a b m → Bool
  | .bench (.answer _) => true
  | _ => false

/-- Hadamard gates on the answer register, and NOT gates where `r` wants a one. -/
def prepare (r : Registers a m) : Program a b (Q ⊕ Work a b m) :=
  onEach fun w => if isAnswer w then spread else basisMap (xor · (r.ancillas (fun _ => false) w))

theorem prepare_zeros (r : Registers a m) (O side : Oracle a b) (S : Set (Bits a)) (ψ : Ket (Q → Bool)) :
    (prepare r).op O side S *ᵥ sideBySide ψ zeros = held b r ψ := by
  rw [prepare, onEach_zeros fun w => by
    split_ifs
    exacts [isUnitary_spread, isIsometry_basisMap fun x y h => by simpa using h]]
  refine ext_elim fun z c => ?_
  have factor (w : Work a b m) :
      ((if isAnswer w then spread else basisMap (xor · (r.ancillas (fun _ => false) w))) *ᵥ ket false) (c w) =
        if isAnswer w then plus else if c w = r.ancillas (fun _ => false) w then 1 else 0 := by
    cases isAnswer w <;> simp [spread, basisMap_apply]
  have rests (y : Bits b) : c = r.ancillas y ↔
      (∀ w, isAnswer w = false → c w = r.ancillas (fun _ => false) w) ∧ y = fun i => c (.bench (.answer i)) := by
    constructor
    · rintro rfl
      refine ⟨?_, rfl⟩
      rintro (_ | (_ | _ | _ | _) | _) h <;> first | rfl | cases h
    · rintro ⟨h, rfl⟩
      ext (_ | (_ | _ | _ | _) | _) <;> first | exact h _ rfl | rfl
  simp only [held, Pi.smul_apply, Finset.sum_apply, withAncilla_elim, rests]
  simp only [sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr, product, factor]
  by_cases h : ∀ w, isAnswer w = false → c w = r.ancillas (fun _ => false) w
  · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image fun i : Fin b => (.bench (.answer i) : Work a b m))),
      Finset.prod_image fun _ _ _ _ e => Place.answer.inj (Ancilla.bench.inj e)]
    · simp only [eq_true h, true_and]; simp [isAnswer, mul_comm]
    · intro w _ hw
      have other : isAnswer w = false := by rcases w with _ | (_ | _ | _ | _) | _ <;> first | rfl | simp at hw
      simp [other, h w other]
  · simp only [eq_false h, false_and, ite_false, Finset.sum_const_zero, smul_zero]
    obtain ⟨w, hw⟩ := not_forall.1 h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [Classical.not_imp.1 hw]))

/-! ## Measuring -/

theorem outcomeProb_sum_withAncilla {ι : Type} {s : Finset ι} (ψ : ι → Ket (Q → Bool)) {c : ι → W → Bool}
    (distinct : ∀ i ∈ s, ∀ j ∈ s, c i = c j → i = j) (E : (Q ⊕ W → Bool) → Prop) :
    outcomeProb (∑ i ∈ s, withAncilla (ψ i) (c i)) E = ∑ i ∈ s, outcomeProb (ψ i) fun z => E (Sum.elim z (c i)) := by
  simp only [outcomeProb_eq_normSq, mulVec_sum, proj_withAncilla]
  rw [normSq_sum_of_orthogonal]
  · simp only [normSq_withAncilla]
  · intro i hi j hj ne
    rw [braket_def, sum_sumElim]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c' _ => ?_
    by_cases e : c' = c i
    · simp [withAncilla_elim, e, mt (distinct i hi j hj) ne]
    · simp [withAncilla_elim, e]

/-- Measuring the qubits is measuring the state of the walk. -/
theorem ClockCode.outcomeProb_stored (code : ClockCode n m) (Ψ : WalkState (Q → Bool)) {E : (Q ⊕ Work a b m → Bool) → Prop}
    (E' : Clock → Bool × Bool → (Q → Bool) → Prop)
    (same : ∀ c ∈ clocks n, ∀ x y z, E (Sum.elim z ((code.registers a c x).ancillas y)) ↔ E' c x z) :
    outcomeProb (code.stored a b Ψ) E = ∑ c ∈ clocks n, ∑ x, outcomeProb (Ψ c x) (E' c x) := by
  have flat : code.stored a b Ψ = plus ^ b • ∑ i ∈ clocks n ×ˢ (Finset.univ ×ˢ Finset.univ : Finset ((Bool × Bool) × Bits b)),
      withAncilla (Ψ i.1 i.2.1) ((code.registers a i.1 i.2.1).ancillas i.2.2) := by
    simp only [stored, storedAt, held, Finset.sum_product, Finset.smul_sum]
  rw [flat, outcomeProb_smul, outcomeProb_sum_withAncilla, Finset.sum_product, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_product, Finset.mul_sum, norm_pow, ← pow_mul, mul_comm b, pow_mul, norm_plus_sq]
    exact Finset.sum_congr rfl fun x _ => by simp [same c hc]
  · rintro ⟨c, x, y⟩ hc ⟨c', x', y'⟩ hc' e
    have clock : code.encode c = code.encode c' := funext fun k => congrFun e (.control (.clock k))
    refine Prod.ext ?_ (Prod.ext (Prod.ext (congrFun e (.control .inactive)) (congrFun e (.control .flag)))
      (funext fun i => congrFun e (.bench (.answer i))))
    exact (code.decode_encode c (Finset.mem_product.1 hc).1).symm.trans
      ((congrArg code.decode clock).trans (code.decode_encode c' (Finset.mem_product.1 hc').1))

end OneWayToHiding.Memory
