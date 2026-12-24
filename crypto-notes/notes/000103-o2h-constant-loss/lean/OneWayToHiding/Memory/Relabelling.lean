import OneWayToHiding.Circuits.Ancillas

/-! # Controlled operators, and what becomes of them when qubits are renamed -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a : ℕ} {I J Q W κ κ' : Type}

/-! ## Adding a string into a register -/

open Classical in
/-- Add `v`, modulo 2, to the register `w`. -/
def addInto (w : κ → I) (v : κ → Bool) (x : I → Bool) : I → Bool := fun q => if ∃ k, w k = q ∧ v k = true then !x q else x q

theorem addInto_apply {w : κ → I} (hw : Injective w) (v : κ → Bool) (x : I → Bool) (k : κ) :
    addInto w v x (w k) = xor (x (w k)) (v k) := by
  cases h : v k <;> simp [addInto, hw.eq_iff, h]

theorem addInto_of_ne {w : κ → I} (v : κ → Bool) (x : I → Bool) {q : I} (h : ∀ k, w k ≠ q) : addInto w v x q = x q :=
  ite_eq_right fun ⟨k, hk, _⟩ => h k hk

theorem addInto_comm (w : κ → I) (w' : κ' → I) (v : κ → Bool) (v' : κ' → Bool) (x : I → Bool) :
    addInto w v (addInto w' v' x) = addInto w' v' (addInto w v x) := funext fun q => by
  simp only [addInto]; split_ifs <;> rfl

theorem addInto_comp {e : I → J} (he : Injective e) (w : κ → I) (v : κ → Bool) (x : J → Bool) :
    addInto w v (x ∘ e) = addInto (fun k => e (w k)) v x ∘ e := funext fun q => by
  by_cases h : ∃ k, w k = q ∧ v k = true
  · exact (ite_eq_left h).trans (ite_eq_left (by simpa only [he.eq_iff] using h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (by simpa only [he.eq_iff] using h)).symm

theorem addInto_inl (w : κ → Q) (v : κ → Bool) (z : Q → Bool) (c : W → Bool) :
    addInto (fun k => .inl (w k)) v (Sum.elim z c) = Sum.elim (addInto w v z) c := by
  ext (q | q)
  · exact (congrFun (addInto_comp Sum.inl_injective w v (Sum.elim z c)) q).symm
  · exact addInto_of_ne _ _ fun _ => Sum.inl_ne_inr

theorem addInto_inr (w : κ → W) (v : κ → Bool) (z : Q → Bool) (c : W → Bool) :
    addInto (fun k => .inr (w k)) v (Sum.elim z c) = Sum.elim z (addInto w v c) := by
  ext (q | q)
  · exact addInto_of_ne _ _ fun _ => Sum.inr_ne_inl
  · exact (congrFun (addInto_comp Sum.inr_injective w v (Sum.elim z c)) q).symm

theorem answer_eq_addInto (w : Fin a ⊕ κ ↪ I) (f : Bits a → κ → Bool) (x : I → Bool) :
    answer w f x = addInto (fun k => w (.inr k)) (f (input w x)) x := funext fun q => by
  by_cases h : ∃ k, w (.inr k) = q
  · obtain ⟨k, rfl⟩ := h
    exact (answer_output ..).trans (addInto_apply (w.injective.comp Sum.inr_injective) _ x k).symm
  · rw [answer_of_ne _ _ _ (not_exists.1 h), addInto_of_ne _ _ (not_exists.1 h)]

/-! ## Controlled operators on one qubit -/

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Apply `M` to the qubit `t` in the basis states that satisfy `f`. -/
def controlledOn (t : I) (f : (I → Bool) → Bool) (M : Op Bool) : Op (I → Bool) := onQubit t fun x => if f x then M else 1

theorem isUnitary_not : IsUnitary (basisMap not) := isIsometry_basisMap Bool.not_injective

theorem controlledOn_mulVec (t : I) (f : (I → Bool) → Bool) (M : Op Bool) (ψ : Ket (I → Bool)) (x : I → Bool) :
    (controlledOn t f M *ᵥ ψ) x = if f x then ∑ v, M (x t) v * ψ (update x t v) else ψ x := by
  rw [controlledOn, onQubit_mulVec]
  split_ifs
  · rfl
  · exact (congrFun (one_mulVec fun v => ψ (update x t v)) (x t)).trans (congrArg ψ (update_eq_self t x))

theorem isGate_controlledOn {t p q : I} (hp : t ≠ p) (hq : t ≠ q) (g : Bool → Bool → Bool) {M : Op Bool} (hM : IsUnitary M) :
    IsGate (controlledOn t (fun x => g (x p) (x q)) M) :=
  isGate_onQubit [p, q] le_rfl (by simp [hp, hq]) (fun x x' h => by simp only [h p (by simp), h q (by simp)]) fun x => by
    split_ifs
    exacts [hM, isUnitary_one]

theorem onWires_controlledOn (e : I ↪ J) (t : I) (f : (I → Bool) → Bool) (M : Op Bool) :
    onWires e (controlledOn t f M) = controlledOn (e t) (fun x => f (x ∘ e)) M := ext_ket fun x => funext fun y => by
  simp only [onWires_mulVec, controlledOn_mulVec, overwrite_update, overwrite_self]; rfl

section Ignores
variable {t : I} {f : (I → Bool) → Bool} (ignores : ∀ x v, f (update x t v) = f x)
include ignores

theorem controlledOn_not : controlledOn t f (basisMap not) = basisMap (flipIf t f) := ext_ket fun x => funext fun y => by
  rw [controlledOn_mulVec, basisMap_mulVec_of_involutive (flipIf_involutive ignores), Function.comp_apply, flipIf]
  cases f y
  · simp
  · cases y t <;> simp [basisMap_apply]

theorem controlledOn_idle (M : Op Bool) {ψ : Ket (I → Bool)} (h : ∀ x, f x = true → ψ x = 0) : controlledOn t f M *ᵥ ψ = ψ :=
  funext fun x => by
    rw [controlledOn_mulVec]
    split_ifs with hx
    · rw [h x hx]; exact Finset.sum_eq_zero fun v _ => by rw [h _ ((ignores x v).trans hx), mul_zero]
    · rfl

theorem conjTranspose_controlledOn {M : Op Bool} (hM : Mᴴ = M) : (controlledOn t f M)ᴴ = controlledOn t f M := by
  have entry (y x : I → Bool) :
      controlledOn t f M y x = if x = update y t (x t) then (if f y then M else 1) (y t) (x t) else 0 := by
    rw [controlledOn, onQubit, of_apply, Finset.sum_eq_single (x t) _ fun h => (h (Finset.mem_univ _)).elim]
    exact fun v _ hv => ite_eq_right fun e : x = update y t v => hv (by rw [e, update_self])
  have back {x y : I → Bool} (h : x = update y t (x t)) : y = update x t (y t) := by rw [h, update_idem, update_eq_self]
  ext y x
  rw [conjTranspose_apply, entry, entry]
  by_cases h : x = update y t (x t)
  · have same : (if f x then M else 1)ᴴ = if f y then M else 1 := by rw [h, ignores]; split_ifs <;> simp [hM]
    rw [ite_eq_left h, ite_eq_left (back h), ← same]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt back h), star_zero]

end Ignores

/-! ## Her qubits beside ancillas in a basis state -/

variable [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W] (ψ : Ket (Q → Bool)) (c : W → Bool)

omit [DecidableEq W] in
theorem withAncilla_eq_mulVec : withAncilla ψ c = basisMap (fun z : Q → Bool => Sum.elim z c) *ᵥ ψ := ext_elim fun z c' => by
  simp only [withAncilla_elim, mulVec, dotProduct, basisMap_apply, Sum.elim_eq_iff]
  by_cases h : c' = c <;> simp [h]

theorem basisMap_withAncilla {f : (Q ⊕ W → Bool) → Q ⊕ W → Bool} {g : (Q → Bool) → Q → Bool} {c c' : W → Bool}
    (h : ∀ z, f (Sum.elim z c) = Sum.elim (g z) c') : basisMap f *ᵥ withAncilla ψ c = withAncilla (basisMap g *ᵥ ψ) c' := by
  simp only [withAncilla_eq_mulVec, mulVec_mulVec, basisMap_mul_basisMap, comp_def, h]

/-- A map of the basis, applied to renamed qubits. -/
theorem onWires_basisMap_withAncilla (π : Equiv.Perm (Q ⊕ W)) {f : (Q ⊕ W → Bool) → Q ⊕ W → Bool}
    {g : (Q → Bool) → Q → Bool} {c c' : W → Bool} (h : ∀ z, f (Sum.elim z c ∘ π) = Sum.elim (g z) c' ∘ π) :
    onWires π.toEmbedding (basisMap f) *ᵥ withAncilla ψ c = withAncilla (basisMap g *ᵥ ψ) c' := by
  rw [onWires_basisMap]
  exact basisMap_withAncilla ψ fun z =>
    Eq.symm ((eq_overwrite_iff π.toEmbedding _ _ _).2 ⟨fun i hi => (hi (π.surjective i)).elim, (h z).symm⟩)

theorem controlledOn_withAncilla (t : Q) (f : (Q ⊕ W → Bool) → Bool) (M : Op Bool) :
    controlledOn (.inl t) f M *ᵥ withAncilla ψ c = withAncilla (controlledOn t (fun z => f (Sum.elim z c)) M *ᵥ ψ) c :=
  ext_elim fun z c' => by
    simp only [controlledOn_mulVec, Sum.update_elim_inl, withAncilla_elim]
    by_cases h : c' = c <;> simp [h]

end OneWayToHiding.Memory
