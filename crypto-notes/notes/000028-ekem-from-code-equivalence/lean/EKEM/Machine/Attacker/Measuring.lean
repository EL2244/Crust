import EKEM.Machine.Reversible

/-! # Measuring whether a question is marked -/

noncomputable section
namespace EKEM.Machine
open Matrix Shared.Quantum Function Finset
open Complexity (F2 Bits Idx bit len)

variable {X Array Qubit Exit α : Type} [Bits α] {a s t : ℕ} {D D' : Set (Cell Array)} {out V₀ V₁ V₂ : Claim Array Qubit}

/-- At most `t` steps lead from `V₀` to `V₁` or to `out`, and change only cells of `D`. -/
def Exits (t : ℕ) (D : Set (Cell Array)) (out V₀ V₁ : Claim Array Qubit) : Prop :=
  ∀ M u, (∀ M', Changes D M M' → out.halts M' u ∧ V₁.halts M' u) → V₀.halts M (t + u)

theorem Passes.exits (h : Passes t D V₀ V₁) : Exits t D out V₀ V₁ := fun M u rest => h M u fun M' ch => (rest M' ch).2

theorem Exits.mono (h : Exits s D out V₀ V₁) (le : s ≤ t) (sub : D ⊆ D') : Exits t D' out V₀ V₁ :=
  fun M u rest => V₀.mono (h M u fun M' ch => rest M' (ch.mono sub)) (by omega)

theorem Exits.trans (h : Exits s D out V₀ V₁) (h' : Exits t D out V₁ V₂) : Exits (s + t) D out V₀ V₂ :=
  fun M u rest => Nat.add_assoc .. ▸ h M _ fun M' ch =>
    ⟨out.mono (rest M' ch).1 (Nat.le_add_left ..), h' M' u fun M'' ch' => rest M'' (ch.trans ch')⟩

theorem Exits.of_jump (h : ∀ M u, out.halts M u → V₁.halts M u → V₀.halts M (1 + u)) : Exits 1 D out V₀ V₁ :=
  fun M u rest => h M u (rest M .refl).1 (rest M .refl).2

variable [Fintype Qubit] [DecidableEq Qubit]

/-- Computing `φ` into a blank qubit, measuring it and clearing it projects on the value of `φ`. -/
theorem measure_flag {flag : Qubit} {φ : (Qubit → Bool) → Bool} {ψ ψ' : Ket (Qubit → Bool)} (clean : Clean {flag} ψ)
    (ignores : ∀ b z, φ (flipIf flag b z) = φ z) (computed : ∀ z, ψ' z = ψ (flipIf flag (φ z) z)) (b : Bool) :
    basisMap (flipIf flag b) *ᵥ proj (· flag = b) *ᵥ ψ' = proj (φ · = b) *ᵥ ψ := by
  funext z
  rw [basisMap_mulVec (involutive_flipIf flag b), proj_mulVec, proj_mulVec, computed, ignores]
  have dirty : ψ (update z flag true) = 0 := clean _ flag rfl (by simp)
  have same : ψ z = ψ (update z flag (z flag)) := by simp
  rw [same]
  simp only [flipIf, update_self, update_idem]
  cases z flag <;> cases b <;> cases φ z <;> simp [dirty]

/-- Measure a condition on the qubits `w` into the cell `c`, and leave by the exit `e` if it holds. -/
theorem _root_.EKEM.Computes.measure {hash : X → Hash} {u : X → α} {φ : X → (Fin a → Bool) → Bool} {tables}
    (h : Computes ⟨.reversible, fun p : X × (Fin a → Bool) => hash p.1, tables⟩ (wires fun p => (u p.1, p.2))
      (fun p => φ p.1 p.2) t)
    (src : Idx α → Cell Array) (w : Fin a ↪ Qubit) (blank : Finset Qubit) (room : 2 * len α + t < #blank)
    (apart : ∀ i, w i ∉ blank) (c : Cell Array) (e : Exit) {P : Spec Array Qubit Exit} (hP : HasChart s P) :
    HasChart (4 * len α + 2 * t + 5 + s) fun H input V₀ V => ∃ V₁, P H input V₁ V ∧
      Exits (4 * len α + 2 * t + 5) {c} (V e) V₀ V₁ ∧
      ∀ x M ψ (r : Bool → ℝ), hash x = H → Keeps src (u x) M → Clean blank ψ →
        (∀ b M', Changes {c} M M' → M' c = b →
          (bif b then V e else V₁).yields M' (proj (fun z => φ x (z ∘ w) = b) *ᵥ ψ) (r b)) →
        V₀.yields M ψ (r true + r false) := by
  obtain ⟨flag, mem⟩ := card_pos.1 (room.trans_le' (Nat.zero_le _))
  have ne (i) : w i ≠ flag := fun eq => apart i (eq ▸ mem)
  let both : Fin a ⊕ Fin 1 ↪ Qubit :=
    ⟨Sum.elim w fun _ => flag, w.injective.sumElim (fun _ _ _ => Subsingleton.elim ..) fun i _ => ne i⟩
  obtain ⟨U, applies, action⟩ := Computes.applies (v := fun x q (_ : Fin 1) => φ x q)
    (h.free fun b (_ : Fin 1) => b) src both
    (blank.erase flag) (by rw [card_erase_of_mem mem]; omega) (by rintro (i | i) <;> simp [both, apart])
  have written (input y M) : Changes {c} M ((Instr.measure flag c : Step Array Qubit).effect input y M) :=
    fun d (ne : d ≠ c) => by simp [Instr.effect, ne]
  refine (Block.before applies ((HasChart.step (.measure flag c) (fits_of_elementary rfl) fun _ =>
    ()).seq (fun _ => none)
    (Block.before (Applies.notIf c flag) (hP.unless c e)))).mono (by change _ + (1 + _) ≤ _; omega) ?_
  rintro H input V₀ V ⟨V₁, compute, V₂, measure, V₃, clear, V₄, jump, rest⟩
  refine ⟨V₄, rest, ?_, ?_⟩
  · have measure : Passes 1 {c} V₁ V₂ := fun M u rest => measure.halts M u fun _ => rest _ (written _ _ _)
    exact (((((compute.1.mono le_rfl (Set.empty_subset _)).trans measure).trans
      (clear.1.mono le_rfl (Set.empty_subset _))).exits).trans (.of_jump jump.1)).mono (by omega) le_rfl
  · rintro x M ψ r rfl kept clean rest
    refine compute.2 _ _ _ (one_mul (r true + r false) ▸ measure.yields M _ r fun b => clear.2 _ _ _ (jump.2 _ _ _ ?_))
    have value : (Instr.measure flag c : Step Array Qubit).effect input (padded [b]) M c = b := by simp [Instr.effect]
    have := rest b _ (written input (padded [b]) M) value
    rw [← measure_flag (flag := flag) (φ := fun z => φ x (z ∘ w)) (ψ' := U (hash x) M *ᵥ ψ) (clean.mono (by simpa))
      (fun b z => congrArg (φ x) (funext fun i => update_of_ne (ne i) ..))] at this
    · simpa only [Instr.outcome, Instr.act, value] using this
    · intro z
      rw [action x M ψ kept (clean.mono (coe_subset.2 (erase_subset ..))), basisMap_mulVec (involutive_answered _ _)]
      exact congrArg ψ (answered_single both _ z)

/-! ## The attacker's qubits among the others -/

/-- If the qubits `w` are 0, then the state is a product, and it stays one under whatever is done to those qubits. -/
theorem exists_lift {K : Type} [Fintype K] [DecidableEq K] (w : K ↪ Qubit) {Z : Set Qubit} {ψ : Ket (Qubit → Bool)}
    (clean : Clean (Z ∪ Set.range w) ψ) (apart : ∀ k, w k ∉ Z) :
    ∃ lift : Ket (K → Bool) → Ket (Qubit → Bool), lift zeros = ψ ∧ (∀ U φ, onWires w U *ᵥ lift φ = lift (U *ᵥ φ)) ∧
      ∀ φ, Clean Z (lift φ) ∧ normSq (lift φ) = normSq φ * normSq ψ := by
  let χ (z : Qubit → Bool) := ψ (overwrite w (fun _ => false) z)
  have start : (fun z => zeros (z ∘ w) * χ z) = ψ := funext fun z => by
    by_cases h : z ∘ w = fun _ => false
    · simp only [χ, zeros, ket_def, ite_eq_left h, one_mul]
      rw [← h, overwrite_self]
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      simp [zeros, ket_def, h, clean z (w k) (.inr ⟨k, rfl⟩) (by simpa using hk)]
  have fibre (v : K → Bool) : ∑ z with z ∘ w = v, ‖χ z‖ ^ 2 = ∑ z with z ∘ w = fun _ => false, ‖χ z‖ ^ 2 :=
    sum_nbij' (overwrite w fun _ => false) (overwrite w v) (by simp) (by simp)
      (fun z hz => by rw [overwrite_overwrite, ← (mem_filter.1 hz).2, overwrite_self])
      (fun z hz => by rw [overwrite_overwrite, ← (mem_filter.1 hz).2, overwrite_self]) (by simp [χ])
  have norm (φ : Ket (K → Bool)) :
      normSq (fun z => φ (z ∘ w) * χ z) = normSq φ * ∑ z with z ∘ w = fun _ => false, ‖χ z‖ ^ 2 := by
    rw [normSq, normSq, ← sum_fiberwise univ fun z : Qubit → Bool => z ∘ w, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [← fibre v, mul_sum]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2, norm_mul, mul_pow]
  refine ⟨fun φ z => φ (z ∘ w) * χ z, start, fun U φ => onWires_mulVec_mul w U φ (by simp [χ]), fun φ => ⟨?_, ?_⟩⟩
  · intro z q hq one
    exact mul_eq_zero_of_right _ (clean _ q (.inl hq)
      ((overwrite_of_notMem _ _ _ fun ⟨k, eq⟩ => apart k (eq ▸ hq)).trans one))
  · rw [← congrArg normSq start, norm, norm, zeros, normSq_ket, one_mul]

end EKEM.Machine
