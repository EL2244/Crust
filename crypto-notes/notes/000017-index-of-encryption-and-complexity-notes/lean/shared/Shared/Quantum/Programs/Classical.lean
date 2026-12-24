import Shared.Quantum.Programs.Steps
import Shared.Complexity.Circuit.Boolean

/-! # Classical steps of a program -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable {α β γ δ X : Type} [Register α] [Register β] [Register γ] [Register δ] [Register X] {c c' : ℝ} {f : α → β}

/-- `c` gates pay for computing `f` reversibly, with room to handle each bit of its argument and of its value. -/
def Computes (c : ℝ) (f : α → β) : Prop := ∃ s, HasCirc f s ∧ 8 * s + 2 ^ 8 * (len α + len β : ℝ) ≤ c

theorem Computes.mono : Computes c f → c ≤ c' → Computes c' f
  | ⟨s, h, hs⟩, hc => ⟨s, h, hs.trans hc⟩

theorem Computes.len_le : Computes c f → 2 ^ 8 * (len α + len β : ℝ) ≤ c
  | ⟨s, _, hs⟩ => by linarith [Nat.cast_nonneg (α := ℝ) s]

theorem Computes.len_value_le (h : Computes c f) : 2 ^ 8 * (len β : ℝ) ≤ c := by
  linarith [h.len_le, Nat.cast_nonneg (α := ℝ) (len α)]

theorem Computes.nonneg (h : Computes c f) : 0 ≤ c := le_trans (by positivity) h.len_le

variable [Model] {H : Oracle}

theorem Computes.runs : Computes c f → Runs c fun _ => basisMap fun a => (a, f a)
  | ⟨s, h, hs⟩ => (runs_injection ((IsProj.id.hasCirc (s := 0)).prodMk h) (IsProj.id.fst.hasCirc (s := 0)) fun _ => rfl).mono (by
      rw [len_prod]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (len α), Nat.cast_nonneg (α := ℝ) (len β)])

theorem Computes.reads {V : Oracle → β → Matrix δ γ ℂ} : Computes c f → Reads c' V → Reads (c + c') fun H a => V H (f a)
  | ⟨s, h, hs⟩, hV => (hV.comap h).mono (by linarith [Nat.cast_nonneg (α := ℝ) (len α), Nat.cast_nonneg (α := ℝ) (len β)])

theorem Computes.sends (h : Computes c f) (a : α) : (Program.of h.runs).Sends H 0 (value a) (value a ⊠ value (f a)) := by
  rw [← value_pair, ← state_ket, ← state_ket]
  exact Program.sends_of_state _ (basisMap_mulVec_ket _ _)

theorem Computes.sends₂ {f : α → β → γ} (h : Computes c fun x : α × β => f x.1 x.2) (a : α) (b : β) :
    (Program.of h.runs).Sends H 0 (value a ⊠ value b) ((value a ⊠ value b) ⊠ value (f a b)) := by
  simpa only [value_pair] using h.sends (H := H) (a, b)

theorem Reads.rewire {V : Oracle → X → Matrix β α ℂ} (h : Reads c V) {e : γ ≃ β} {f : δ ≃ α} (he : IsWiring e) (hf : IsWiring f) :
    Reads c fun H x => (V H x).submatrix e f :=
  Runs.rewire h (IsWiring.refl.prod he) (IsWiring.refl.prod hf)

/-- A circuit that reads a known value acts on the other register alone. -/
theorem Reads.sends {V : Oracle → X → Matrix β α ℂ} (h : Reads c V) (x : X) {P : Assertion α} {Q : Assertion β}
    (hV : ∀ ψ, P.Holds ψ → Q.Holds (V H x *ᵥ ψ)) : (Program.of h).Sends H 0 (value x ⊠ P) (value x ⊠ Q) := by
  have holds {α : Type} [Register α] (P : Assertion α) (ψ : Ket (X × α)) :
      (value x ⊠ P).Holds ψ ↔ ∀ y, (fun a => ψ (y, a)) = if y = x then P.op *ᵥ fun a => ψ (y, a) else 0 := by
    simp only [Holds, funext_iff, Prod.forall]
    refine forall₂_congr fun y a => ?_
    by_cases e : y = x <;>
      simp [Assertion.and, value, among_apply, mulVec, dotProduct, Fintype.sum_prod_type, e, eq_comm (b := ψ _)]
  refine Program.sends_of _ fun ψ hψ => (holds _ _).2 fun y => ?_
  have := (holds _ _).1 hψ y
  simp only [controlled_mulVec]
  split_ifs at this ⊢ with e
  · subst e; exact (hV _ this.symm).symm
  · rw [this, mulVec_zero]

theorem runs_copy : Runs (2 ^ 8 * len α) fun _ => basisMap fun a : α => (a, a) :=
  (Runs.rewire reads_copy .refl .withUnit).congr fun _ => by
    ext ⟨x, y⟩ a
    by_cases h : x = a <;> simp [controlled_apply, basisMap_apply, h]

theorem Program.sends_copy (a : α) : (Program.of runs_copy).Sends H 0 (value a) (value a ⊠ value a) := by
  rw [← value_pair, ← state_ket, ← state_ket]
  exact Program.sends_of_state _ (basisMap_mulVec_ket _ _)

/-- Appends a register in the state `u`. -/
def append (α : Type) [DecidableEq α] (u : Ket β) : Matrix (α × β) α ℂ := of fun y a => if y.1 = a then u y.2 else 0

omit [Register β] [Model] in
theorem append_mulVec (u : Ket β) (ψ : Ket α) : append α u *ᵥ ψ = tensor ψ u := by
  ext y; simp [append, mulVec, dotProduct, mul_comm]

theorem Creates.append {u : Ket β} (h : Creates c u) (α : Type) [Register α] : Runs c fun _ => append α u :=
  ((((runs_one (α := α)).kronecker h).rewire .refl .withUnit).mono (zero_add c).le).congr fun _ => by
    ext y a; simp [Quantum.append, one_apply]

/-- A circuit can be made to only read a part of its input, by giving it a copy. -/
theorem Runs.readsFirst {V : Oracle → Matrix β (X × α) ℂ} (h : Runs c V) :
    ∃ W : Oracle → X → Matrix β α ℂ, Reads (c + 2 ^ 8 * len X) W ∧ ∀ H x ψ, W H x *ᵥ ψ = V H *ᵥ tensor (ket x) ψ := by
  refine ⟨_, (((reads_copy.kronecker (runs_one (α := α)).reads).rewire .refl (IsWiring.withUnit.trans .comm)).andThen
    h.reads).mono (by linarith), fun H x ψ => ?_⟩
  rw [← mulVec_mulVec]
  congr 1
  ext y
  by_cases e : y.1 = x <;> simp [mulVec, dotProduct, basisMap_apply, one_apply, ket_apply, e]

theorem Program.sends_among (h : Runs c fun _ => basisMap f) {E : α → Prop} {F : β → Prop} (maps : ∀ a, E a → F (f a)) :
    (Program.of h).Sends H 0 (among E) (among F) :=
  Program.sends_of _ fun ψ hψ => holds_among.2 fun b outside => Finset.sum_eq_zero fun a _ => by
    by_cases e : b = f a
    · simp [holds_among.1 hψ a fun inside => outside (e ▸ maps a inside)]
    · simp [basisMap_apply, e]

theorem Program.sends_of_near {V : Oracle → Matrix β α ℂ} (h : Runs c V) {φ : Ket α} {ψ : Ket β} {ε : ℝ} (unit : IsState φ)
    (near : ‖V H *ᵥ φ - ψ‖₂ ≤ ε) : (Program.of h).Sends H ε (state φ) (state ψ) := by
  refine Program.sends_withOutput (state ψ).op (by simp) (opNorm_le_bound ((norm₂_nonneg _).trans near) fun χ => ?_)
  obtain ⟨z, hz⟩ := holds_state.1 ((state φ).holds_op χ)
  have short := norm₂_projection_mulVec_le (state φ).isProjection χ
  have far := (norm₂_projection_mulVec_le (state ψ).not.isProjection _).trans near
  rw [hz, norm₂_smul, unit.norm₂_eq, mul_one] at short
  simp only [Assertion.not, mulVec_sub, sub_mulVec, one_mulVec, show (state ψ).op *ᵥ ψ = ψ from holds_state_self ψ, sub_self, sub_zero] at far
  simp only [sub_mulVec, ← mulVec_mulVec, hz, mulVec_smul, ← smul_sub, norm₂_smul]
  rw [mul_comm ε]
  exact mul_le_mul short far (norm₂_nonneg _) (norm₂_nonneg _)

end Shared.Quantum
