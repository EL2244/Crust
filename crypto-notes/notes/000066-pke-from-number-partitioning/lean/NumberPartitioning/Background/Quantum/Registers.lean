import NumberPartitioning.Background.Quantum.FewQubits
import NumberPartitioning.Background.Calls

/-!
# Operators between registers

A register is a finite type whose elements are written as bit strings. `Applies A s` says that a circuit of size `s`, with
arbitrary gates, takes the register `X` to the register `Y` and has the amplitudes `A` on the outcomes with clean ancillas.
After this file, single qubits are no longer mentioned.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum
open Complexity (Bits Idx len Faithful card_idx)
open Fintype (card)
open scoped Kronecker

/-! ## Restricting a matrix to subspaces -/

section
variable {α β γ δ X Y Z W : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-- `U` acts as `A` from the subspace `I` to the subspace `J`, and its adjoint acts as that of `A`. -/
structure Restricts (U : Matrix β α ℂ) (I : Matrix α X ℂ) (J : Matrix β Y ℂ) (A : Matrix Y X ℂ) : Prop where
  forward : U * I = J * A
  backward : Uᴴ * J = I * Aᴴ

namespace Restricts
variable {U : Matrix β α ℂ} {I : Matrix α X ℂ} {J : Matrix β Y ℂ} {A : Matrix Y X ℂ}

protected theorem conjTranspose (h : Restricts U I J A) : Restricts Uᴴ J I Aᴴ :=
  ⟨h.backward, by simpa only [conjTranspose_conjTranspose] using h.forward⟩

protected theorem mul {V : Matrix γ β ℂ} {K : Matrix γ Z ℂ} {B : Matrix Z Y ℂ} (h' : Restricts V J K B)
    (h : Restricts U I J A) : Restricts (V * U) I K (B * A) where
  forward := by rw [Matrix.mul_assoc, h.forward, ← Matrix.mul_assoc, h'.forward, Matrix.mul_assoc]
  backward := by
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, h'.backward, ← Matrix.mul_assoc, h.backward,
      Matrix.mul_assoc]

protected theorem trans {I' : Matrix X Z ℂ} {J' : Matrix Y W ℂ} {B : Matrix W Z ℂ} (h : Restricts U I J A)
    (h' : Restricts A I' J' B) : Restricts U (I * I') (J * J') B where
  forward := by rw [← Matrix.mul_assoc, h.forward, Matrix.mul_assoc, h'.forward, Matrix.mul_assoc]
  backward := by rw [← Matrix.mul_assoc, h.backward, Matrix.mul_assoc, h'.backward, Matrix.mul_assoc]

protected theorem kronecker {V : Matrix δ γ ℂ} {I' : Matrix γ Z ℂ} {J' : Matrix δ W ℂ} {B : Matrix W Z ℂ}
    (h : Restricts U I J A) (h' : Restricts V I' J' B) : Restricts (U ⊗ₖ V) (I ⊗ₖ I') (J ⊗ₖ J') (A ⊗ₖ B) where
  forward := by simp only [← mul_kronecker_mul, h.forward, h'.forward]
  backward := by simp only [conjTranspose_kronecker, ← mul_kronecker_mul, h.backward, h'.backward]

protected theorem tripled (h : Restricts U I J A) : Restricts (tripled U) I J (tripled A) := by
  have thrice := (h.mul h.conjTranspose).mul h
  constructor <;> simp only [tripled, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, h.forward, h.backward, thrice.forward, thrice.backward]

/-- A submatrix is a restriction, if no nonzero entry leads into it or out of it. -/
theorem of_entries [DecidableEq α] [DecidableEq β] {f : X → α} {g : Y → β} (hf : Injective f) (hg : Injective g)
    (inside : ∀ y x, U (g y) (f x) = A y x) (closed : ∀ b a, U b a ≠ 0 → (a ∈ Set.range f ↔ b ∈ Set.range g)) :
    Restricts U (basisMap f) (basisMap g) A := by
  classical
  constructor <;> rw [mul_basisMap]
  · ext b x
    by_cases hb : ∃ y, b = g y
    · obtain ⟨y, rfl⟩ := hb
      simp [Matrix.mul_apply, basisMap_apply, hg.eq_iff, inside]
    · have zero : U b (f x) = 0 := not_not.1 fun ne => hb (((closed _ _ ne).1 ⟨x, rfl⟩).imp fun _ => Eq.symm)
      simp [Matrix.mul_apply, basisMap_apply, not_exists.1 hb, zero]
  · ext a y
    by_cases ha : ∃ x, a = f x
    · obtain ⟨x, rfl⟩ := ha
      simp [Matrix.mul_apply, basisMap_apply, hf.eq_iff, inside]
    · have zero : U (g y) a = 0 := not_not.1 fun ne => ha (((closed _ _ ne).2 ⟨y, rfl⟩).imp fun _ => Eq.symm)
      simp [Matrix.mul_apply, basisMap_apply, not_exists.1 ha, zero]

theorem of_equiv [DecidableEq α] [DecidableEq β] (f : X ≃ α) (g : Y ≃ β) (same : ∀ y x, U (g y) (f x) = A y x) :
    Restricts U (basisMap f) (basisMap g) A :=
  of_entries f.injective g.injective same fun b a _ => iff_of_true (f.surjective a) (g.surjective b)

end Restricts
end

/-! ## Registers on qubits -/

variable {X Y Z W ι κ : Type} [Bits X] [Bits Y] [Bits Z] [Bits W] [Fintype ι] [Fintype κ]

/-- Puts a register on the qubits `w`, with zeros on the others. -/
def onQubits (w : Idx X ↪ ι) : Matrix (ι → Bool) X ℂ := basisMap fun x => pad w (qubits x)

theorem onQubits_trans [DecidableEq κ] (u : Idx X ↪ κ) (w : κ ↪ ι) :
    onQubits (u.trans w) = basisMap (pad w) * onQubits u := by
  simp only [onQubits, basisMap_mul_basisMap, pad_trans]
  rfl

theorem onQubits_sumMap [DecidableEq ι] [DecidableEq κ] (u : Idx X ↪ ι) (v : Idx Y ↪ κ) :
    onQubits (X := X × Y) (u.sumMap v) =
      basisMap (Equiv.sumArrowEquivProdArrow ι κ Bool).symm * onQubits u ⊗ₖ onQubits v := by
  have product : onQubits u ⊗ₖ onQubits v = basisMap fun p : X × Y => (pad u (qubits p.1), pad v (qubits p.2)) :=
    Matrix.ext fun z p => by simp [onQubits, basisMap_apply, Prod.ext_iff, ← ite_and, and_comm]
  rw [product, basisMap_mul_basisMap]
  refine congrArg basisMap (funext fun p => pad_eq ?_ ?_)
  · rintro (i | j)
    exacts [pad_apply u _ i, pad_apply v _ j]
  · rintro (i | j) outside
    · exact pad_of_notMem u _ fun ⟨k, eq⟩ => outside ⟨.inl k, congrArg Sum.inl eq⟩
    · exact pad_of_notMem v _ fun ⟨k, eq⟩ => outside ⟨.inr k, congrArg Sum.inr eq⟩

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-- A circuit with at most `s` gates and qubits applies `A`, as far as the outcomes with clean ancillas are concerned. -/
def Applies (A : Matrix Y X ℂ) (s : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : Op (ι → Bool)) (t : ℕ) (input : Idx X ↪ ι) (output : Idx Y ↪ ι),
    BlockEncoded (gatesOn 3) U t ∧ t + card ι ≤ s ∧ Restricts U (onQubits input) (onQubits output) A

namespace Applies
variable {A : Matrix Y X ℂ} {s t : ℕ}

theorem mono : Applies A s → s ≤ t → Applies A t
  | ⟨ι, _, _, U, n, u, v, hU, size, h⟩, le => ⟨ι, _, _, U, n, u, v, hU, size.trans le, h⟩

protected theorem congr {B : Matrix Y X ℂ} (h : Applies A s) (eq : ∀ y x, A y x = B y x) : Applies B s := Matrix.ext eq ▸ h

protected theorem conjTranspose : Applies A s → Applies Aᴴ s
  | ⟨ι, _, _, _, n, u, v, hU, size, h⟩ => ⟨ι, _, _, _, n, v, u, hU.conjTranspose, size, h.conjTranspose⟩

protected theorem tripled : Applies A s → Applies (tripled A) (69 * s + 29)
  | ⟨ι, _, _, _, _, u, v, hU, size, h⟩ => ⟨ι, _, _, _, _, u, v, hU.tripled, by omega, h.tripled⟩

/-- The input of the second circuit is joined to the output of the first. -/
protected theorem mul {B : Matrix Z Y ℂ} : Applies B t → Applies A s → Applies (B * A) (t + s)
  | ⟨κ, _, _, V, _, v', w, hV, size', h'⟩, ⟨ι, _, _, U, _, u, v, hU, size, h⟩ => by
    have inside {μ : Type} [Fintype μ] [DecidableEq μ] (w : μ ↪ ι ⊕ κ) (U : Op (μ → Bool)) :
        Restricts (onWires w U) (basisMap (pad w)) (basisMap (pad w)) U :=
      ⟨onWires_mul_pad w U, by rw [conjTranspose_onWires, onWires_mul_pad]⟩
    obtain ⟨g, joined⟩ := exists_glue v v'
    refine ⟨ι ⊕ κ, _, _, _, _, u.trans .inl, w.trans g, (hV.onWires g).mul (hU.onWires .inl), by simp; omega,
      .mul (J := onQubits (v'.trans g)) ?_ ?_⟩
    · simpa only [onQubits_trans] using (inside g V).trans h'
    · rw [joined]
      simpa only [onQubits_trans] using (inside .inl U).trans h

/-- Two circuits side by side. -/
protected theorem kronecker {B : Matrix W Z ℂ} : Applies A s → Applies B t → Applies (A ⊗ₖ B) (s + t)
  | ⟨ι, _, _, U, _, u, v, hU, size, h⟩, ⟨κ, _, _, V, _, u', v', hV, size', h'⟩ => by
    refine ⟨ι ⊕ κ, _, _, _, _, u.sumMap u', v.sumMap v', (hU.onWires .inl).mul (hV.onWires .inr), by simp; omega, ?_⟩
    rw [onQubits_sumMap, onQubits_sumMap]
    refine (Restricts.of_equiv _ _ fun y x => ?_).trans (h.kronecker h')
    have : (onWires .inl U * onWires .inr V) *ᵥ sideBySide (ket x.1) (ket x.2) =
        sideBySide (U *ᵥ ket x.1) (V *ᵥ ket x.2) := by
      rw [← mulVec_mulVec, onWires_inr_sideBySide, onWires_inl_sideBySide]
    simp only [sideBySide_ket, mulVec_ket] at this
    exact congrFun this (Sum.elim y.1 y.2)

/-- Renaming the qubits costs nothing. -/
theorem rewire (h : Applies A s) {e : W ≃ Y} {f : Z ≃ X} (he : IsWiring e) (hf : IsWiring f) :
    Applies (A.submatrix e f) s := by
  classical
  obtain ⟨ι, _, _, U, n, u, v, hU, size, h⟩ := h
  obtain ⟨u', hu⟩ := hf.isPadding
  obtain ⟨v', hv⟩ := he.isPadding
  refine ⟨ι, _, _, U, n, u'.trans u, v'.trans v, hU, size, ?_⟩
  simpa only [onQubits, basisMap_mul_basisMap, pad_trans, hu, hv, comp_def] using
    h.trans (Restricts.of_equiv (A := A.submatrix e f) f e fun _ _ => rfl)

protected theorem one (X : Type) [Bits X] [Fintype X] [DecidableEq X] : Applies (1 : Op X) (len X) :=
  letI := Classical.decEq (Idx X)
  ⟨Idx X, _, _, 1, 0, .refl _, .refl _, .one, by rw [card_idx, zero_add], by simp, by simp⟩

/-- The same circuit on each of many registers. -/
theorem onEach (h : Applies A s) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Applies (tensorPi fun _ : ι => A) (card ι * s) := by
  have numbered (n : ℕ) : Applies (tensorPi fun _ : Fin n => A) (n * s) := by
    induction n with
    | zero =>
      have empty (X : Type) [Bits X] : IsWiring (Equiv.ofUnique (Fin 0 → X) Unit) :=
        ⟨⟨fun j => j.1.elim0, Empty.elim, fun j => j.1.elim0, fun j => Empty.elim j⟩, fun j => j.1.elim0⟩
      exact (((Applies.one Unit).rewire (empty Y) (empty X)).mono (by simp)).congr fun _ _ => by simp [tensorPi_apply]
    | succ n ih =>
      exact (((h.kronecker ih).rewire .uncons .uncons).mono (le_of_eq (by ring))).congr fun y x =>
        (Fin.prod_univ_succ fun i => A (y i) (x i)).symm
  let e := (Fintype.equivFin ι).symm
  exact ((numbered (card ι)).rewire (.renumber e) (.renumber e)).congr fun y x => e.prod_comp fun i => A (y i) (x i)

/-! ## Where operators come from -/

variable [Faithful X] [Faithful Y]

/-- Any isometry between small registers. -/
theorem of_isometry [DecidableEq X] (h : IsIsometry A) : Applies A (2 ^ 15 * (2 ^ len X * 2 ^ len Y) ^ 11) := by
  classical
  let I : Matrix (Idx X ⊕ Idx Y → Bool) X ℂ := onQubits .inl
  let J : Matrix (Idx X ⊕ Idx Y → Bool) Y ℂ := onQubits .inr
  have hI : Iᴴ * I = 1 := isIsometry_basisMap ((pad_injective _).comp qubits_injective)
  have hJ : Jᴴ * J = 1 := isIsometry_basisMap ((pad_injective _).comp qubits_injective)
  have restricts : Restricts (J * A * Iᴴ) I J A := ⟨by simp [Matrix.mul_assoc, hI], by simp [Matrix.mul_assoc, hJ]⟩
  have extended : IsPartialIsometry (J * A * Iᴴ) := by
    rw [IsPartialIsometry, ← Matrix.mul_assoc _ (J * A), ← Matrix.mul_assoc _ J,
      (restricts.mul restricts.conjTranspose).forward, Matrix.mul_assoc J _ A, IsPartialIsometry.of_isometry h]
  refine ⟨_, _, _, _, _, .inl, .inr, blockEncoded_isometry extended, ?_, restricts⟩
  have : len X + len Y < (2 ^ (len X + len Y)) ^ 11 := Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by decide) _)
  rw [Fintype.card_sum, card_idx, card_idx, ← pow_add]
  omega

/-- Any table of amplitudes on a small register. -/
theorem of_table [DecidableEq X] {φ : X → ℂ} (h : ∀ x, ‖φ x‖ ≤ 1) : Applies (diagonal φ) (80 * (2 ^ len X) ^ 2) := by
  let := Classical.decEq (Idx X)
  have small (b : Idx X → Bool) : ‖extend qubits φ 0 b‖ ≤ 1 := by
    rcases em (∃ x, qubits x = b) with ⟨x, rfl⟩ | outside
    · simpa only [qubits_injective.extend_apply] using h x
    · simp [extend_apply' _ _ _ outside]
  refine ⟨_, _, _, _, _, .refl _, .refl _, blockEncoded_diagonal small, ?_, ?_⟩
  · have : len X < (2 ^ len X) ^ 2 := Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by decide) _)
    rw [card_idx]
    omega
  · simp only [onQubits, pad_refl]
    refine .of_entries qubits_injective qubits_injective (fun y x => ?_) fun b a ne => ?_
    · simp only [diagonal_apply, qubits_injective.eq_iff, qubits_injective.extend_apply]
    · rw [not_not.1 (mt (diagonal_apply_ne _) ne)]

/-- Run a quantum algorithm, copy its output, and run it backwards. -/
theorem of_algorithm [DecidableEq X] {f : X → Law Y} (h : HasQuantumCirc f s) :
    Applies (of fun (p : X × Y) x => if p.1 = x then ((f x).mass p.2 : ℂ) else 0) (2 * s + 5 * (len X + len Y)) := by
  let := Classical.decEq (Idx X)
  let := Classical.decEq (Idx Y)
  obtain ⟨g, circuit, same⟩ := hasQCirc_iff.1 h
  replace same (x : X) : g (qubits x) = (f x).map qubits := same x
  refine ⟨Idx X ⊕ Idx Y, _, _, _, _, .inl, .refl _, BlockEncoded.run circuit,
    by simp only [Fintype.card_sum, card_idx]; omega, ?_⟩
  have input : onQubits (.inl : Idx X ↪ Idx X ⊕ Idx Y) = basisMap fun x : X => Sum.elim (qubits x) fun _ : Idx Y => false :=
    congrArg basisMap (funext fun _ => pad_inl _)
  have output : onQubits (X := X × Y) (ι := Idx X ⊕ Idx Y) (.refl _) =
      basisMap fun p : X × Y => Sum.elim (qubits p.1) (qubits p.2) :=
    congrArg basisMap (funext fun p => (pad_refl _).trans (qubits_pair p.1 p.2))
  rw [input, output]
  refine .of_entries (fun _ _ eq => qubits_injective (Sum.elim_eq_iff.1 eq).1)
    (fun _ _ eq => Prod.ext (qubits_injective (Sum.elim_eq_iff.1 eq).1) (qubits_injective (Sum.elim_eq_iff.1 eq).2))
    (fun p x => ?_) ?_
  · by_cases eq : p.1 = x <;>
      simp [Sum.elim_eq_iff, qubits_injective.eq_iff, eq, same, Law.mass_map_of_injective _ qubits_injective]
  · intro b a ne
    obtain ⟨u, v, rfl⟩ : ∃ u v, b = Sum.elim u v := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    obtain rfl : Sum.elim u (fun _ => false) = a := not_not.1 fun differ => ne (ite_eq_right differ)
    have possible : (g u).mass v ≠ 0 := fun zero => ne ((ite_eq_left rfl).trans (Complex.ofReal_eq_zero.2 zero))
    refine ⟨fun ⟨x, eq⟩ => ?_, fun ⟨p, eq⟩ => ⟨p.1, Sum.elim_eq_iff.2 ⟨(Sum.elim_eq_iff.1 eq).1, rfl⟩⟩⟩
    obtain rfl := (Sum.elim_eq_iff.1 eq).1
    obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 (Law.mem_support.2 (same x ▸ possible))
    exact ⟨(x, y), rfl⟩

end Applies
end NumberPartitioning
