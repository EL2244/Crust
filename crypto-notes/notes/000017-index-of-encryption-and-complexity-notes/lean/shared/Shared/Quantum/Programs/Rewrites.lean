import Shared.Quantum.Programs.Recodes

/-! # Reversible classical computation on typed data

`Rewrites c x y` is `Recodes` for the bits of typed values. It is exact, so it gives back a plain list of gates. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
variable {I I' ι κ μ α β γ : Type} [Bits α] [Bits β] [Bits γ] {c c' : ℝ} {s : ℕ}

/-- The total weight of the bits of `x`, each seen as a function of the parameter. -/
def tally (x : I → α) (weight : (I → Bool) → ℕ) : ℕ := ∑ j : Idx α, weight fun p => qubits (x p) j

theorem tally_eq (x : I → α) (weight : (I → Bool) → ℕ) (all : Fintype (Idx α)) :
    tally x weight = ∑ j ∈ @Finset.univ _ all, weight fun p => qubits (x p) j :=
  Finset.sum_congr (Finset.ext fun j => by simp) fun _ _ => rfl

theorem tally_pair (x : I → α × β) (weight : (I → Bool) → ℕ) :
    tally x weight = tally (fun p => (x p).1) weight + tally (fun p => (x p).2) weight :=
  (tally_eq x weight (inferInstance : Fintype (Idx α ⊕ Idx β))).trans (Fintype.sum_sum_type _)

theorem tally_array [Fintype ι] (x : I → ι → α) (weight : (I → Bool) → ℕ) :
    tally x weight = ∑ i, tally (fun p => x p i) weight :=
  (tally_eq x weight (inferInstance : Fintype (Σ _ : ι, Idx α))).trans (Fintype.sum_sigma _)

variable [Model]

/-- `c` gates turn each `x p` into `y p`, and restore their ancillas. -/
def Rewrites (c : ℝ) (x : I → α) (y : I → β) : Prop := Recodes c (fun p => qubits (x p)) fun p => qubits (y p)

namespace Rewrites
variable {x : I → α} {y : I → β} {z : I → γ}

theorem mono (h : Rewrites c x y) (hc : c ≤ c') : Rewrites c' x y := Recodes.mono h hc

theorem symm (h : Rewrites c x y) : Rewrites c y x := Recodes.symm h

theorem trans (h : Rewrites c x y) (h' : Rewrites c' y z) : Rewrites (c + c') x z := Recodes.trans h h'

theorem congr {y' : I → β} (h : Rewrites c x y) (e : ∀ p, y p = y' p) : Rewrites c x y' := funext e ▸ h

theorem comp (h : Rewrites c x y) (f : I' → I) : Rewrites c (fun p => x (f p)) fun p => y (f p) :=
  have ⟨ι, _, _, U, u, v, h, e⟩ := h
  ⟨ι, _, _, U, u, v, h, fun _ => e _⟩

/-- The same bits in another order. -/
theorem shuffle (h : ∀ weight, tally x weight = tally y weight) : Rewrites 0 x y := by
  classical
  have fiber (f : I → Bool) : {j // (fun p => qubits (x p) j) = f} ≃ {j // (fun p => qubits (y p) j) = f} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, Finset.card_filter, tally] using h fun g => if g = f then 1 else 0)
  exact Recodes.rename (Equiv.ofFiberEquiv fiber) fun p j => congrFun (Equiv.ofFiberEquiv_map fiber j) p

/-- Rewrites a part of the data, and leaves the rest `z` alone. -/
theorem within {α' β' : Type} [Bits α'] [Bits β'] {x' : I → α'} {y' : I → β'} (h : Rewrites c x y) (z : I → γ)
    (same : ∀ weight, tally x' weight = tally x weight + tally z weight ∧ tally y' weight = tally y weight + tally z weight) :
    Rewrites c x' y' := by
  have frame : Rewrites c (fun p => (x p, z p)) fun p => (y p, z p) := by
    simp only [Rewrites, qubits_pair]; exact Recodes.frame _ h
  exact (((shuffle fun w => (same w).1.trans (tally_pair (fun p => (x p, z p)) w).symm).trans frame).trans
    (shuffle fun w => (tally_pair _ w).trans (same w).2.symm)).mono (by simp)

theorem append {f : α → β} (hf : HasCirc f s) (x : I → α) : Rewrites (2 * s + len β) x fun p => (x p, f (x p)) := by
  have : Rewrites (2 * s + len β) (fun a : α => a) fun a => (a, f a) := by
    simp only [Rewrites, qubits_pair, ← card_idx]; exact Recodes.append hf id
  exact this.comp x

theorem involution {f : α → α} (hf : HasCirc f s) (inv : Involutive f) (x : I → α) :
    Rewrites (4 * s + 2 * len α) x fun p => f (x p) :=
  (((append hf x).trans (shuffle fun w => by simp only [tally_pair, inv _, add_comm])).trans
    (append hf fun p => f (x p)).symm).mono (by linarith)

/-- Adds one string to another, at one gate for each bit. -/
theorem xor [Fintype ι] (x y : I → ι → Bool) :
    Rewrites (Fintype.card ι) (fun p => (x p, y p)) fun p => (x p, fun i => y p i ^^ x p i) := by
  have spare (y : I → ι → Bool) : Recodes 0 (fun p => qubits (x p, y p))
      fun p => Sum.elim (Sum.elim (qubits (x p)) fun _ : Bool => false) (qubits (y p)) := by
    simp only [qubits_pair]; exact (Recodes.zeros _ Bool).frame _
  have : Nontrivial (Idx (ι → Bool) ⊕ Bool) := Sum.inr_injective.nontrivial
  have bit (z : ι → Bool) : qubits z = fun j => z j.1 := funext fun _ => F2.toBool_ofBool _
  have add := Recodes.xorInto (fun p => Sum.elim (qubits (x p)) fun _ : Bool => false) (fun p => qubits (y p))
    (fun p => qubits (x p)) fun j => ⟨.inl j, .inl j, fun a _ => a, fun _ => rfl⟩
  have sum (p : I) : (fun j => qubits (y p) j ^^ qubits (x p) j) = qubits fun i => y p i ^^ x p i := by simp only [bit]
  simp only [sum] at add
  exact (((spare y).trans add).trans (spare _).symm).mono (by simp [card_idx, len_fun, len_bool])

/-- Exchanges two registers if a test holds, at one gate for each bit. -/
theorem swapIf {f : α → Bool} (hf : HasCirc f s) (x : I → α) (y y' : I → β) :
    Rewrites (2 * s + 2 + len β) (fun p => (x p, y p, y' p))
      fun p => (x p, if f (x p) then y' p else y p, if f (x p) then y p else y' p) := by
  let := Classical.decEq (Idx β)
  obtain ⟨μ, g, i, ⟨ι, _, _, U, u, v, hU, eq⟩, hg⟩ := Recodes.test hf
  have : Finite μ := .of_injective v v.injective
  have test : Recodes (s + 1) (fun p => qubits (x p)) fun p => g (x p) := ⟨ι, _, _, U, u, v, hU, fun _ => eq _⟩
  have all := Recodes.loop (c := 1) (fun (T : Finset (Idx β)) p => Sum.elim (g (x p)) <|
      Sum.elim (fun j => qubits (if j ∈ T ∧ f (x p) then y' p else y p) j) fun j => qubits (if j ∈ T ∧ f (x p) then y p else y' p) j)
    fun T j hj => .gate (i := .inl i) (j := .inr (.inl j)) (k := .inr (.inr j)) (by simp) (by simp) (by simp)
      (fun b => if b.1 then (b.1, b.2.2, b.2.1) else b) (Involutive.injective (by rintro ⟨_ | _, _⟩ <;> rfl))
      (fun p => by cases e : f (x p) <;> simp [hg, e, hj]) (by rintro p (l | l | l) <;> simp +contextual)
  simp only [Finset.notMem_empty, false_and, ite_false, Finset.mem_univ, true_and] at all
  simp only [Rewrites, qubits_pair]
  exact (((test.frame _).trans all).trans (test.symm.frame _)).mono (by rw [card_idx]; linarith)

end Rewrites

variable [Fintype ι] [DecidableEq ι]

/-- A circuit whose result does not depend on the oracle needs no queries. -/
theorem Exactly.gates {U : Op (ι → Bool)} (h : Exactly c fun _ => U) : ∃ C : QCircuit Model.gates ι, C.length ≤ c ∧ C.op = U := by
  let zero : Oracle := fun _ _ => false
  refine h.induction (motive := fun c U => ∃ C : QCircuit Model.gates ι, C.length ≤ c ∧ C.op = U zero)
    (fun _ _ _ ⟨C, h, e⟩ hc => ⟨C, h.trans hc, e⟩) ⟨[], by simp, rfl⟩ ?_
    (fun g hg w => ⟨[⟨g, hg, w⟩], by simp, Matrix.one_mul _⟩) fun w => ⟨[], by simp, ?_⟩
  · rintro c c' U U' ⟨C, h, e⟩ ⟨C', h', e'⟩
    refine ⟨C ++ C', by simpa using add_le_add h h', ?_⟩
    simp only [← e, ← e']
    clear h e
    induction C with
    | nil => exact (Matrix.mul_one _).symm
    | cons g C ih => simp only [List.cons_append, QCircuit.op, ih, Matrix.mul_assoc]
  · exact (onWires_one w).symm.trans <| congrArg _ <| basisMap_id.symm.trans <| congrArg basisMap <| by
      ext z (i | i)
      exacts [rfl, (Bool.xor_false _).symm]

/-- The gates, on any set of qubits that is large enough. The result may lie on other qubits than the input did. -/
theorem Recodes.gates [Fintype κ] [Fintype μ] {x : I → κ → Bool} {y : I → μ → Bool} (h : Recodes c x y) (input : κ ↪ ι)
    (room : 4 * c + Fintype.card κ + Fintype.card μ ≤ Fintype.card ι) : ∃ (output : μ ↪ ι) (C : QCircuit Model.gates ι),
    C.length ≤ c ∧ ∀ p, C.op *ᵥ ket (pad input (x p)) = ket (pad output (y p)) := by
  obtain ⟨τ, _, _, U, u, v, hU, eq⟩ := h
  obtain ⟨S, hS, small⟩ := hU.support
  let T := S ∪ Finset.univ.map u ∪ Finset.univ.map v
  have card : (T.card : ℝ) ≤ S.card + Fintype.card κ + Fintype.card μ := by
    exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (by simp)) (by simp))
  obtain ⟨w, hw⟩ : ∃ w : Fin T.card ↪ τ, ∀ i ∈ T, i ∈ Set.range w :=
    ⟨T.equivFin.symm.toEmbedding.trans (.subtype _), fun i hi =>
      ⟨T.equivFin ⟨i, hi⟩, congrArg Subtype.val (T.equivFin.symm_apply_apply _)⟩⟩
  obtain ⟨W, hW, eW⟩ := small _ w fun i hi => hw i (by simp [T, hi])
  obtain ⟨u', hu⟩ := exists_trans_eq u w fun j => hw _ (by simp [T])
  obtain ⟨v', hv⟩ := exists_trans_eq v w fun j => hw _ (by simp [T])
  obtain ⟨g₀⟩ : Nonempty (Fin T.card ↪ ι) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]; linarith)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (u'.trans g₀).injective input.injective
  obtain ⟨g, rfl⟩ : ∃ g, u'.trans g = input := ⟨g₀.trans σ.toEmbedding, Embedding.ext hσ⟩
  have iso := (isIsometry_basisMap (pad_injective w)).conjTranspose_mul
  obtain ⟨C, length, op⟩ := ((hW.congr (U' := fun _ => (basisMap (pad w))ᴴ * (U * basisMap (pad w))) fun H => by
    rw [eW H, onWires_mul_pad, ← Matrix.mul_assoc, iso, Matrix.one_mul]).embed g).gates
  refine ⟨v'.trans g, C, length, fun p => ?_⟩
  rw [op, pad_trans, ← basisMap_mulVec_ket, mulVec_mulVec, onWires_mul_pad]
  simp only [← mulVec_mulVec, basisMap_mulVec_ket]
  rw [← pad_trans, hu, eq, ← hv, pad_trans, ← basisMap_mulVec_ket (pad w), mulVec_mulVec _ (basisMap (pad w))ᴴ, iso, one_mulVec,
    basisMap_mulVec_ket, pad_trans]

end Shared.Quantum
