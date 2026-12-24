import DecodingToLWE.Attackers.QuantumCircuits

/-! # A quantum chosen-plaintext attacker as one circuit (end of Section 13)

Suppose that a message is encrypted by adding its bits to certain bits of an encryption of zero. Then the whole game, with its
measurement in the middle, is one circuit that is given the public key and an encryption of zero. It runs the first stage, copies
the qubits of both messages to new qubits, adds one of the messages to the ciphertext, and runs the second stage. The copies are
not touched again, so making them is the same as measuring. -/

noncomputable section
namespace DecodingToLWE.Quantum
open Complexity Cryptography Matrix Shared.Quantum Function Sum
variable {G : Set QGate} {advice : Advice}

/-! ## Two facts on circuits -/

section
variable {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]

/-- Qubits on which an operator does not act may as well be measured first. -/
theorem outcomeProb_onWires_inl (U : Op (Ω → Bool)) (ψ : Ket (Ω ⊕ κ → Bool)) (out : Ω) :
    outcomeProb (onWires Embedding.inl U *ᵥ ψ) (· (inl out))
      = ∑ m : κ → Bool, outcomeProb (U *ᵥ fun r => ψ (Sum.elim r m)) (· out) := by
  rw [outcomeProb, sum_sumElim, Finset.sum_comm]
  simp only [onWires_mulVec, overwrite_inl, outcomeProb_eq]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => if_congr Iff.rfl rfl rfl

/-- A circuit on any set of qubits, divided by `e` into inputs and ancillas, is a distinguisher. -/
theorem exists_distinguisher {X : Type} [Bits X] (gates : IsUniversalGateSet G) (e : Ω ≃ Idx X ⊕ κ) (C : QCircuit G Ω)
    {σ : Ket (κ → Bool)} (allowed : advice.Permits σ) (out : Ω) :
    ∃ D : X → Law F2, HasQCirc G advice D (C.length + Fintype.card κ) ∧
      ∀ x, (D x).pr (· = 1) = outcomeProb (C.op *ᵥ fun z => inputState (toBools x) σ (z ∘ e.symm)) (· out) := by
  classical
  let final (x : Idx X → Bool) := C.op *ᵥ fun z => inputState x σ (z ∘ e.symm)
  have unit (x) : IsState (final x) :=
    ((QCircuit.isUnitary_op gates.isUnitary C).normSq_mulVec _).trans
      ((normSq_comp_equiv (inputState x σ) (renameBits e.symm)).trans ((isState_ket x).sideBySide allowed.1))
  refine ⟨fun x => (unit (toBools x)).law.map fun z => if z out then 1 else 0,
    ⟨fun x => (unit x).law.map fun z _ => z out,
      .of_circuit e.symm C ⟨fun _ => out, fun _ _ _ => rfl⟩ allowed le_rfl (fun x z => inputState x σ (z ∘ e.symm))
        (fun _ _ => rfl) fun x E => (unit x).pr_law fun z => E fun _ => z out,
      fun x => ?_⟩, fun x => ?_⟩
  · refine (unit _).law.map_congr (g := fun z => toBools (if z out then (1 : F2) else 0)) fun z => funext fun _ => ?_
    exact (by decide : ∀ b : Bool, b = decide ((if b then (1 : F2) else 0) = 1)) (z out)
  · rw [Law.pr_map, IsState.pr_law]
    exact outcomeProb_congr _ fun z _ => (by decide : ∀ b : Bool, (if b then (1 : F2) else 0) = 1 ↔ b) (z out)

end

/-! ## The attacker -/

namespace ChosenPlaintextAttacker
open Classical
variable {PK C : Type} [Bits PK] [Bits C] {l : ℕ} (A : ChosenPlaintextAttacker G PK C l)

/-- The probability that `A` chooses the messages `μ` and then, given `c`, outputs 1. -/
def branch (pk : PK) (μ : F2 → Str l) (c : C) : ℝ :=
  outcomeProb (A.guess.op *ᵥ inputState (toBools c)
    (proj (fun z => ∀ a i, z (A.messages (a, i)) ↔ μ a i = 1) *ᵥ (A.choose.op *ᵥ inputState (toBools pk) A.start))) (· A.output)

/-- One circuit plays the game for the bit `b`, if `shift μ` adds bit `source j` of `μ` to each bit `j` of a ciphertext. -/
theorem one_circuit (gates : IsUniversalGateSet G) (allowed : advice.Allows A.start) {shift : Str l → C → C}
    {source : Idx C → Option (Fin l)} (adds : ∀ μ c j, bit j (shift μ c) = bit j c + (source j).elim 0 μ) (b : F2) :
    ∃ D : PK × C → Law F2, ∃ s ≤ A.choose.length + A.guess.length + 2 * A.ancillas + 4 * l + len PK + len C,
      HasQCirc G advice D s ∧ ∀ pk c, (D (pk, c)).pr (· = 1) = ∑ μ : F2 → Str l, A.branch pk μ (shift (μ b) c) := by
  -- Between the two stages, one layer of gates adds message `b` to the ciphertext and copies both messages to new qubits.
  obtain ⟨xors, short, acts⟩ := gates.exists_xors (ι := (Idx C ⊕ Idx PK ⊕ Fin A.ancillas) ⊕ F2 × Fin l)
    (Sum.elim (Sum.elim (fun j => (source j).map fun i => inl (inr (A.messages (b, i)))) fun _ => none)
      fun m => some (inl (inr (A.messages m))))
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> first | rfl | simp at h)
  replace short := short.trans (Finset.card_le_univ _)
  -- The key and the ciphertext are the input, and all other qubits are ancillas.
  let e : (Idx C ⊕ Idx PK ⊕ Fin A.ancillas) ⊕ F2 × Fin l ≃ (Idx PK ⊕ Idx C) ⊕ Fin A.ancillas ⊕ F2 × Fin l :=
    ⟨Sum.elim (Sum.elim (inl ∘ inr) (Sum.map inl inl)) (inr ∘ inr),
      Sum.elim (inl ∘ Sum.elim (inr ∘ inl) inl) (Sum.map (inr ∘ inr) id),
      by rintro ((_ | _ | _) | _) <;> rfl, by rintro ((_ | _) | _ | _) <;> rfl⟩
  obtain ⟨D, circuit, accepts⟩ := exists_distinguisher (X := PK × C) (advice := advice) gates e
    ((A.choose.relabel Embedding.inr).relabel Embedding.inl ++ xors ++ A.guess.relabel Embedding.inl)
    ((Advice.allows_iff.1 allowed).sideBySide Advice.permits_zeros) (inl A.output)
  refine ⟨D, _, ?_, circuit, fun pk c => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, List.length_append, QCircuit.length_relabel,
      len, Nat.card_eq_fintype_card] at short ⊢
    omega
  -- At the start, the ciphertext and the blank copies stand beside the state of the first stage.
  have start : (fun z => inputState (toBools (pk, c)) (sideBySide A.start zeros) (z ∘ e.symm))
      = sideBySide (sideBySide (ket (toBools c)) (inputState (toBools pk) A.start)) zeros := funext fun z => by
    have both (v : Idx (PK × C) → Bool) :
        ket (toBools (pk, c)) v = ket (toBools pk) (fun i => v (inl i)) * ket (toBools c) fun i => v (inr i) := by
      have : v = toBools (pk, c) ↔ (fun i => v (inl i)) = toBools pk ∧ (fun i => v (inr i)) = toBools c :=
        ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2))⟩
      simp only [ket_apply, this, ite_zero_mul_ite_zero, mul_one]
    rw [inputState, both]
    exact (by intros; ring : ∀ p q r s : ℂ, p * q * (r * s) = q * (p * r) * s) _ _ _ _
  refine (accepts (pk, c)).trans ((congrArg (fun ψ => outcomeProb (_ *ᵥ ψ) _) start).trans ?_)
  simp only [QCircuit.op_append, QCircuit.op_relabel, ← mulVec_mulVec, onWires_inl_sideBySide, onWires_inr_sideBySide]
  -- The sum over the values of the copies is the sum over the messages.
  let copies : (F2 → Str l) ≃ (F2 × Fin l → Bool) :=
    ⟨fun μ p => decide (μ p.1 p.2 = 1), fun m a i => if m (a, i) then 1 else 0,
      fun μ => funext fun a => funext fun i => (by decide : ∀ x : F2, (if decide (x = 1) then 1 else 0) = x) (μ a i),
      fun m => funext fun p => (by decide : ∀ x : Bool, decide ((if x then (1 : F2) else 0) = 1) = x) (m p)⟩
  rw [outcomeProb_onWires_inl, ← copies.sum_comp]
  refine Finset.sum_congr rfl fun μ _ => congrArg (fun ψ => outcomeProb (A.guess.op *ᵥ ψ) (· A.output)) (funext fun r => ?_)
  generalize A.choose.op *ᵥ inputState (toBools pk) A.start = φ
  -- A basis state with the copies `μ` comes from blank copies exactly if its message qubits hold `μ`.
  have agree : (fun p => xor (copies μ p) (r (inr (A.messages p)))) = (fun _ => false)
      ↔ ∀ a i, (r ∘ inr) (A.messages (a, i)) ↔ μ a i = 1 :=
    funext_iff.trans (Prod.forall.trans (forall_congr' fun a => forall_congr' fun i =>
      (by decide : ∀ (x : F2) (y : Bool), xor (decide (x = 1)) y = false ↔ (y ↔ x = 1)) _ _))
  rw [acts, inputState, proj_mulVec]
  by_cases chosen : ∀ a i, (r ∘ inr) (A.messages (a, i)) ↔ μ a i = 1
  · rw [ite_eq_left chosen]
    refine (congrArg (_ * ·) ((ket_apply ..).trans (ite_eq_left (agree.2 chosen)))).trans
      ((mul_one _).trans (congrArg (· * φ (r ∘ inr)) ?_))
    refine ket_apply_congr (funext_iff.trans ((forall_congr' fun j => ?_).trans funext_iff.symm))
    rcases s : source j with _ | i
    · simp [toBools, adds, s]
    · simpa only [Function.comp_apply, elim_inl, s, Option.map_some, Option.elim_some, toBools, adds] using
        (by decide : ∀ (x y : F2) (u v : Bool), (v ↔ y = 1) → (xor u v = decide (x = 1) ↔ u = decide (x + y = 1)))
          (bit j c) (μ b i) (r (inl j)) _ (chosen b i)
  · rw [ite_eq_right chosen, mul_zero]
    exact mul_eq_zero_of_right _ (ket_of_ne (mt agree.1 chosen))

end ChosenPlaintextAttacker
end DecodingToLWE.Quantum
