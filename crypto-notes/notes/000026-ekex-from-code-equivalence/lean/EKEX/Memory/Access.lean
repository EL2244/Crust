import EKEX.Memory.Storage

/-! # The gates for one access, and what they do to a superposition -/

noncomputable section
namespace EKEX.RAM
open Complexity Function Matrix Shared.Quantum
variable {k t : ℕ} {I W ι κ σ τ : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-! ## Vectors -/

theorem basisMap_mulVec_eq [Fintype σ] [DecidableEq τ] (f : σ → τ) (ψ : Ket σ) : basisMap f *ᵥ ψ = ∑ s, ψ s • ket (f s) := by
  classical
  simp only [← basisMap_mulVec_ket f, ← mulVec_smul, ← mulVec_sum, sum_smul_ket]

/-- Renaming the basis states that occur changes no probability. -/
theorem outcomeProb_renamed [Fintype σ] [Fintype τ] [DecidableEq τ] (f : σ → τ) (ψ : Ket σ)
    (distinct : ∀ s s', ψ s ≠ 0 → ψ s' ≠ 0 → f s = f s' → s = s') (E : τ → Prop) :
    outcomeProb (∑ s, ψ s • ket (f s)) E = outcomeProb ψ fun s => E (f s) := by
  classical
  have one (y : τ) : ‖(∑ s, ψ s • ket (f s)) y‖ ^ 2 = ∑ s, if y = f s then ‖ψ s‖ ^ 2 else 0 := by
    rw [Finset.sum_apply]
    by_cases h : ∃ s, ψ s ≠ 0 ∧ y = f s
    · obtain ⟨s, hs, rfl⟩ := h
      have other (s') (ne : s' ≠ s) (e : f s = f s') : ψ s' = 0 := by_contra fun h => ne (distinct s s' hs h e).symm
      rw [Fintype.sum_eq_single s fun s' ne => by simpa [ket_apply] using other s' ne,
        Fintype.sum_eq_single s fun s' ne => by simpa using other s' ne]
      simp
    · have zero (s) (e : y = f s) : ψ s = 0 := by_contra fun hs => h ⟨s, hs, e⟩
      rw [Finset.sum_eq_zero fun s _ => by simpa [ket_apply] using zero s, Finset.sum_eq_zero fun s _ => by simpa using zero s]
      simp
  simp only [outcomeProb_eq, one]
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp

/-- The circuit's basis state for a basis state of the machine: her wires and the stored memory on the qubits `u`, and zeros on the
others. -/
def held (u : W ⊕ κ ↪ ι) (store : σ → κ → Bool) (s : (W → Bool) × σ) : ι → Bool :=
  Shared.Quantum.pad u (Sum.elim s.1 (store s.2))

/-- The machine's own steps do not see the stored memory. -/
theorem onWires_held [Fintype κ] (u : W ⊕ κ ↪ ι) (store : Memory k → κ → Bool) (U : Op (W → Bool))
    (ψ : Ket ((W → Bool) × Memory k)) :
    onWires (Embedding.inl.trans u) U *ᵥ basisMap (held u store) *ᵥ ψ = basisMap (held u store) *ᵥ onRegisters U ψ := by
  let := Classical.decEq κ
  have slices {σ : Type} [Fintype σ] (store : σ → κ → Bool) (ψ : Ket ((W → Bool) × σ)) : basisMap (held u store) *ᵥ ψ =
      ∑ m, basisMap (Shared.Quantum.pad u) *ᵥ sideBySide (fun z => ψ (z, m)) (ket (store m)) := by
    rw [basisMap_mulVec_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [held, ← basisMap_mulVec_ket (Shared.Quantum.pad u), ← mulVec_smul, ← mulVec_sum, ← sideBySide_ket]
    congr 1; ext y
    simp only [Finset.sum_apply, Pi.smul_apply, sideBySide, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    congr 1; simp [ket_apply]
  rw [slices, slices, mulVec_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← onWires_onWires, mulVec_mulVec, onWires_mul_pad, ← mulVec_mulVec, onWires_inl_sideBySide]; rfl

/-! ## Gates -/

variable [Model] {c : ℝ}

theorem exists_gates {α β : Type} [Bits α] [Bits β] {z z' : I → W → Bool} {x : I → α} {y : I → β}
    (h : Rewrites c (fun p => (z p, x p)) fun p => (z' p, y p)) (u : W ⊕ Idx α ↪ ι)
    (room : 4 * c + 2 * Fintype.card W + len α + len β ≤ Fintype.card ι) :
    ∃ (v : W ⊕ Idx β ↪ ι) (C : QCircuit Model.gates ι), C.length ≤ c ∧ ∀ p,
      C.op *ᵥ ket (Shared.Quantum.pad u (Sum.elim (z p) (qubits (x p)))) =
        ket (Shared.Quantum.pad v (Sum.elim (z' p) (qubits (y p)))) := by
  have raw {α : Type} [Bits α] (z : I → W → Bool) (x : I → α) :
      Recodes 0 (fun p => qubits (z p, x p)) fun p => Sum.elim (z p) (qubits (x p)) :=
    .rename ((positions W).sumCongr (.refl (Idx α))) fun | _, .inl _ => (F2.toBool_ofBool _).symm | _, .inr _ => rfl
  refine ((((raw z x).symm.trans h).trans (raw z' y)).mono (c' := c) (by simp)).gates u ?_
  simp only [Fintype.card_sum, card_idx]; push_cast; linarith

variable {addressing : Addressing} {gates bits : ℕ → ℕ} (S : Storage addressing k gates bits)

attribute [instance] Storage.register

/-- **One access:** fetch the cell, exchange it with the data or add it to them, and put it back. -/
theorem Storage.access (w : Port k ↪ W) (seen : I → Fin t → Address k) (s : I → (W → Bool) × Memory k)
    (fits : ∀ p, S.Fits (seen p) (s p).2) :
    Rewrites (gates (t + 1) - gates t) (fun p => ((s p).1, S.store (seen p) (s p).2)) fun p =>
      ((accessAt w (s p)).1, S.store (Fin.cons (addressing.outcome fun i => (s p).1 (w (.inl i))) (seen p)) (accessAt w (s p)).2) := by
  let address (z : W → Bool) : Address k := fun i => z (w (.inl i))
  let mode (z : W → Bool) : Bool := z (w (.inr (.inl ())))
  let data (z : W → Bool) : Cell := fun i => z (w (.inr (.inr i)))
  let others (z : W → Bool) (x : {x // ∀ i, w i ≠ x}) : Bool := z x
  have ports (z : I → W → Bool) (weight) : tally z weight = tally (fun p => address (z p)) weight +
      (tally (fun p => mode (z p)) weight + tally (fun p => data (z p)) weight) + tally (fun p => others (z p)) weight := by
    have split : Bijective (Sum.elim w (Subtype.val : {x // ∀ i, w i ≠ x} → W)) :=
      ⟨w.injective.sumElim Subtype.val_injective fun i x => x.2 i,
        fun x => if h : ∃ i, w i = x then ⟨.inl h.choose, h.choose_spec⟩ else ⟨.inr ⟨x, not_exists.1 h⟩, rfl⟩⟩
    rw [tally_array, ← (Equiv.ofBijective _ split).sum_comp]
    simp only [Fintype.sum_sum_type, tally_array, Fintype.sum_unique (ι := Unit)]; rfl
  let f (x : Bool × Cell × Cell) : Bool × Cell × Cell :=
    (x.1, if x.1 then (x.2.2, x.2.1) else (fun i => x.2.1 i ^^ x.2.2 i, x.2.2))
  have circuit : HasCirc f 448 := by
    have all := IsProj.id (α := Bool × Cell × Cell)
    have sum : HasCirc (fun (x : Bool × Cell × Cell) i => x.2.1 i ^^ x.2.2 i) _ := .pi_const fun i =>
      .boolOp xor (((IsProj.apply i).comp all.snd.fst).hasCirc (s := 0)) (((IsProj.apply i).comp all.snd.snd).hasCirc (s := 0))
    exact ((all.fst.hasCirc (s := 0)).prodMk (HasCirc.ifThenElse (u := 0) (p := fun x : Bool × Cell × Cell => x.1 = true)
      (by simpa only [Bool.decide_eq_true] using all.fst.hasCirc) ((all.snd.snd.prodMk all.snd.fst).hasCirc (s := 0))
      (sum.prodMk (all.snd.snd.hasCirc (s := 0))))).mono (by simp [len_prod, len_fun, len_bool])
  obtain ⟨new, work, effect⟩ : ∃ new : I → Cell × Cell,
      Rewrites (2 ^ 12) (fun p => (mode (s p).1, data (s p).1, (s p).2 (address (s p).1))) (fun p => (mode (s p).1, new p)) ∧
      ∀ p, (s p).2.access ((s p).1 ∘ w) = ((new p).1, update (s p).2 (address (s p).1) (new p).2) := by
    refine ⟨_, (Rewrites.involution circuit (by rintro ⟨_ | _, _, _⟩ <;> simp [f]) _).mono ?_, fun p => ?_⟩
    · norm_num [len_prod, len_fun, len_bool]
    · cases e : (s p).1 (w (.inr (.inl ()))) <;> simp [Memory.access, mode, data, address, e]
  obtain ⟨R, _, rest, c, c', cost, out, back⟩ := S.fetch seen (s · |>.2) (address <| s · |>.1) (new · |>.2) fits
  have kept (p) (x : W) (h : ∀ i, w (.inr (.inr i)) ≠ x) : (accessAt w (s p)).1 x = (s p).1 x :=
    extend_apply' _ _ _ (not_exists.2 h)
  have after (p) : address (accessAt w (s p)).1 = address (s p).1 ∧ mode (accessAt w (s p)).1 = mode (s p).1 ∧
      data (accessAt w (s p)).1 = (new p).1 ∧ others (accessAt w (s p)).1 = others (s p).1 ∧
      (accessAt w (s p)).2 = update (s p).2 (address (s p).1) (new p).2 :=
    ⟨funext fun _ => kept _ _ (by simp), kept _ _ (by simp),
      (funext fun i => Injective.extend_apply (fun _ _ e => by simpa using e) _ _ i).trans (congrArg Prod.fst (effect p)),
      funext fun x => kept _ _ fun _ => x.2 _, congrArg Prod.snd (effect p)⟩
  have middle : Rewrites _ (fun p => ((s p).2 (address (s p).1), rest p, mode (s p).1, data (s p).1, others (s p).1))
      fun p => ((new p).2, rest p, mode (s p).1, (new p).1, others (s p).1) :=
    work.within (fun p => (rest p, others (s p).1)) fun _ => by simp only [tally_pair]; omega
  refine (((out.within (fun p => (mode (s p).1, data (s p).1, others (s p).1)) fun _ => ?_).trans middle).trans
    (back.within (fun p => (mode (s p).1, (new p).1, others (s p).1)) fun _ => ?_)).mono (by linarith)
  · simp only [tally_pair, ports]; omega
  · simp only [tally_pair, ports, after]; simp only [address]; omega

theorem Storage.fits_access {seen : Fin t → Address k} {s : (W → Bool) × Memory k} (fits : S.Fits seen s.2) (w : Port k ↪ W) :
    S.Fits (Fin.cons (addressing.outcome fun i => s.1 (w (.inl i))) seen) (accessAt w s).2 := by
  simp only [accessAt, Memory.access, Function.comp]
  split_ifs
  · exact S.fits_update fits _ _
  · simpa only [update_eq_self] using S.fits_update fits (fun i => s.1 (w (.inl i))) (s.2 fun i => s.1 (w (.inl i)))

end EKEX.RAM
