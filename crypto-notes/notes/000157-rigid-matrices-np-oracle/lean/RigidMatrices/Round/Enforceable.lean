import RigidMatrices.Round.Attains
import RigidMatrices.Round.Cost

/-!
# Reducing a claim to the empty list

The paper builds the new system by adding gadgets, each of which replaces the claims still to be enforced by others.
Here we go from the end to the beginning. A condition on the registers of each batch is *enforceable* if there are
checks and equations that imply it, and that the prover can satisfy when it is true. A gadget is a rule which makes one
condition enforceable if another is.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {K V V' : Type} [Field K] [Fintype K] {φ : Format} {C C' m : ℕ}

/-- A condition on the registers of one batch, which are indexed by `V`. -/
abbrev Property (K : Type) (φ : Format) (V : Type) : Type := ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), (V → Register S) → Prop

/-- A condition on the registers of all batches together. -/
abbrev JointProperty (K : Type) (φ : Format) (V : Type) : Type := ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), (V → S.Registers) → Prop

/-- The new system expresses `P` with about `C k` equations for each batch. -/
def Costs (C : ℕ) (P : JointProperty K φ V) : Prop :=
  ∀ ⦃Γ : Type⦄ [Context Γ] (S : Stages K φ Γ) (H : V → ∀ γ, (S γ).Unknowns → (S γ).Registers),
    Accessible S → (∀ v, IsArray S (H v)) → Affordable S C fun γ y => P (S γ) (H · γ y)

/-- `P` is true of any registers that the prover holds, or else it aborts. -/
def Attainable (P : JointProperty K φ V) : Prop :=
  ∀ ⦃Γ : Type⦄ [Context Γ] (S : Stages K φ Γ) (H : V → ∀ γ, (S γ).Registers),
    PolyAccessible S → (∀ v, PolyAccessible (H v)) → Attains S fun γ => P (S γ) (H · γ)

/-- `P` is in NP. -/
def Recognizable (P : JointProperty K φ V) : Prop :=
  ∀ ⦃Γ : Type⦄ [Context Γ] (S : Stages K φ Γ) (H : V → ∀ γ, (S γ).Registers),
    PolyAccessible S → (∀ v, PolyAccessible (H v)) → InNP fun γ => P (S γ) (H · γ)

/-- Of finitely many new registers, one can read the one with a given number. -/
theorem reads_new {Γ : Type} [Context Γ] {D : Γ → Type} [∀ γ, Data (D γ)] {s : Slack} {H : V ⊕ Fin m → ∀ γ, D γ}
    (hH : ∀ v, Reads s (fun _ => 0) (H v)) : Reads s (fun _ => 0) fun x : Γ × Fin m => H (.inr x.2) x.1 :=
  Reads.cases (fun k (x : Γ × Fin m) => H (.inr k) x.1) (·.2) (by checkable) (by checkable)

/-- It costs nothing to introduce registers. -/
theorem Costs.registers {P : JointProperty K φ (V ⊕ Fin m)} (h : Costs C P) :
    Costs C fun _ S H => ∃ Z, P S (Sum.elim H Z) := by
  intro Γ _ S H hS hH
  have new := isArray_new S fun γ => Fin m × Fin (S γ).batches
  obtain ⟨c, h⟩ := h (Γ := Σ γ, Fin m × Fin (S γ).batches → (S γ).SparsePart) (S ·.1)
    (fun v x y => Sum.elim (H · x.1 fun k => y (previous k)) (fun k w => newRegisters x.2 y (k, w)) v) (by checkable)
    (Sum.rec (fun v => (hH v).weaken.fst) fun k => new.reindex fun x (w : Fin (S x.1).batches) => (k, w))
  exact ⟨c, (expressibleBy_registers (ι := fun γ => Fin m × Fin (S γ).batches)
    (P := fun γ y Z => P (S γ) (Sum.elim (H · γ y) fun k w => Z (k, w))) (by checkable) h).congr
    fun _ _ => ⟨fun ⟨Z, h⟩ => ⟨fun a => Z a.1 a.2, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩⟩

/-- The oracle finds registers with the property `R`, and the prover goes on with them. -/
theorem Attainable.registers {P R : JointProperty K φ (V ⊕ Fin m)} (h : Attainable P) (inNP : Recognizable R) :
    Attainable fun _ S H => (∃ Z, R S (Sum.elim H Z)) → ∃ Z, R S (Sum.elim H Z) ∧ P S (Sum.elim H Z) := by
  intro Γ _ S H hS hH
  have all (v) : PolyAccessible fun x : Σ γ, Fin m → (S γ).Registers => Sum.elim (H · x.1) x.2 v := by
    cases v <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> checkable
  have stage : PolyAccessible fun x : Σ γ, Fin m → (S γ).Registers => S x.1 := by checkable
  exact .search _ ((h _ _ stage all).mono fun x p r => ⟨x.2, r, p⟩) (by checkable) (inNP _ _ stage all)

/-- The checks and equations `Gadgets` imply `post` for all batches, and take about `C k` equations for each. If `pre`
holds for all batches, the prover satisfies them or aborts. -/
structure Enforces (C : ℕ) (pre post : Property K φ V) (Gadgets : JointProperty K φ V) : Prop where
  sound : ∀ ⦃ν⦄ (S : Stage K φ ν) H, S.tables.Lifts → Gadgets S H → ∀ w, post S (H · w)
  cost : Costs C Gadgets
  complete : Attainable fun _ S H => (∀ w, pre S (H · w)) → Gadgets S H

/-- There are such gadgets. -/
def Enforceable (C : ℕ) (pre post : Property K φ V) : Prop := ∃ Gadgets, Enforces C pre post Gadgets

namespace Enforceable

variable {pre post pre' post' : Property K φ V}

/-- The empty list of claims. -/
theorem nothing : Enforceable (K := K) (φ := φ) (V := V) 0 (fun _ _ _ => True) fun _ _ _ => True :=
  ⟨fun _ _ _ => True, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => .of_cheap (.known .const),
    fun _ _ _ _ _ _ => .of_ready fun _ _ _ => trivial⟩

theorem of_le (h : Enforceable C pre post) (le : C ≤ C') : Enforceable C' pre post :=
  Exists.imp (fun _ h => { h with cost := fun _ _ S H hS hH => (h.cost S H hS hH).mono le }) h

/-- Registers can be renamed, and the conditions replaced by a stronger and a weaker one. -/
theorem rename {pre post : Property K φ V'} (h : Enforceable C pre post) (f : V' → V)
    (before : ∀ ⦃ν⦄ (S : Stage K φ ν) H, S.Ready → pre' S H → pre S fun v => H (f v))
    (after : ∀ ⦃ν⦄ (S : Stage K φ ν) (H : V → _), S.tables.Lifts → (post S fun v => H (f v)) → post' S H) :
    Enforceable C pre' post' := by
  obtain ⟨Gadgets, h⟩ := h
  exact ⟨fun _ S H => Gadgets S fun v => H (f v), {
    sound := fun _ S H lifts holds w => after S _ lifts (h.sound S _ lifts holds w)
    cost := fun _ _ S H hS hH => h.cost S _ hS fun v => hH (f v)
    complete := fun _ _ S H hS hH => ((h.complete S _ hS fun v => hH (f v)).and (.ready 0)).mono
      fun _ ⟨h, ready, _⟩ holds => h fun w => before _ _ ready (holds w) }⟩

theorem and (h : Enforceable C pre post) (h' : Enforceable C' pre' post') :
    Enforceable (C + C') (fun _ S H => pre S H ∧ pre' S H) fun _ S H => post S H ∧ post' S H := by
  obtain ⟨Gadgets, h⟩ := h
  obtain ⟨Gadgets', h'⟩ := h'
  exact ⟨fun _ S H => Gadgets S H ∧ Gadgets' S H, {
    sound := fun _ S H lifts holds w => ⟨h.sound S H lifts holds.1 w, h'.sound S H lifts holds.2 w⟩
    cost := fun _ _ S H hS hH => (h.cost S H hS hH).and (h'.cost S H hS hH)
    complete := fun _ _ S H hS hH => ((h.complete S H hS hH).and (h'.complete S H hS hH)).mono
      fun _ h holds => ⟨h.1 (holds · |>.1), h.2 (holds · |>.2)⟩ }⟩

/-- **Adding a gadget.** It introduces `m` registers for each batch. The prover looks for values that are `Honest`. -/
theorem step {pre post : Property K φ (V ⊕ Fin m)} (h : Enforceable C pre post)
    {Gadget Honest : JointProperty K φ (V ⊕ Fin m)} (cheap : Costs 0 Gadget) (inNP : Recognizable Honest)
    (found : Attainable fun _ S H => (∀ w, pre' S (H · w)) → ∃ Z, Honest S (Sum.elim H Z))
    (sound : ∀ ⦃ν⦄ (S : Stage K φ ν) H Z, Gadget S (Sum.elim H Z) →
      ∀ w, post S (Sum.elim (H · w) (Z · w)) → post' S (H · w))
    (complete : ∀ ⦃ν⦄ (S : Stage K φ ν) H Z, (∀ w, pre' S (H · w)) → Honest S (Sum.elim H Z) →
      Gadget S (Sum.elim H Z) ∧ ∀ w, pre S (Sum.elim (H · w) (Z · w))) : Enforceable C pre' post' := by
  obtain ⟨Gadgets, h⟩ := h
  have column {A B : Type} (H : V → A → B) (Z : Fin m → A → B) (a : A) :
      (Sum.elim H Z · a) = Sum.elim (H · a) (Z · a) := Sum.comp_elim (fun f : A → B => f a) H Z
  refine ⟨fun _ S H => ∃ Z, Gadgets S (Sum.elim H Z) ∧ Gadget S (Sum.elim H Z), ?sound, ?cost, ?complete⟩
  case sound => exact fun _ S H lifts ⟨Z, later, now⟩ w => sound S H Z now w (column H Z w ▸ h.sound S _ lifts later w)
  case cost =>
    exact Costs.registers (P := fun _ S H => Gadgets S H ∧ Gadget S H) fun _ _ S H hS hH =>
      (h.cost S H hS hH).and (cheap S H hS hH)
  case complete =>
    intro Γ _ S H hS hH
    refine ((h.complete.registers inNP S H hS hH).and (found S H hS hH)).mono fun γ ⟨searched, found⟩ holds => ?_
    obtain ⟨Z, honest, later⟩ := searched (found holds)
    obtain ⟨now, next⟩ := complete _ _ Z holds honest
    exact ⟨Z, later fun w => (column _ Z w).symm ▸ next w, now⟩

/-- The prover may add registers about which the verifier checks nothing. -/
theorem guess {pre post : Property K φ (V ⊕ Fin m)} (h : Enforceable C pre post) (can : Property K φ V)
    (Honest : ∀ ⦃ν : ℕ⦄ (S : Stage K φ ν), (V → Register S) → (Fin m → Register S) → Prop)
    (inNP : Recognizable fun _ S (H : V ⊕ Fin m → _) => ∀ w, Honest S (fun v => H (.inl v) w) fun k => H (.inr k) w)
    (found : Attainable fun _ S H => ∀ w, can S (H · w) → ∃ Z, Honest S (H · w) Z) :
    Enforceable C (fun _ S H => can S H ∧ ∀ Z, Honest S H Z → pre S (Sum.elim H Z))
      fun _ S H => ∃ Z, post S (Sum.elim H Z) := by
  refine h.step (Gadget := fun _ _ _ => True) (fun _ _ _ _ _ _ => .of_cheap (.known .const)) inNP
    (fun _ _ S H hS hH => (found S H hS hH).mono fun _ found pre => ?_) (fun _ _ _ _ _ _ post => ⟨_, post⟩)
    fun _ _ _ _ pre honest => ⟨trivial, fun w => (pre w).2 _ (honest w)⟩
  choose Z honest using fun w => found w (pre w).1
  exact ⟨fun k w => Z w k, honest⟩

end Enforceable

end RigidMatrices.Round
