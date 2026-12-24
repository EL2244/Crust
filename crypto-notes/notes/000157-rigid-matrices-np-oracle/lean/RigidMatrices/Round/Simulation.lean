import RigidMatrices.Round.Roles

/-!
# The new system

The prover decomposes a solution of the old system, and the equations are tested in batches of `g`. All of this can be
expressed by a new system. Here we count its equations. Afterwards `g` and `k` are chosen so that the count is small.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

/-- A system that is to be halved, and the stage on which this is done. -/
structure Task (K : Type) (φ : Format) (g ν : ℕ) where
  stage : Stage K φ ν
  (W V : ℕ)
  system : System K φ ν stage.n (stage.j + stage.κ) W V
  pos : 0 < W
  enough : W ≤ g * stage.batches
  few : W ≤ stage.steps
  few_dense : 2 ^ stage.κ * V ≤ stage.steps

variable {Γ K : Type} [Context Γ] {φ : Format} {g ν : ℕ}

namespace Task

@[checkable] theorem polySize_W {t : ∀ γ : Γ, Task K φ g (logOrder γ)} : PolySize fun γ => (t γ).W :=
  (Stage.atMost_steps (S := fun γ => (t γ).stage)).of_le _ fun γ => (t γ).few

@[checkable] theorem polySize_V {t : ∀ γ : Γ, Task K φ g (logOrder γ)} : PolySize fun γ => (t γ).V :=
  (Stage.atMost_steps (S := fun γ => (t γ).stage)).of_le _ fun γ =>
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (t γ).few_dense

variable (t : Task K φ g ν)

/-- The number of the equations at place `a` of batch `w`. -/
def number (a : Fin g) (w : Fin t.stage.batches) : Fin t.W := ⟨(a + g * w) % t.W, Nat.mod_lt _ t.pos⟩

theorem exists_number (i : Fin t.W) : ∃ a w, t.number a w = i := by
  have lt := i.2.trans_le t.enough
  exact ⟨⟨i % g, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt))⟩, ⟨i / g, Nat.div_lt_of_lt_mul lt⟩,
    Fin.ext (by simp only [number, Nat.mod_add_div, Nat.mod_eq_of_lt i.2])⟩

/-- The register that plays a given role at a given place of batch `w`. -/
def register (p : Fin g × Role φ) (w : Fin t.stage.batches) : Fin 3 × Fin t.W := p.2.register t.system (t.number p.1 w)

/-- The new systems. -/
abbrev NewSystem : Type := System K φ ν t.stage.n t.stage.j t.stage.W t.stage.V

/-- The number of new equations, if a batch has `C` claims and the work on a packed factor takes `(κ + 2) ^ e`. -/
def equations (C e : ℕ) : ℕ := C * (2 ^ t.stage.κ * t.stage.batches) + (t.stage.κ + 2) ^ e * (t.stage.steps + 1)

/-- The number of dense ones among them. -/
def denseEquations (e : ℕ) : ℕ := 2 ^ t.stage.κ * (t.V + (t.stage.κ + 2) ^ e * t.stage.inputs)

variable [Field K]

/-- The system is put into registers, and its batches of equations pass the gadgets. -/
def Passes (Gadgets : JointProperty K φ (Fin g × Role φ)) : Prop :=
  ∃ H, (Gadgets t.stage fun p w => H (t.register p w)) ∧ Wired t.system H

variable [Fintype K]

instance : Data (Task K φ g ν) :=
  .comap fun t => (⟨t.stage, t.W, t.V, t.system⟩ : Σ (S : Stage K φ ν) (W V : ℕ), System K φ ν S.n (S.j + S.κ) W V)

@[checkable] theorem reads_register {m : Slack} {t : ∀ γ : Γ, Task K φ g (logOrder γ)} (ht : Reads m (fun _ => 0) t)
    (p : Fin g × Role φ) : Reads m (fun _ => 0) fun γ => (t γ).register p := by
  obtain ⟨a, r⟩ := p
  unfold register
  cases r <;> dsimp only [Role.register] <;> checkable

end Task

variable [Field K] [Fintype K] {claims : FewClaims K} {C κ₀ : ℕ}
  {Gadgets : JointProperty K claims.φ (Fin g × Role claims.φ)}
  (enforces : Enforces C
    (fun _ S H => ∀ σ ℓ, S.Valid claims ∧ ∀ i, Role.Equations S fun r => Register.value (H (i, r)) σ ℓ)
    (fun _ S H => ∀ σ ℓ, S.Valid claims → κ₀ ≤ S.κ → ∀ i, Role.Equations S fun r => Register.value (H (i, r)) σ ℓ)
    Gadgets)
include enforces

/-- **Soundness.** A system that passes is satisfiable. -/
theorem Task.Passes.sound {t : Task K claims.φ g ν} (h : t.Passes Gadgets) (valid : t.stage.Valid claims)
    (large : κ₀ ≤ t.stage.κ) : t.system.Satisfiable t.stage.tables := by
  obtain ⟨H, passes, wired⟩ := h
  refine SolvedBy.satisfiable ⟨wired, fun i σ ℓ => ?_⟩
  obtain ⟨a, w, rfl⟩ := t.exists_number i
  exact enforces.sound _ _ (claims.lifts valid.2) passes w σ ℓ valid large a

/-- **Completeness.** The prover puts a solution into registers and runs the gadgets on them, or aborts. -/
theorem Task.Passes.complete (t : ∀ γ : Γ, Task K claims.φ g (logOrder γ)) (ht : PolyAccessible t) :
    Attains (fun γ => (t γ).stage) fun γ =>
      (t γ).system.Satisfiable (t γ).stage.tables → (t γ).stage.Valid claims → (t γ).Passes Gadgets := by
  have solved := attains_solvedBy (S := fun γ => (t γ).stage) (s := fun γ => (t γ).system) (by checkable) (by checkable)
    (by checkable) (by checkable) polySize_W polySize_V
  have gadgets := enforces.complete (Γ := Σ γ, Fin 3 × Fin (t γ).W → Register (t γ).stage) (fun x => (t x.1).stage)
    (fun p x w => x.2 ((t x.1).register p w)) (by checkable) (by checkable)
  have run : Attains (fun γ => (t γ).stage) fun γ =>
      (∃ H, SolvedBy (t γ).system H) → (t γ).stage.Valid claims → (t γ).Passes Gadgets :=
    .search _ <| gadgets.mono fun x passes ⟨wired, equations⟩ valid =>
      ⟨x.2, passes fun w σ ℓ => ⟨valid, fun a => equations ((t x.1).number a w) σ ℓ⟩, wired⟩
  exact (solved.and run).mono fun _ ⟨solved, run⟩ satisfiable => run (solved satisfiable)

/-- **The cost.** A new system expresses that the old one passes. -/
theorem Task.Passes.cost (t : ∀ γ : Γ, Task K claims.φ g (logOrder γ)) (ht : Accessible t) :
    ∃ e, ExpressibleBy (fun γ => (t γ).stage.language) (fun γ => (t γ).equations C e) (fun γ => (t γ).denseEquations e)
      fun γ _ => (t γ).Passes Gadgets := by
  have new := isArray_new (fun γ => (t γ).stage) fun γ => Fin 3 × Fin (t γ).W
  obtain ⟨c, gadgets⟩ := enforces.cost _ _ (by checkable) fun p => new.reindex fun x => (t x.1).register p
  obtain ⟨d, wiring⟩ :=
    expressibleBy_wired new (fun x => (t x.1).system) (fun x => (t x.1).few) fun x => (t x.1).few_dense
  refine ⟨c + d + 1, expressibleBy_registers (by checkable) ((gadgets.and wiring).mono (fun x => ?_) fun x => ?_)⟩
  · have := pow_add_pow_le (t x.1).stage.κ c d ((t x.1).stage.steps + 1)
    simp only [equations]
    omega
  · rw [denseEquations, Nat.mul_left_comm, ← Nat.mul_add, Nat.add_comm]
    gcongr <;> omega

end RigidMatrices.Round
