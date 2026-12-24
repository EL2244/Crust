import EarlyWarning.Programs.Routines

/-!
# A calculus of running times

`Computes f T` and `Samples ops f T` say that a function, or a randomized function, has a routine with running time `T`. The rules
follow the shape of `f`. Loops are unrolled, so each instruction counts twice: once in the length, and once as a step.
-/

noncomputable section
namespace EarlyWarning
open Matrix

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {α β γ δ ι κ : Type} [Words α] [Words β] [Words γ] [Words δ] {T T' T'' : ℝ}

variable (ops) in
/-- A routine without oracles samples from `f x`, in time `T`. -/
def Samples (f : α → Law β) (T : ℝ) : Prop := Routine ops noOracles (fun _ => f) T

/-- A routine with only the built-in instructions computes `f`, in time `T`. -/
def Computes (f : α → β) (T : ℝ) : Prop := ∀ ops, Samples ops (fun x => .pure (f x)) T

theorem IsWiring.computes {f : α → β} (h : IsWiring f) : Computes f 0 := fun _ => h.routine

theorem Computes.wiring (f : α → β) (h : IsWiring f := by fun_prop) : Computes f 0 := h.computes

theorem Computes.samples {f : α → β} (h : Computes f T) : Samples ops (fun x => .pure (f x)) T := h ops

theorem Samples.routine {f : α → Law β} (h : Samples ops f T) : Routine ops I (fun _ => f) T := Routine.of_noOracles h

theorem Computes.routine {f : α → β} (h : Computes f T) : Routine ops I (fun _ x => .pure (f x)) T := (h ops).routine

/-! ## Routines with oracles -/

namespace Routine

theorem comp {g : I.Oracles → β → Law γ} {f : α → β} (hg : Routine ops I g T') (hf : Computes f T) :
    Routine ops I (fun O x => g O (f x)) (T + T') := by
  refine Routine.bind (g := fun O _ y => g O y) hf.routine ?_
  obtain ⟨V, program, output, steps, cost, runs⟩ := hg
  let τ : Translation ops I I (Words.Place β) (Words.Place (α × β)) V V := .rename (.refl _) fun p => .input (Sum.inr p)
  refine ⟨V, τ.program program, fun p => τ.operand (output p), steps,
    (Nat.cast_le.2 (Nat.add_le_add_left (programLength_rename_le _ _ _) _)).trans cost, fun O x => ?_⟩
  obtain ⟨μ, run, law⟩ := runs O x.2
  refine ⟨μ, run.rename embeds_id fun _ _ => rfl, Eq.trans (Law.map_congr _ fun s => funext fun p => ?_) law⟩
  exact Translation.value_operand (τ := τ) embeds_id (fun _ _ => rfl) s _

theorem map {f : I.Oracles → α → Law β} {g : α → β → γ} (hf : Routine ops I f T) (hg : Computes (fun p : α × β => g p.1 p.2) T') :
    Routine ops I (fun O x => (f O x).map (g x)) (T + T') := hf.bind (g := fun _ x y => .pure (g x y)) hg.routine

theorem pi [Fintype ι] [Residues β] {f : I.Oracles → α → ι → Law β} (h : ∀ i, Routine ops I (fun O x => f O x i) T) :
    Routine ops I (fun O x => Law.pi (f O x)) (Fintype.card ι * T) := by
  classical
  let part (S : Finset ι) O x (i : ι) : Law β := if i ∈ S then f O x i else .pure (Words.read 0)
  have (S : Finset ι) : Routine ops I (fun O x => Law.pi (part S O x)) (S.card * T) := by
    induction S using Finset.induction_on with
    | empty => exact ((IsWiring.const fun _ : ι => (Words.read 0 : β)).routine.mono (by simp)).congr fun O x => by simp [part]
    | insert i S hi ih =>
      have next := ((h i).comp (.wiring fun p : α × (ι → β) => p.1)).map (g := fun p b => Function.update p.2 i b) (.wiring _)
      refine ((ih.bind (g := fun O x y => (f O x i).map (Function.update y i)) next).mono (by simp [hi, add_mul])).congr fun O x => ?_
      rw [← Law.pi_update]
      exact congrArg _ (funext fun j => by by_cases h : j = i <;> simp [part, h])
  simpa [part] using this Finset.univ

end Routine

/-! ## Randomized routines -/

theorem RunsIn.samples [Residues β] {f : α → Law β} (h : RunsIn ops f T) : Samples ops f (T + size β) := RunsWithOracles.routine h

theorem RunsWithOracles.mono {f : I.Oracles → α → Law β} (h : RunsWithOracles ops I f T) (le : T ≤ T') :
    RunsWithOracles ops I f T' :=
  let ⟨V, program, output, steps, cost, runs⟩ := h
  ⟨V, program, output, steps, cost.trans le, runs⟩

theorem RunsIn.mono {f : α → Law β} (h : RunsIn ops f T) (le : T ≤ T') : RunsIn ops f T' := RunsWithOracles.mono h le

namespace Samples

variable {f : α → Law β}

theorem runsIn [Residues β] (h : Samples ops f T) : RunsIn ops f (T + size β) := Routine.runsWithOracles h

theorem mono (h : Samples ops f T) (le : T ≤ T') : Samples ops f T' := Routine.mono h le

theorem congr {g : α → Law β} (h : Samples ops f T) (eq : ∀ x, f x = g x) : Samples ops g T := funext eq ▸ h

theorem bind {g : α → β → Law γ} (hf : Samples ops f T) (hg : Samples ops (fun p : α × β => g p.1 p.2) T') :
    Samples ops (fun x => (f x).bind (g x)) (T + T') := Routine.bind (g := fun _ => g) hf hg

theorem map {g : α → β → γ} (hf : Samples ops f T) (hg : Computes (fun p : α × β => g p.1 p.2) T') :
    Samples ops (fun x => (f x).map (g x)) (T + T') := Routine.map hf hg

theorem comp {g : γ → α} (hf : Samples ops f T') (hg : Computes g T) : Samples ops (fun x => f (g x)) (T + T') :=
  Routine.comp hf hg

theorem comp_wiring (hf : Samples ops f T) (g : γ → α) (hg : IsWiring g := by fun_prop) : Samples ops (fun x => f (g x)) T :=
  (hf.comp hg.computes).mono (zero_add T).le

theorem prod {g : α → Law γ} (hf : Samples ops f T) (hg : Samples ops g T') : Samples ops (fun x => (f x).prod (g x)) (T + T') :=
  hf.bind (((hg.comp_wiring fun p : α × β => p.1).map (g := fun p c => (p.2, c)) (.wiring _)).mono (add_zero T').le)

theorem pi [Fintype ι] [Residues β] {f : α → ι → Law β} (h : ∀ i, Samples ops (fun x => f x i) T) :
    Samples ops (fun x => Law.pi (f x)) (Fintype.card ι * T) := Routine.pi (f := fun _ => f) h

theorem iid [Residues β] (h : Samples ops f T) (ι : Type) [Fintype ι] :
    Samples ops (fun x => (f x).iid ι) (Fintype.card ι * T) := pi fun _ => h

variable (β) in
protected theorem unif [Residues β] [Finite β] [Nonempty β] : Samples ops (fun _ : α => unif β) (2 * size β) := routine_unif

end Samples

/-! ## Deterministic routines -/

namespace Computes

variable {f : α → β}

theorem mono (h : Computes f T) (le : T ≤ T') : Computes f T' := fun ops => (h ops).mono le

theorem congr {g : α → β} (h : Computes f T) (eq : ∀ x, f x = g x) : Computes g T := funext eq ▸ h

/-- Compute `f x` once, and use it together with `x`. -/
theorem share {g : α → β → γ} (hf : Computes f T) (hg : Computes (fun p : α × β => g p.1 p.2) T') :
    Computes (fun x => g x (f x)) (T + T') := fun ops => (hf ops).map hg

theorem comp {g : β → γ} (hg : Computes g T') (hf : Computes f T) : Computes (fun x => g (f x)) (T + T') :=
  fun ops => (hg ops).comp hf

theorem comp_wiring (hf : Computes f T) (g : γ → α) (hg : IsWiring g := by fun_prop) : Computes (fun x => f (g x)) T :=
  (hf.comp hg.computes).mono (zero_add T).le

theorem wiring_comp (hf : Computes f T) (g : β → γ) (hg : IsWiring g := by fun_prop) : Computes (fun x => g (f x)) T :=
  (hg.computes.comp hf).mono (add_zero T).le

theorem pair {g : α → γ} (hf : Computes f T) (hg : Computes g T') : Computes (fun x => (f x, g x)) (T + T') :=
  fun ops => (hf ops).prod (hg ops)

theorem comp₂ {op : β → γ → δ} {g : α → γ} (hop : Computes (fun p : β × γ => op p.1 p.2) T'') (hf : Computes f T)
    (hg : Computes g T') : Computes (fun x => op (f x) (g x)) (T + T' + T'') := hop.comp (hf.pair hg)

theorem pi [Fintype ι] [Residues β] {f : α → ι → β} (h : ∀ i, Computes (fun x => f x i) T) : Computes f (Fintype.card ι * T) :=
  fun ops => (Samples.pi fun i => h i ops).congr fun _ => Law.pi_pure _

theorem matrix [Fintype ι] [Fintype κ] [Residues β] {f : α → Matrix ι κ β} (h : ∀ i j, Computes (fun x => f x i j) T) :
    Computes f (Fintype.card ι * (Fintype.card κ * T)) := pi (β := κ → β) fun i => pi (h i)

/-- A loop over a fixed list. -/
theorem foldl {step : α → β → ι → β} (hstep : ∀ i, Computes (fun p : α × β => step p.1 p.2 i) T') (hf : Computes f T) (l : List ι) :
    Computes (fun x => l.foldl (step x) (f x)) (T + l.length * T') := by
  induction l generalizing f T with
  | nil => simpa using hf
  | cons i l ih => exact (ih (hf.share (g := fun x b => step x b i) (hstep i))).mono (by simp; linarith)

/-! ### Tables -/

/-- Any function can be looked up in its table. -/
theorem table [Fintype α] [Residues α] [Residues β] (f : α → β) :
    Computes f (2 * (Fintype.card α + 1) * (size α + size β + 1)) := fun _ =>
  (routine_lookup (keys := fun (_ : α) (a : α) => a) (key := fun x => x) (fun _ => f) (.const _) (.const _) .id
    fun x h => (h x rfl).elim).mono (by push_cast; linarith)

theorem decideEq [Residues β] [DecidableEq β] {g : α → β} (hf : Computes f T) (hg : Computes g T') :
    Computes (fun x => decide (f x = g x)) (T + T' + (4 * size β + 8)) :=
  comp₂ (op := fun a b => decide (a = b)) (fun _ =>
    (routine_lookup (keys := fun (p : β × β) (_ : Unit) => p.1) (key := fun p => p.2) (fun p b => decide (p.1 = b)) (by fun_prop)
      (by simpa using IsWiring.const fun _ : Unit => true) (by fun_prop) fun p h _ => by
        rw [decide_eq_false (h ())]; rfl).mono (by simp; linarith)) hf hg

/-- Both branches are computed. -/
theorem ite {c : α → Prop} [DecidablePred c] {g : α → β} (hc : Computes (fun x => decide (c x)) T) (hf : Computes f T')
    (hg : Computes g T'') : Computes (fun x => if c x then f x else g x) (T + (T' + T'') + (6 * size β + 12)) := by
  have choice : Computes (fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) (6 * size β + 12) := fun _ =>
    (routine_lookup (keys := fun (_ : Bool × β × β) (b : Bool) => b) (key := fun p => p.1) (fun p b => if b then p.2.1 else p.2.2)
      (.const _) (.pi fun b => .ite _ (by fun_prop) (by fun_prop)) (by fun_prop) fun p h => (h p.1 rfl).elim).mono (by simp; linarith)
  exact (choice.comp (hc.pair (hf.pair hg))).congr (by simp)

/-! ### Arithmetic -/

variable {m : ℕ} [IsModulus m] {a b c : α → ZMod m}

theorem mulAdd (ha : Computes a T) (hb : Computes b T') (hc : Computes c T'') :
    Computes (fun x => a x * b x + c x) (T + (T' + T'') + 2) :=
  Computes.comp (g := fun x : ZMod m × ZMod m × ZMod m => x.1 * x.2.1 + x.2.2) (fun _ => routine_mulAdd m) (ha.pair (hb.pair hc))

theorem add (ha : Computes a T) (hb : Computes b T') : Computes (fun x => a x + b x) (T + T' + 2) := by
  simpa using ha.mulAdd (IsWiring.const 1).computes hb

theorem mul (ha : Computes a T) (hb : Computes b T') : Computes (fun x => a x * b x) (T + T' + 2) := by
  simpa using ha.mulAdd hb (IsWiring.const 0).computes

theorem sub (ha : Computes a T) (hb : Computes b T') : Computes (fun x => a x - b x) (T + T' + 2) :=
  ((hb.mulAdd (IsWiring.const (-1)).computes ha).mono (by linarith)).congr fun _ => by ring

variable [Fintype ι] [Fintype κ]

protected theorem dotProduct {u v : α → ι → ZMod m} (hu : Computes u T) (hv : Computes v T') :
    Computes (fun x => u x ⬝ᵥ v x) (T + T' + 2 * Fintype.card ι) := by
  classical
  have (S : Finset ι) : Computes (fun p : (ι → ZMod m) × (ι → ZMod m) => ∑ i ∈ S, p.1 i * p.2 i) (2 * S.card) := by
    induction S using Finset.induction_on with
    | empty => simpa using (IsWiring.const 0).computes
    | insert i S hi ih =>
      exact ((mulAdd (.wiring fun p => p.1 i) (.wiring fun p => p.2 i) ih).mono (by simp [hi, mul_add])).congr (by simp [hi])
  exact comp₂ (op := dotProduct) (this Finset.univ) hu hv

theorem sum {u : α → ι → ZMod m} (hu : Computes u T) : Computes (fun x => ∑ i, u x i) (T + 2 * Fintype.card ι) := by
  simpa [dotProduct] using hu.dotProduct (IsWiring.const 1).computes

theorem vectorAdd {u v : α → ι → ZMod m} (hu : Computes u T) (hv : Computes v T') :
    Computes (fun x => u x + v x) (T + T' + 2 * Fintype.card ι) :=
  comp₂ (op := fun u v : ι → ZMod m => u + v)
    ((pi fun i => add (IsWiring.id.fst.eval i).computes (IsWiring.id.snd.eval i).computes).mono (by linarith)) hu hv

theorem matrixAdd {A B : α → Matrix ι κ (ZMod m)} (hA : Computes A T) (hB : Computes B T') :
    Computes (fun x => A x + B x) (T + T' + 2 * Fintype.card ι * Fintype.card κ) :=
  comp₂ (op := fun A B : Matrix ι κ (ZMod m) => A + B)
    ((matrix fun i j => add (IsWiring.id.fst.entry i j).computes (IsWiring.id.snd.entry i j).computes).mono (by linarith)) hA hB

protected theorem mulVec {A : α → Matrix ι κ (ZMod m)} {v : α → κ → ZMod m} (hA : Computes A T) (hv : Computes v T') :
    Computes (fun x => A x *ᵥ v x) (T + T' + 2 * Fintype.card ι * Fintype.card κ) :=
  comp₂ (op := mulVec)
    ((pi fun i => Computes.dotProduct (IsWiring.pi (IsWiring.id.fst.entry i)).computes IsWiring.id.snd.computes).mono (by linarith)) hA hv

theorem matrixMul {ι' : Type} [Fintype ι'] {A : α → Matrix ι ι' (ZMod m)} {B : α → Matrix ι' κ (ZMod m)} (hA : Computes A T)
    (hB : Computes B T') : Computes (fun x => A x * B x) (T + T' + 2 * Fintype.card ι * Fintype.card ι' * Fintype.card κ) :=
  comp₂ (op := fun (A : Matrix ι ι' (ZMod m)) (B : Matrix ι' κ (ZMod m)) => A * B)
    ((matrix fun i j => Computes.dotProduct (IsWiring.pi (IsWiring.id.fst.entry i)).computes
      (IsWiring.pi fun l => IsWiring.id.snd.entry l j).computes).mono (by linarith)) hA hB

end Computes
end EarlyWarning
