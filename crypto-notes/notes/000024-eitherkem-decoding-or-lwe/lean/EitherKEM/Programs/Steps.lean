import EitherKEM.Programs.Routines
/-!
# Circuits as classical steps

We follow a fixed list of steps in all the situations `ω` in which it may run. A value is *on the bench* if one wire
holds it in every situation. Each step writes on wires that were free, so whatever is on the bench stays there.
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bit Bits)
open Complexity (F2 HasCirc IsProj bit)
variable {I : QuantumInterface} {Ω W ι κ X Y : Type} [Wired X] [Wired Y] {c d : Cost}

/-! ## The bits of a value -/

/-- The two constants and all bits of `x` are among the functions `K`. -/
structure Carries (K : (Ω → Bit) → Prop) (x : Ω → X) : Prop where
  const : ∀ b, K fun _ => b
  bits : ∀ j, K fun ω => bit j (x ω)

namespace Carries
variable {K K' : (Ω → Bit) → Prop} {x : Ω → X} {y : Ω → Y}

theorem inputs (h : Carries K x) {w : X → F2} (hw : w ∈ Complexity.inputs X) : K fun ω => w (x ω) := by
  obtain ⟨j | b, rfl⟩ := Complexity.mem_inputs_iff.1 hw
  exacts [h.bits j, h.const b]

theorem proj (h : Carries K x) {f : X → Y} (wired : IsProj f) : Carries K fun ω => f (x ω) :=
  ⟨h.const, fun j => h.inputs (wired j)⟩

theorem prodMk (hx : Carries K x) (hy : Carries K y) : Carries K fun ω => (x ω, y ω) :=
  ⟨hx.const, fun | inl j => hx.bits j | inr j => hy.bits j⟩

theorem mono (h : Carries K x) (more : ∀ {g}, K g → K' g) : Carries K' x :=
  ⟨fun b => more (h.const b), fun j => more (h.bits j)⟩

theorem string [Finite ι] {x : Ω → Bits ι} (const : ∀ b, K fun _ => b) (h : ∀ i, K (x · i)) : Carries K x :=
  ⟨const, fun j => h j.1⟩

theorem apply [Finite ι] {x : Ω → Bits ι} (h : Carries K x) (i : ι) : K (x · i) := h.bits ⟨i, ()⟩

end Carries

/-! ## Lists of steps -/

abbrev Steps (I : QuantumInterface) (W : Type) : Type := List (Step I.toInterface W)

def runSteps (O : I.Oracles) (l : Steps I W) (s : State W) : State W := l.foldl (Step.run O) s

def stepsCost : Steps I W → Cost
  | [] => 0
  | .ask k .. :: l => .query I k + stepsCost l
  | step :: l => .gates step.cost + stepsCost l

theorem runSteps_append (O : I.Oracles) (l l' : Steps I W) (s) :
    runSteps O (l ++ l') s = runSteps O l' (runSteps O l s) := List.foldl_append

theorem stepsCost_append_le {l l' : Steps I W} (h : stepsCost l ≤ c) (h' : stepsCost l' ≤ d) :
    stepsCost (l ++ l') ≤ c + d := by
  have sum : stepsCost (l ++ l') = stepsCost l + stepsCost l' := by
    clear h
    induction l with
    | nil => simp [stepsCost]
    | cons step l rest => cases step <;> simp [stepsCost, rest, Nat.add_assoc]
  simp only [sum, Cost.le_iff, Cost.add_def] at h h' ⊢
  omega

theorem write_at (s : State W) (w : κ ↪ W) (x : Bits κ) (k : κ) : (s.write w x).wires (w k) = x k :=
  w.injective.extend_apply x s.wires k

theorem write_elsewhere (s : State W) {w : κ → W} (x : Bits κ) {v : W} (other : ∀ k, w k ≠ v) :
    (s.write w x).wires v = s.wires v := extend_apply' x s.wires v fun ⟨k, same⟩ => other k same

theorem write_one [Unique κ] [DecidableEq W] (s : State W) (w : W) (x : Bits κ) :
    s.write (fun _ => w) x = ⟨update s.wires w (x default), s.memory⟩ :=
  congrArg (State.mk · _) <| eq_update_iff.2 ⟨write_at s ⟨fun _ => w, injective_of_subsingleton _⟩ x default,
    fun _ other => write_elsewhere s x fun _ => other.symm⟩

theorem run_gate {I : Interface} [DecidableEq W] (O : I.Oracles) (s : State W) (op a b result) :
    (Step.gate op a b result).run O s = ⟨update s.wires result (op (s.wires a) (s.wires b)), s.memory⟩ :=
  write_one s result fun _ : Unit => op (s.wires a) (s.wires b)

/-- Copying takes one gate for each wire. -/
theorem exists_copy (I : QuantumInterface) [Fintype κ] (source : κ → W) (target : κ ↪ W)
    (apart : ∀ i j, target i ≠ source j) : ∃ l : Steps I W, stepsCost l ≤ .gates (Fintype.card κ) ∧
      ∀ O s, runSteps O l s = s.write target (s.wires ∘ source) := by
  have partly (t : Finset κ) : ∃ l : Steps I W, stepsCost l ≤ .gates t.card ∧ ∀ O s, ∃ wires,
      runSteps O l s = ⟨wires, s.memory⟩ ∧ (∀ k ∈ t, wires (target k) = s.wires (source k)) ∧
      ∀ w, (∀ k, target k ≠ w) → wires w = s.wires w := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[], by simp [stepsCost], fun _ s => ⟨s.wires, rfl, by simp, fun _ _ => rfl⟩⟩
    | insert k t new before =>
      obtain ⟨l, cost, copies⟩ := before
      refine ⟨l ++ [.gate (fun a _ => a) (source k) (source k) (target k)],
        (stepsCost_append_le cost le_rfl).trans (by simp [stepsCost, Step.cost, new]), fun O s => ?_⟩
      obtain ⟨wires, run, copied, others⟩ := copies O s
      refine ⟨update wires (target k) (wires (source k)), ?_, fun j mem => ?_, fun w other => ?_⟩
      · rw [runSteps_append, run]
        exact run_gate O ⟨wires, s.memory⟩ (fun a _ => a) (source k) (source k) (target k)
      · by_cases same : j = k
        · rw [same, update_self, others _ (apart · k)]
        · rw [update_of_ne (target.injective.ne same), copied j ((Finset.mem_insert.1 mem).resolve_left same)]
      · rw [update_of_ne (other k).symm, others w other]
  obtain ⟨l, cost, copies⟩ := partly .univ
  refine ⟨l, cost, fun O s => ?_⟩
  obtain ⟨wires, run, copied, others⟩ := copies O s
  refine run.trans (congrArg (State.mk · _) (funext fun w => ?_))
  by_cases inside : ∃ k, target k = w
  · obtain ⟨k, rfl⟩ := inside
    exact (copied k (Finset.mem_univ k)).trans (write_at s target (s.wires ∘ source) k).symm
  · exact (others w (not_exists.1 inside)).trans (extend_apply' _ _ _ inside).symm

/-! ## The bench -/

/-- The classical state in each situation, and a supply of free wires. -/
structure Bench (Ω W : Type) where
  state : Ω → State W
  free : ℕ ↪ W

def Bench.InUse (a : Bench Ω W) (w : W) : Prop := ∀ n, a.free n ≠ w

/-- One wire that is in use holds `g ω` in every situation `ω`. -/
def Bench.Has (a : Bench Ω W) (g : Ω → Bit) : Prop := ∃ w, a.InUse w ∧ ∀ ω, (a.state ω).wires w = g ω

/-- Steps of cost `c` lead from `a` to `b`, and change only wires that were free. -/
structure Leads (O : Ω → I.Oracles) (c : Cost) (a b : Bench Ω W) : Prop where
  wires : ∀ {w}, a.InUse w → b.InUse w ∧ ∀ ω, (b.state ω).wires w = (a.state ω).wires w
  memory : ∀ ω, (b.state ω).memory = (a.state ω).memory
  steps : ∃ l, stepsCost l ≤ c ∧ ∀ ω, runSteps (O ω) l (a.state ω) = b.state ω

variable {O : Ω → I.Oracles} {a b b' : Bench Ω W}

namespace Leads

theorem refl : Leads O 0 a a := ⟨fun h => ⟨h, fun _ => rfl⟩, fun _ => rfl, [], le_rfl, fun _ => rfl⟩

theorem mono (h : Leads O c a b) (le : c ≤ d) : Leads O d a b :=
  ⟨h.wires, h.memory, h.steps.imp fun _ => .imp_left (·.trans le)⟩

theorem trans (h : Leads O c a b) (h' : Leads O d b b') : Leads O (c + d) a b' where
  wires used := (h'.wires (h.wires used).1).imp_right fun same ω => (same ω).trans ((h.wires used).2 ω)
  memory ω := (h'.memory ω).trans (h.memory ω)
  steps :=
    have ⟨l, cost, run⟩ := h.steps
    have ⟨l', cost', run'⟩ := h'.steps
    ⟨l ++ l', stepsCost_append_le cost cost', fun ω => by rw [runSteps_append, run, run']⟩

theorem has (h : Leads O c a b) {g : Ω → Bit} : a.Has g → b.Has g := fun ⟨w, used, holds⟩ =>
  ⟨w, (h.wires used).1, fun ω => ((h.wires used).2 ω).trans (holds ω)⟩

end Leads

namespace Bench
variable (O a)

/-- Take some of the free wires. -/
theorem exists_fresh (κ : Type) [Finite κ] : ∃ (w : κ ↪ W) (rest : ℕ ↪ W),
    (∀ k, ¬ a.InUse (w k)) ∧ (∀ n, ¬ a.InUse (rest n)) ∧ ∀ k n, rest n ≠ w k :=
  let e := Finite.equivFin κ
  ⟨⟨fun k => a.free (e k), fun _ _ same => e.injective (Fin.ext (a.free.injective same))⟩,
    ⟨fun n => a.free (Nat.card κ + n), fun _ _ same => Nat.add_left_cancel (a.free.injective same)⟩,
    fun _ used => used _ rfl, fun _ used => used _ rfl, fun k n same => by
      have : Nat.card κ + n = e k := a.free.injective same
      omega⟩

/-- Steps that can write `v` on any free wires put it on the bench. -/
theorem exists_write [Finite κ] (v : Ω → Bits κ) (h : ∀ w : κ ↪ W, ∃ l, stepsCost l ≤ c ∧
    ∀ ω, runSteps (O ω) l (a.state ω) = (a.state ω).write w (v ω)) : ∃ b, Leads O c a b ∧ ∀ k, b.Has (v · k) := by
  obtain ⟨w, rest, fresh, free, apart⟩ := a.exists_fresh κ
  exact ⟨⟨fun ω => (a.state ω).write w (v ω), rest⟩,
    ⟨fun used => ⟨fun n same => free n (same ▸ used), fun _ => write_elsewhere _ _ fun k same => fresh k (same ▸ used)⟩,
      fun _ => rfl, h w⟩, fun k => ⟨w k, apart k, fun _ => write_at ..⟩⟩

/-- Two gates make the constants. -/
theorem exists_constants : ∃ b, Leads O (.gates 2) a b ∧ ∀ v, b.Has fun _ => v := by
  have one (a : Bench Ω W) (v : Bit) := a.exists_write O (c := .gates 1) (fun _ (_ : Unit) => v) fun w =>
    ⟨[.gate (fun _ _ => v) (w ()) (w ()) (w ())], by simp [stepsCost, Step.cost], fun _ => rfl⟩
  obtain ⟨b, first, zero⟩ := one a 0
  obtain ⟨b', second, unit⟩ := one b 1
  exact ⟨b', first.trans second, fun | 0 => second.has (zero ()) | 1 => unit ()⟩

variable {a}

theorem exists_gate (op : Bit → Bit → Bit) {g g' : Ω → Bit} : a.Has g → a.Has g' →
    ∃ b, Leads O (.gates 1) a b ∧ b.Has fun ω => op (g ω) (g' ω) := fun ⟨u, _, hu⟩ ⟨v, _, hv⟩ =>
  (a.exists_write O (fun ω (_ : Unit) => op (g ω) (g' ω)) fun w =>
    ⟨[.gate op u v (w ())], by simp [stepsCost, Step.cost], fun ω => by rw [← hu, ← hv]; rfl⟩).imp
    fun _ => .imp_right (· ())

theorem exists_circuit {f : X → Y} {n : ℕ} (h : HasCirc f n) {x : Ω → X} (hx : Carries a.Has x) :
    ∃ b, Leads O (.gates n) a b ∧ Carries b.Has fun ω => f (x ω) := by
  obtain ⟨m, few, wires, gates, outputs⟩ := h
  have all : ∃ b, Leads O (.gates m) a b ∧ ∀ g ∈ wires, b.Has fun ω => g (x ω) := by
    clear few outputs
    induction gates with
    | start => exact ⟨a, .refl, fun _ => hx.inputs⟩
    | gate op _ left right before =>
      obtain ⟨b, first, old⟩ := before
      obtain ⟨b', second, new⟩ := exists_gate O op (old _ left) (old _ right)
      refine ⟨b', first.trans second, ?_⟩
      rintro g (rfl | mem)
      exacts [new, second.has (old g mem)]
  obtain ⟨b, leads, has⟩ := all
  exact ⟨b, leads.mono (by simpa), fun v => leads.has (hx.const v), fun j => has _ (outputs j)⟩

theorem exists_query (k : I.Kind) [Finite (I.Query k)] [Finite (I.Answer k)] {x : Ω → Bits (I.Query k)}
    (hx : Carries a.Has x) : ∃ b, Leads O (.query I k) a b ∧ Carries b.Has fun ω => O ω k (x ω) := by
  choose query _ holds using hx.apply
  obtain ⟨b, leads, has⟩ := a.exists_write O (c := .query I k) (fun ω => O ω k (x ω)) fun w =>
    ⟨[.ask k query w], by simp [stepsCost], fun ω => by rw [show x ω = _ from (funext (holds · ω)).symm]; rfl⟩
  exact ⟨b, leads, .string (fun v => leads.has (hx.const v)) has⟩

/-- A string on the bench can be written on any wires that are in use, by way of free wires. -/
theorem exists_deliver (I : QuantumInterface) [Fintype κ] {v : Ω → Bits κ} (h : ∀ k, a.Has (v · k)) (target : κ ↪ W)
    (used : ∀ k, a.InUse (target k)) : ∃ l : Steps I W, stepsCost l ≤ .gates (2 * Fintype.card κ) ∧
      ∀ O ω, ∃ s : State W, runSteps O l (a.state ω) = s.write target (v ω) ∧ s.memory = (a.state ω).memory ∧
        ∀ {w}, a.InUse w → s.wires w = (a.state ω).wires w := by
  choose source inUse holds using h
  obtain ⟨buffer, -, fresh, -⟩ := a.exists_fresh κ
  obtain ⟨l, cost, there⟩ := exists_copy I source buffer fun i j same => fresh i (same ▸ inUse j)
  obtain ⟨l', cost', back⟩ := exists_copy I buffer target fun i j same => fresh j (same ▸ used i)
  refine ⟨l ++ l', (stepsCost_append_le cost cost').trans (by simp [two_mul]), fun O ω =>
    ⟨(a.state ω).write buffer ((a.state ω).wires ∘ source), ?_, rfl,
      fun used => write_elsewhere _ _ fun k same => fresh k (same ▸ used)⟩⟩
  rw [runSteps_append, there, back]
  exact congrArg _ (funext fun k => (write_at ..).trans (holds k ω))

end Bench
end EitherKEM
