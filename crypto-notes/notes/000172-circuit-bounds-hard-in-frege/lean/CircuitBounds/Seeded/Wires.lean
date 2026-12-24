import CircuitBounds.Seeded.Circuits
import CircuitBounds.Seeded.Programs
/-!
# Designing seeded circuits wire by wire

A wire is identified with the function that it computes. A refutation can read every wire, the auxiliary ones included, so
a design says which wires are allowed, and each gate has to be justified when it is added. `Realization.lean` turns the result
into a `SeededCircuit`. The sum of two bits is their exclusive or.
-/
namespace CircuitBounds
variable {X X₀ Y Z I : Type} {n c : ℕ}

/-- A wire depends on the input, and on something `x : X` that determines the seed. -/
abbrev Wire (X : Type) (n : ℕ) := X → Input n → Bool

structure Design (X : Type) (n : ℕ) where
  Allowed : Wire X n → Prop
  /-- The equation of a gate may rely on one of these. -/
  assumptions : Set (X → Input n → Prop)

namespace Design
variable (D : Design X n)

/-- `P` follows from at most one assumption. -/
def Holds (P : X → Input n → Prop) : Prop := (∀ x α, P x α) ∨ ∃ Γ ∈ D.assumptions, ∀ x α, Γ x α → P x α

theorem Holds.mono {D : Design X n} {P Q : X → Input n → Prop} (h : D.Holds P) (imp : ∀ x α, P x α → Q x α) : D.Holds Q :=
  Or.imp (fun h x α => imp x α (h x α)) (fun ⟨Γ, mem, h⟩ => ⟨Γ, mem, fun x α hx => imp x α (h x α hx)⟩) h

/-- A new wire is a seed bit, which is any wire that ignores the input, or an input bit, or a gate. -/
inductive Step : List (Wire X n) → Wire X n → Prop
  | seed {w} : D.Allowed w → (∀ x α β, w x α = w x β) → Step [] w
  | input (j) : D.Allowed (fun _ α => α j) → Step [] fun _ α => α j
  | gate (op : Op) {u v w} : D.Allowed w → D.Holds (fun x α => w x α = op.apply (u x α) (v x α)) → Step [u, v] w

/-- The design with no restrictions and no assumptions. -/
def free (X : Type) (n : ℕ) : Design X n := ⟨fun _ => True, ∅⟩

/-- Every wire that is determined by `view` is allowed. -/
def AllowsFunctionsOf (view : X → Input n → Y) : Prop := ∀ φ : Y → Bool, D.Allowed fun x α => φ (view x α)

theorem free_allows (view : X → Input n → Y) : (free X n).AllowsFunctionsOf view := fun _ => trivial

theorem AllowsFunctionsOf.comp {D : Design X n} {view : X → Input n → Y} {less : X → Input n → Z}
    (h : D.AllowsFunctionsOf view) (ψ : Y → Z) (e : ∀ x α, less x α = ψ (view x α)) : D.AllowsFunctionsOf less := fun φ => by
  simpa only [e] using h fun y => φ (ψ y)

end Design

/-- A seeded circuit with at most `c` nodes computes all the wires in `B`. -/
abbrev HasSeededCircuit (B : Set (Wire X n)) (c : ℕ) : Prop := Builds (Design.free X n).Step ∅ c B

namespace Builds
variable {D : Design X n} {A : Set (Wire X n)} {u v w : Wire X n}

theorem congr (h : Builds D.Step A c {u}) (e : ∀ x α, w x α = u x α) : Builds D.Step A c {w} :=
  (funext fun x => funext (e x) : w = u) ▸ h

theorem seed (allowed : D.Allowed w) (ignores : ∀ x α β, w x α = w x β) : Builds D.Step A 1 {w} :=
  .step (Design.Step.seed allowed ignores) (by simp)

theorem input (j : Fin n) (allowed : D.Allowed fun _ α => α j) : Builds D.Step A 1 {fun _ α => α j} :=
  .step (Design.Step.input j allowed) (by simp)

/-- A gate whose equation relies on an assumption. -/
theorem gateAssuming (op : Op) (hu : u ∈ A) (hv : v ∈ A) (allowed : D.Allowed w)
    (e : D.Holds fun x α => w x α = op.apply (u x α) (v x α)) : Builds D.Step A 1 {w} :=
  .step (Design.Step.gate op allowed e) (by simp [hu, hv])

theorem gate (op : Op) (hu : u ∈ A) (hv : v ∈ A) (allowed : D.Allowed w) (e : ∀ x α, w x α = op.apply (u x α) (v x α)) :
    Builds D.Step A 1 {w} :=
  .gateAssuming op hu hv allowed (.inl e)

/-- Any function of a few wires, by cases on each of them. -/
theorem function [Fintype I] (u : I → Wire X n) (known : ∀ i, u i ∈ A)
    (allowed : D.AllowsFunctionsOf fun x α i => u i x α) (φ : (I → Bool) → Bool) :
    Builds D.Step A (5 * 2 ^ Fintype.card I) {fun x α => φ fun i => u i x α} := by
  classical
  suffices h : ∀ (J : Finset I) (φ : (I → Bool) → Bool), DependsOn φ J →
      Builds D.Step A (5 * 2 ^ J.card - 4) {fun x α => φ fun i => u i x α} from
    (h Finset.univ φ (by simpa using dependsOn_univ φ)).le (Nat.sub_le _ _)
  intro J
  induction J using Finset.induction with
  | empty => exact fun φ h => Builds.seed (allowed φ) fun _ _ _ => h (by simp)
  | insert i J new ih =>
    intro φ h
    let case (c : Bool) (b : I → Bool) := φ (Function.update b i c)
    have build (c : Bool) := ih (case c) (Finset.erase_insert new ▸ h.update i c)
    have count : 5 * 2 ^ J.card - 4 + (5 * 2 ^ J.card - 4 + (1 + (1 + (1 + 1)))) ≤ 5 * 2 ^ (insert i J).card - 4 := by
      have := Nat.two_pow_pos J.card
      rw [Finset.card_insert_of_notMem new, pow_succ]
      omega
    refine le ?_ count
    refine (build true).bind fun S₁ s₁ one => ((build false).weaken s₁).bind fun S₂ s₂ zero => ?_
    have hi := s₂ (s₁ (known i))
    refine (gate .not hi hi (allowed fun b => !b i) fun _ _ => rfl).bind fun S₃ s₃ negated => ?_
    refine (gate .and (s₃ hi) (s₃ (s₂ (one rfl))) (allowed fun b => b i && case true b) fun _ _ => rfl).bind
      fun S₄ s₄ left => ?_
    refine (gate .and (s₄ (negated rfl)) (s₄ (s₃ (zero rfl))) (allowed fun b => !b i && case false b) fun _ _ => rfl).bind
      fun S₅ s₅ right => gate .or (s₅ (left rfl)) (right rfl) (allowed φ) fun x α => ?_
    have same : case (u i x α) (fun j => u j x α) = φ fun j => u j x α := congrArg φ (Function.update_eq_self _ _)
    rw [← same]
    cases e : u i x α <;> simp [e]

theorem binary (hu : u ∈ A) (hv : v ∈ A) (allowed : D.AllowsFunctionsOf fun x α => (u x α, v x α))
    (φ : Bool → Bool → Bool) : Builds D.Step A 20 {fun x α => φ (u x α) (v x α)} :=
  (function (fun i : Bool => cond i u v) (fun i => by cases i <;> assumption)
    (allowed.comp (fun p i => cond i p.1 p.2) fun _ _ => funext fun i => by cases i <;> rfl)
    fun b => φ (b true) (b false)).le (by simp)

/-- A binary operation, applied along a list of wires. -/
theorem fold (u : I → Wire X n) (known : ∀ i, u i ∈ A) (allowed : D.AllowsFunctionsOf fun x α i => u i x α)
    (φ : Bool → Bool → Bool) (start : Bool) (l : List I) :
    Builds D.Step A (20 * l.length + 1) {fun x α => l.foldr (fun i => φ (u i x α)) start} := by
  induction l with
  | nil => exact .seed (allowed fun _ => start) fun _ _ _ => rfl
  | cons i l ih =>
    refine (ih.bind fun S old new => binary (old (known i)) (new rfl) ?_ φ).le (by simp; omega)
    exact allowed.comp (fun b => (b i, l.foldr (fun i => φ (b i)) start)) fun _ _ => rfl

theorem sum [Fintype I] (u : I → Wire X n) (known : ∀ i, u i ∈ A) (allowed : D.AllowsFunctionsOf fun x α i => u i x α) :
    Builds D.Step A (20 * Fintype.card I + 1) {fun x α => ∑ i, u i x α} := by
  refine ((fold u known allowed (· + ·) 0 Finset.univ.toList).le (by simp)).congr fun x α => ?_
  rw [← Finset.sum_map_toList, List.sum_eq_foldr, List.foldr_map]

theorem any [Fintype I] (u : I → Wire X n) (known : ∀ i, u i ∈ A) (allowed : D.AllowsFunctionsOf fun x α i => u i x α)
    (e : ∀ x α, w x α = true ↔ ∃ i, u i x α = true) : Builds D.Step A (20 * Fintype.card I + 1) {w} := by
  refine ((fold u known allowed (· || ·) false Finset.univ.toList).le (by simp)).congr fun x α => ?_
  have (l : List I) : l.foldr (fun i b => u i x α || b) false = l.any (u · x α) := by induction l <;> simp [*]
  rw [this, Bool.eq_iff_iff, e]
  simp

theorem all [Fintype I] (u : I → Wire X n) (known : ∀ i, u i ∈ A) (allowed : D.AllowsFunctionsOf fun x α i => u i x α)
    (e : ∀ x α, w x α = true ↔ ∀ i, u i x α = true) : Builds D.Step A (20 * Fintype.card I + 1) {w} := by
  refine ((fold u known allowed (· && ·) true Finset.univ.toList).le (by simp)).congr fun x α => ?_
  have (l : List I) : l.foldr (fun i b => u i x α && b) true = l.all (u · x α) := by induction l <;> simp [*]
  rw [this, Bool.eq_iff_iff, e]
  simp

/-- A seeded circuit can be used as a part, if every function of its seed and the input is allowed. -/
theorem subcircuit {G : I → Wire X₀ n} (h : HasSeededCircuit (Set.range G) c) (key : X → X₀)
    (allowed : D.AllowsFunctionsOf fun x α => (key x, α)) : Builds D.Step A c (Set.range fun i x => G i (key x)) := by
  refine (h.simulate (b := 1) (A' := A) (fun w => {fun x => w (key x)}) (by simp) ?_).mono subset_rfl (by simp) ?_
  · intro premises w step S _ known
    have ok := allowed fun p => w p.1 p.2
    cases step with
    | seed _ ignores => exact .seed ok fun _ => ignores _
    | input j => exact .input j ok
    | @gate op u v _ _ e =>
      obtain e | ⟨_, ⟨⟩, _⟩ := e
      exact .gate op (known u (by simp) rfl) (known v (by simp) rfl) ok fun _ => e _
  · rintro _ ⟨i, rfl⟩
    exact ⟨G i, ⟨i, rfl⟩, rfl⟩

end Builds
end CircuitBounds
