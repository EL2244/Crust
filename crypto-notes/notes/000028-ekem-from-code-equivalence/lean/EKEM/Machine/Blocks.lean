import EKEM.Machine.Charts

/-! # Deterministic pieces of program -/

noncomputable section
namespace EKEM.Machine
open Matrix Shared.Quantum

variable {Array Qubit Exit : Type} {s t u : ℕ} {D D' : Set (Cell Array)} {M M' M'' : Memory Array}

/-- Only cells of `D` have changed. -/
def Changes (D : Set (Cell Array)) (M M' : Memory Array) : Prop := ∀ c ∉ D, M' c = M c

theorem Changes.refl : Changes D M M := fun _ _ => rfl

theorem Changes.trans (h : Changes D M M') (h' : Changes D M' M'') : Changes D M M'' :=
  fun c hc => (h' c hc).trans (h c hc)

theorem Changes.mono (h : Changes D M M') (sub : D ⊆ D') : Changes D' M M' := fun c hc => h c fun mem => hc (sub mem)

/-- Whatever the outcomes, at most `t` steps lead from `V₀` to `V₁`, and change only cells of `D`. -/
def Passes (t : ℕ) (D : Set (Cell Array)) (V₀ V₁ : Claim Array Qubit) : Prop :=
  ∀ M u, (∀ M', Changes D M M' → V₁.halts M' u) → V₀.halts M (t + u)

variable {V₀ V₁ V₂ : Claim Array Qubit}

theorem Passes.refl : Passes t D V₀ V₀ := fun M _ h => V₀.mono (h M .refl) (Nat.le_add_left _ _)

theorem Passes.mono (h : Passes s D V₀ V₁) (le : s ≤ t) (sub : D ⊆ D') : Passes t D' V₀ V₁ :=
  fun M u rest => V₀.mono (h M u fun M' ch => rest M' (ch.mono sub)) (by omega)

theorem Passes.trans (h : Passes s D V₀ V₁) (h' : Passes t D V₁ V₂) : Passes (s + t) D V₀ V₂ :=
  fun M u rest => Nat.add_assoc .. ▸ h M _ fun M' ch => h' M' u fun M'' ch' => rest M'' (ch.trans ch')

variable [Fintype Qubit] [DecidableEq Qubit]

/-- An instruction whose two outcomes are the same. -/
def Deterministic : Step Array Qubit → Prop
  | .coin _ | .measure .. => False
  | _ => True

theorem Follows.deterministic {o : Step Array Qubit} {H input} {V : Bool → Claim Array Qubit}
    (h : Follows o H input V₀ V) (det : Deterministic o) {ψ r}
    (rest : (V (o.jumps M)).yields (o.effect input (o.outcome H M false) M) (o.act H false ψ) r) : V₀.yields M ψ r := by
  have := h.yields M ψ (fun _ => r) fun b => by cases o <;> first | exact rest | exact det.elim
  have weight : o.weight = 1 / 2 := by cases o <;> first | exact det.elim | rfl
  rwa [weight, show 1 / 2 * (r + r) = r by ring] at this

/-- A piece of `t` steps applies `act` to the memory, of which it changes only `D`, and `U` to the qubits. -/
structure Block (t : ℕ) (D : Set (Cell Array)) (act : Hash → (ℕ → Bool) → Memory Array → Memory Array)
    (U : Hash → (ℕ → Bool) → Memory Array → Ket (Qubit → Bool) → Ket (Qubit → Bool)) : Prop where
  changes : ∀ H input M, Changes D M (act H input M)
  chart : HasChart t fun H input V₀ (V : Unit → Claim Array Qubit) =>
    Passes t D V₀ (V ()) ∧ ∀ M ψ r, (V ()).yields (act H input M) (U H input M ψ) r → V₀.yields M ψ r

namespace Block
variable {act act' : Hash → (ℕ → Bool) → Memory Array → Memory Array}
  {U U' : Hash → (ℕ → Bool) → Memory Array → Ket (Qubit → Bool) → Ket (Qubit → Bool)}

theorem mono (h : Block s D act U) (le : s ≤ t) (sub : D ⊆ D') : Block t D' act U :=
  ⟨fun _ _ _ => (h.changes _ _ _).mono sub, h.chart.mono le fun _ _ _ _ h => ⟨h.1.mono le sub, h.2⟩⟩

theorem skip : Block t D (fun _ _ M => M) fun _ _ _ (ψ : Ket (Qubit → Bool)) => ψ :=
  ⟨fun _ _ _ => .refl, (HasChart.goto ()).mono t.zero_le fun _ _ _ _ eq => eq ▸ ⟨.refl, fun _ _ _ h => h⟩⟩

/-- A block followed by any chart. -/
theorem before (h : Block s D act U) {P : Spec Array Qubit Exit} (hP : HasChart t P) :
    HasChart (s + t) fun H input V₀ V => ∃ V₁,
      (Passes s D V₀ V₁ ∧ ∀ M ψ r, V₁.yields (act H input M) (U H input M ψ) r → V₀.yields M ψ r) ∧ P H input V₁ V :=
  h.chart.seq (fun _ => none) hP

theorem seq (h : Block s D act U) (h' : Block t D act' U') :
    Block (s + t) D (fun H input M => act' H input (act H input M))
      fun H input M ψ => U' H input (act H input M) (U H input M ψ) :=
  ⟨fun _ _ _ => (h.changes _ _ _).trans (h'.changes _ _ _), (h.before h'.chart).mono le_rfl
    fun _ _ _ _ ⟨_, first, second⟩ => ⟨first.1.trans second.1, fun _ _ _ rest => first.2 _ _ _ (second.2 _ _ _ rest)⟩⟩

theorem step (o : Step Array Qubit) (det : Deterministic o) (fits : Fits o)
    (changes : ∀ input y M, Changes D M (o.effect input y M)) :
    Block (price o) D (fun H input M => o.effect input (o.outcome H M false) M) fun H _ _ ψ => o.act H false ψ :=
  ⟨fun _ _ _ => changes _ _ _, (HasChart.step o fits fun _ => ()).mono le_rfl fun _ _ _ _ h =>
    ⟨fun M u rest => h.halts M u fun _ => rest _ (changes _ _ _), fun _ _ _ rest => h.deterministic det rest⟩⟩

end Block

theorem fits_of_elementary {Qubit : Type} {o : Step Array Qubit} (h : o.operation = .elementary) : Fits o :=
  fun _ _ _ eq => by simp [h] at eq

/-- Leave by the exit `e` if the cell holds 1, and otherwise go on. -/
theorem HasChart.unless {P : Spec Array Qubit Exit} (hP : HasChart t P) (c : Cell Array) (e : Exit) :
    HasChart (1 + t) fun H input V₀ V => ∃ V₁,
      ((∀ M u, (V e).halts M u → V₁.halts M u → V₀.halts M (1 + u)) ∧
        ∀ M ψ r, (bif M c then V e else V₁).yields M ψ r → V₀.yields M ψ r) ∧ P H input V₁ V := by
  refine ((HasChart.step (.jump c none) (fits_of_elementary rfl) id).seq (bif · then some e else none)
    hP).mono le_rfl ?_
  rintro H input V₀ V ⟨V₁, h, rest⟩
  refine ⟨V₁, ⟨fun M u out on => h.halts M u fun _ => ?_, fun M ψ r rest => h.deterministic trivial ?_⟩, rest⟩
  · simp only [Instr.jumps]
    cases M c <;> assumption
  · simp only [Instr.jumps]
    revert rest
    cases M c <;> exact id

end EKEM.Machine
