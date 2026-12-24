import NoQuantumKEM.Background.Algorithms

/-!
# Algorithms that measure a key and keep it

Such an algorithm has a classical outcome `a`. We describe it by an instrument: `M a ρ` is the state that it leaves when
the input is `ρ` and the outcome is `a`, multiplied by the probability of that outcome.
-/

noncomputable section
namespace NoQuantumKEM
open Finset Shared.Quantum

variable {X Y W : Register} [AddCommGroup Y] {α β In Out : Type} [Fintype α] [Fintype β] [Fintype In] [DecidableEq In]
  [Fintype Out] {M M' : (X → Y) → α → Op In → Op W} {q r : ℕ}

/-- One algorithm with at most `q` queries applies the instrument `M H` when its oracle is `H`. -/
def InstrumentCosts (M : (X → Y) → α → Op In → Op W) (q : ℕ) : Prop :=
  ∃ Φ : (X → Y) → Op In → Op (α × W), Costs Φ q ∧ ∀ H a ρ, branch (Φ H ρ) a = M H a ρ

namespace InstrumentCosts

theorem mono (h : InstrumentCosts M q) (le : q ≤ r) : InstrumentCosts M r := h.imp fun _ hΦ => ⟨hΦ.1.mono le, hΦ.2⟩

theorem congr (h : InstrumentCosts M q) (e : ∀ H a ρ, M H a ρ = M' H a ρ) : InstrumentCosts M' q :=
  h.imp fun _ hΦ => ⟨hΦ.1, fun H a ρ => (hΦ.2 H a ρ).trans (e H a ρ)⟩

theorem isInstrument [DecidableEq α] (h : InstrumentCosts M q) (H : X → Y) : IsInstrument (M H) := by
  obtain ⟨Φ, costs, e⟩ := h
  simpa only [e] using isInstrument_branch.comp_channel (costs.isChannel H)

variable [Nonempty In]

theorem splice (h : InstrumentCosts M q) (B : X → Prop) [DecidablePred B] (G : X → Y) :
    InstrumentCosts (fun H => M fun x => if B x then G x else H x) q :=
  h.elim fun _ hΦ => ⟨_, hΦ.1.splice B G, fun _ => hΦ.2 _⟩

variable [DecidableEq α]

/-- Apply a channel, and report a fixed outcome. -/
theorem of_channel {Φ : (X → Y) → Op In → Op W} (h : Costs Φ q) (a₀ : α) :
    InstrumentCosts (fun H a ρ => if a = a₀ then Φ H ρ else 0) q :=
  ⟨_, h.andThen (StateCosts.const (isState_ket a₀).isDensity).prepend, fun H a ρ => by
    by_cases e : a = a₀ <;> simp [branch_kronecker, ketbra_apply, ket_apply, e]⟩

variable [Nonempty α]

/-- Go on with a channel that depends on the outcome. -/
theorem andThen (h : InstrumentCosts M q) {next : α → (X → Y) → Op W → Op Out} (h' : ∀ a, Costs (next a) r) :
    Costs (fun H ρ => ∑ a, next a H (M H a ρ)) (q + r) :=
  h.elim fun _ hΦ => (hΦ.1.bind h').congr fun _ _ => by simp only [hΦ.2]

/-- Go on with an instrument that depends on the outcome. -/
theorem bind (h : InstrumentCosts M q) {N : α → (X → Y) → β → Op W → Op W} (h' : ∀ a, InstrumentCosts (N a) r) :
    InstrumentCosts (fun H b ρ => ∑ a, N a H b (M H a ρ)) (q + r) := by
  choose Ψ costs e using h'
  exact ⟨_, h.andThen costs, fun H b ρ => ((hasKraus_branch b).map_sum _ _).trans (sum_congr rfl fun a _ => e ..)⟩

/-- Report a function of the outcome. -/
theorem map [DecidableEq β] (h : InstrumentCosts M q) (f : α → β) :
    InstrumentCosts (fun H b ρ => ∑ a, if b = f a then M H a ρ else 0) q :=
  h.bind (r := 0) (N := fun a _ b ρ => if b = f a then ρ else 0) fun a => of_channel (Costs.const isChannel_id) (f a)

end InstrumentCosts

end NoQuantumKEM
