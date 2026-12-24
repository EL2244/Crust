import SearchToDecision.Circuits.Machine
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-!
# Putting circuits together

Costs add under composition, and wiring is free.
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography
open Fintype (card)

/-- Any function of two bits is one gate. -/
theorem hasCirc_gate (op : Bool → Bool → Bool) : HasCirc (fun x : Bool × Bool => op x.1 x.2) 1 :=
  .boolOp (s := 0) (t := 0) op IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc

namespace Machine
variable {F α β γ τ : Type} [Fintype F] [Bits F] [Bits α] [Bits β] [Bits γ] {M : Machine F} {s t : ℝ}

theorem one_le_unit [Nonempty F] (M : Machine F) : 1 ≤ M.unit := by
  have : 0 < card F := Fintype.card_pos
  unfold unit
  exact Nat.one_le_pow _ _ (by omega)

namespace Computes

theorem nonneg {f : α → β} (hf : M.Computes f s) [Nonempty F] : 0 ≤ s := by
  obtain ⟨_, gates, -, -, cost⟩ := hf
  exact nonneg_of_mul_nonneg_left (gates.cast_nonneg.trans cost) (Nat.cast_pos.2 M.one_le_unit)

theorem mono {f : α → β} (hf : M.Computes f s) (le : s ≤ t) : M.Computes f t := by
  obtain ⟨A, gates, circuit, value, cost⟩ := hf
  exact ⟨A, gates, circuit, value, by grw [cost, le]⟩

/-- A circuit without the oracle. -/
theorem of_hasCirc {f : α → β} {gates : ℕ} (hf : HasCirc f gates) (cost : gates ≤ s * M.unit) : M.Computes f s :=
  ⟨fun _ => f, gates, hf.hasOracleCirc, rfl, cost⟩

/-- A gate costs at most one operation. -/
theorem of_gates [Nonempty F] {f : α → β} {gates : ℕ} (hf : HasCirc f gates) : M.Computes f gates :=
  of_hasCirc hf (le_mul_of_one_le_right gates.cast_nonneg (Nat.one_le_cast.2 M.one_le_unit))

/-- Wiring is free. -/
theorem wiring {f : α → β} (hf : IsProj f) : M.Computes f 0 := of_hasCirc (gates := 0) hf.hasCirc (by simp)

/-- A call of the oracle is one operation. -/
theorem oracle [Nonempty F] : M.Computes M.oracle 1 :=
  ⟨fun O x => O x, len Bool, .query, rfl, by rw [len_bool, one_mul]; exact Nat.cast_le.2 M.one_le_unit⟩

theorem id : M.Computes (fun x : α => x) 0 := wiring .id

theorem const (b : β) : M.Computes (fun _ : α => b) 0 := wiring (.const b)

theorem comp {g : β → γ} {f : α → β} (hg : M.Computes g s) (hf : M.Computes f t) : M.Computes (fun x => g (f x)) (s + t) := by
  obtain ⟨B, b, circuitB, rfl, costB⟩ := hg
  obtain ⟨A, a, circuitA, rfl, costA⟩ := hf
  exact ⟨_, _, circuitB.comp circuitA, rfl, by grw [Nat.cast_add, costA, costB, add_mul]⟩

theorem pair {f : α → β} {g : α → γ} (hf : M.Computes f s) (hg : M.Computes g t) :
    M.Computes (fun x => (f x, g x)) (s + t) := by
  obtain ⟨A, a, circuitA, rfl, costA⟩ := hf
  obtain ⟨B, b, circuitB, rfl, costB⟩ := hg
  exact ⟨_, _, circuitA.prodMk circuitB, rfl, by grw [Nat.cast_add, costA, costB, add_mul]⟩

theorem then_wiring {g : β → γ} {f : α → β} (hf : M.Computes f s) (hg : IsProj g) : M.Computes (fun x => g (f x)) s :=
  ((wiring hg).comp hf).mono (zero_add s).le

theorem fst {f : α → β × γ} (hf : M.Computes f s) : M.Computes (fun x => (f x).1) s := hf.then_wiring IsProj.id.fst

theorem snd {f : α → β × γ} (hf : M.Computes f s) : M.Computes (fun x => (f x).2) s := hf.then_wiring IsProj.id.snd

theorem pi [Fintype τ] {f : α → τ → β} (hf : ∀ i, M.Computes (fun x => f x i) s) : M.Computes f (card τ * s) := by
  choose A gates circuit value cost using hf
  refine ⟨fun O x i => A i O x, _, .pi fun i => (circuit i).mono (Nat.le_floor (cost i)), ?_, ?_⟩
  · exact funext fun x => funext fun i => congrFun (value i) x
  · rcases isEmpty_or_nonempty τ with empty | ⟨⟨i⟩⟩
    · simp
    · grw [Nat.cast_mul, Nat.floor_le ((gates i).cast_nonneg.trans (cost i)), mul_assoc]

/-- Any gate with two arguments. -/
theorem gate (op : Bool → Bool → Bool) {f g : α → Bool} (hf : M.Computes f s) (hg : M.Computes g t) [Nonempty F] :
    M.Computes (fun x => op (f x) (g x)) (s + t + 1) :=
  ((of_gates (hasCirc_gate op)).comp (hf.pair hg)).mono (by rw [Nat.cast_one, add_comm])

end Computes
end Machine

end SearchToDecision
