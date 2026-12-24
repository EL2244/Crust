import Vrf.Symmetric.ManyIdeal.Main
import Vrf.Symmetric.Sharp.Witness.Met
import Vrf.Symmetric.Quantum.Witness.Met
/-! # Quantum players against two owners meet the budgets -/
noncomputable section
namespace Vrf.Symmetric.ManyIdeal.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right Block
open Sharp.Witness (In long keyed)
open Quantum.Witness (thenAsk thenAsk_counted thenAsk_calls)
theorem hashed {Q : Type} {R : Q → Type} {a o : Q → Bool} {c φ m} (h : ∀ i, a (c i)) : Counted a o 1 1 1 1 (thenAsk (R := R) c φ m) :=
  ((Ideal.Witness.sums_holds ..).1 h).bind (n := 1) fun _ => by exact ⟨Bool.toNat_le _, fun _ => trivial⟩
/-- One quantum query on both directions of P, and a request to the second of two owners, in the four games for many owners. -/
def Budgets : Prop :=
  (let B : (long.keyed.crowd 2).values.guessing.Player (List (Fin 2 × Bits (Fin 128))) := fun _ =>
      (fun _ => [(0, 0)]) <$> thenAsk (fun i => .inl (.inr (i = 0, 0))) (fun _ => bit) (.inr (.output (1, 0)));
    Ideal.Mode.BudgetAny B 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
  Ideal.Mode.BudgetAny (S := long.keyed.testedAny 2)
    (fun _ => thenAsk (fun i => .inl (.inr (i = 0, 0))) (fun _ => bit) (.inr (.output (1, 0)))) 1 1 0 1 1 1 1 ∧
  (let B : (keyed.crowd 2).values.guessing.Player (List (Fin 2 × Bits (Fin 128))) := fun _ =>
      (fun _ => [(0, 0)]) <$> thenAsk (fun i => .inl (.inr (i = 0, 0))) (fun _ => bit) (.inr (.output (1, 0)));
    BudgetAny B 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
  BudgetAny (S := keyed.testedAny 2) (fun _ => thenAsk (fun i => .inl (.inr (i = 0, 0))) (fun _ => bit) (.inr (.output (1, 0)))) 1 1 0 1 1 1 1 ∧
  Core.work (1 : ℕ) (max (1 : ℕ) ((1 : ℕ) + 1)) (0 : ℕ) ≤ 2 ^ 5 ∧ Core.work (1 : ℕ) (1 : ℕ) (1 + 2 + 1 : ℕ) ≤ 2 ^ 5
theorem budgets : Budgets := by
  refine ⟨⟨⟨(plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ ((thenAsk_counted (fun _ => rfl) rfl).map _), fun _ => (hashed fun _ => rfl).map _,
      fun _ => Law.calls_map.2 (thenAsk_calls fun _ => rfl)⟩, fun _ => Law.calls_map.2 (thenAsk_calls fun _ => rfl), fun _ => Hop.leaves_map _ fun _ => le_rfl⟩,
    ⟨(plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (thenAsk_counted (fun _ => rfl) rfl), fun _ => hashed fun _ => rfl, fun _ => thenAsk_calls fun _ => rfl⟩,
    ⟨⟨(plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ ((thenAsk_counted (fun _ => rfl) rfl).map _), fun _ => (hashed fun _ => rfl).map _,
      fun _ => Law.calls_map.2 (thenAsk_calls fun _ => rfl)⟩, fun _ => Law.calls_map.2 (thenAsk_calls fun _ => rfl), fun _ => Hop.leaves_map _ fun _ => le_rfl⟩,
    ⟨(plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (thenAsk_counted (fun _ => rfl) rfl), fun _ => hashed fun _ => rfl, fun _ => thenAsk_calls fun _ => rfl⟩, ?_, ?_⟩
  · have : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    norm_num [Core.work, mul_pow, this]
  · have : √(4 : ℝ) = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    norm_num [Core.work, this]
end Vrf.Symmetric.ManyIdeal.Witness
