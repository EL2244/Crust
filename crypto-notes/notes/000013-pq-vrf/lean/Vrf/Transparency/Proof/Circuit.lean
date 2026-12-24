import Vrf.Transparency.Statement.Circuit
import Mathlib.Data.Finset.Sort
/-! Values of wires: the gate equations, their one solution, and ring maps. -/
namespace Vrf.Transparency
variable {R J W A B : Type} [CommRing A] [CommRing B]
/-- What a gate gives when the wires carry `v`. -/
def Gate.eval (key : J → A) (row : R → A) (v : W → A) : Gate R J W → A
  | .row i => row i | .key j => key j | .one => 1 | .xor l => (l.map v).sum | .and a b => v a * v b
namespace Circuit
variable (C : Circuit R J W) (key : J → A) (row : R → A)
theorem val_eq (n : W) : C.val key row n = (C.gate n).eval key row (C.val key row) := by
  rw [val]; split <;> simp [*, Gate.eval]
theorem val_row {n : W} {i : R} (h : C.gate n = .row i) : C.val key row n = row i := by rw [val_eq, h]; rfl
theorem val_key {n : W} {j : J} (h : C.gate n = .key j) : C.val key row n = key j := by rw [val_eq, h]; rfl
theorem val_one {n : W} (h : C.gate n = .one) : C.val key row n = 1 := by rw [val_eq, h]; rfl
theorem val_xor {n : W} {l : List W} (h : C.gate n = .xor l) : C.val key row n = (l.map (C.val key row)).sum := by
  rw [val_eq, h]; rfl
theorem val_and {n a b : W} (h : C.gate n = .and a b) : C.val key row n = C.val key row a * C.val key row b := by
  rw [val_eq, h]; rfl
/-- Induction along the gates. -/
theorem induct {P : W → Prop} (step : ∀ n, (∀ l, C.gate n = .xor l → ∀ a ∈ l, P a) →
    (∀ a b, C.gate n = .and a b → P a ∧ P b) → P n) (n : W) : P n := by
  induction h : C.rank n using Nat.strong_induction_on generalizing n with
  | _ k ih => exact step n (fun l e a ha => ih _ (h ▸ C.rank_xor n l e a ha) a rfl) fun a b e =>
      ⟨ih _ (h ▸ (C.rank_and n a b e).1) a rfl, ih _ (h ▸ (C.rank_and n a b e).2) b rfl⟩
/-- An assignment that meets every gate's equation is the circuit's. -/
theorem val_unique (v : W → A) (h : ∀ n, v n = (C.gate n).eval key row v) (n : W) : C.val key row n = v n := by
  induction n using C.induct with
  | step n hx ha =>
    rw [val_eq, h n]
    cases e : C.gate n with
    | xor l => exact congrArg List.sum (List.map_congr_left (hx l e))
    | and a b => simp [Gate.eval, ha a b e]
    | _ => rfl
theorem map_val (f : A →+* B) (n : W) : f (C.val key row n) = C.val (fun j => f (key j)) (fun i => f (row i)) n := by
  refine (C.val_unique _ _ (fun n => f (C.val key row n)) (fun n => ?_) n).symm
  rw [val_eq]; cases C.gate n <;> simp [Gate.eval, map_list_sum, Function.comp_def]
theorem accepts_map (f : A →+* B) (hf : Function.Injective f) :
    C.Accepts (fun j => f (key j)) (fun i => f (row i)) ↔ C.Accepts key row :=
  forall₂_congr fun n _ => by rw [← map_val, map_eq_zero_iff f hf]
end Circuit
end Vrf.Transparency
