import CircuitMinimization.Identity.Formula
import CircuitMinimization.Identity.Layout
import CircuitMinimization.Identity.Wires

/-! # The tables

Multiply the identity for the wires by the constraints, and sum over all assignments. Each product can be summed slice by slice. What one
slice contributes depends only on the point x and on the part of the description that lies in the slice, so it is a lookup. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

-- The finiteness of nested products and function types takes many instances.
set_option synthInstance.maxSize 512

variable {n s Q J n₀ w B g : ℕ}

/-- The entry of the table of the slice k in the direction q, at the pointer p. Here F is the slice's factor in the identity for the
wires. -/
def sliceTable {q : Fin Q} {k : V J} (F : ({e : End Q J n₀ // e.1 q = k} → F2) → F2)
    (p : {a : Arc Q J n₀ // a.1 q = k} → Constraint n Q J n₀) (x : V n) : F2 :=
  ∑ β, F β * ∏ a : {a : Arc Q J n₀ // a.1 q = k}, holds (p a) a.1 (fun port => β ⟨(a.1.1, port), a.2⟩) x

theorem described_eq_sum {I : Type} [Fintype I] {direction : I → Fin Q}
    {F : ∀ i k, ({e : End Q J n₀ // e.1 (direction i) = k} → F2) → F2}
    (wires : ∀ α, (if Consistent α then 1 else 0) = ∑ i, ∏ k, F i k fun e => α e.1) (d : Arc Q J n₀ → Constraint n Q J n₀)
    (x : V n) : described d x = ∑ i, ∏ k, sliceTable (F i k) (fun a => d a.1) x := by
  simp only [described, wires, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold sliceTable
  convert sum_prod_sides (fun e : End Q J n₀ => e.1 (direction i)) fun k β =>
    F i k β * ∏ a : {a : Arc Q J n₀ // a.1 (direction i) = k}, holds (d a.1) a.1 (fun port => β ⟨(a.1.1, port), a.2⟩) x with α
  rw [prod_mul_distrib]
  exact congrArg _ (Fintype.prod_fiberwise (fun a : Arc Q J n₀ => a.1 (direction i))
    fun a => holds (d a) a (fun port => α (a.1, port)) x).symm

/-- An entry is computed by trying all assignments to the ends in its slice. -/
theorem hasCirc_sliceTable {q : Fin Q} {k : V J} (F : ({e : End Q J n₀ // e.1 q = k} → F2) → F2)
    (p : {a : Arc Q J n₀ // a.1 q = k} → Constraint n Q J n₀) :
    HasCirc (sliceTable F p) (2 ^ (2 * arcs Q J n₀ / 2 ^ J) * (2 * arcs Q J n₀ + 2)) := by
  have ends : Fintype.card {e : End Q J n₀ // e.1 q = k} ≤ 2 * arcs Q J n₀ / 2 ^ J := by
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos J)).2 ((card_slice q k).trans (le_of_eq ?_))
    simp only [← card_arc, Fintype.card_prod, Fintype.card_bool]
    ring
  have tails : Fintype.card {a : Arc Q J n₀ // a.1 q = k} ≤ arcs Q J n₀ := (Fintype.card_subtype_le _).trans card_arc.le
  refine (HasCirc.sum univ fun β _ => ((IsProj.const (F β)).hasCirc (s := 0)).mul
    (HasCirc.prod univ fun a _ => hasCirc_holds (p a) a.1 fun port => β ⟨(a.1.1, port), a.2⟩)).mono ?_
  rw [card_univ, card_univ, Fintype.card_fun, ZMod.card, len_F2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ends) (by omega)

/-- The grid with the parameters Q, J and n₀ suits circuits with n inputs and s gates. Hops have the length w, a constraint takes B bits,
and everything stays within the budget g. -/
structure Fits (n s Q J n₀ w B g : ℕ) : Prop where
  large : 6 ≤ s
  directions : 0 < Q
  hops : 0 < w
  room : ((10 * s : ℕ) : ℝ) / (4 ^ (J * Q) : ℕ) + √(12 * (10 * s : ℕ)) ≤ n₀
  constraints : 2 ^ 8 * (n + 2 + arcs Q J n₀) ^ 2 ≤ 2 ^ B
  products : logProducts (arcs Q J n₀) Q (2 ^ J) w ≤ g
  pointers : arcs Q J n₀ * B ≤ g * 2 ^ J
  entries : 2 ^ (2 * arcs Q J n₀ / 2 ^ J) * (2 * arcs Q J n₀ + 2) ≤ 2 ^ g

theorem card_constraint_le : Fintype.card (Constraint n Q J n₀) ≤ 2 ^ 8 * (n + 2 + arcs Q J n₀) ^ 2 := by
  have sources : Fintype.card (Source n Q J n₀) ≤ n + 2 + arcs Q J n₀ := by
    rw [Fintype.card_sum, Fintype.card_sum, card_idx, len_fun, len_F2, ZMod.card, Fintype.card_fin, mul_one, ← card_arc]
    exact Nat.add_le_add_left (Fintype.card_le_of_injective (fun b => ((0, b) : Arc Q J n₀)) fun _ _ h => (Prod.mk.inj h).2) _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  exact Nat.mul_le_mul (by simp) (Nat.pow_le_pow_left sources 2)

theorem Fits.exists_universal (fits : Fits n s Q J n₀ w B g) :
    ∃ (ν : ℕ) (F : LookupFormula n (arcs Q J n₀ * B) ν (2 ^ J) g), F.IsUniversal s := by
  obtain ⟨I, _, direction, F, few, wires⟩ := wires_are_short_sum Q J n₀ fits.directions fits.hops
  -- Write each constraint with B bits.
  obtain ⟨encode, distinct⟩ := exists_code (Constraint n Q J n₀) (k := B)
    (by rw [Nat.card_eq_fintype_card]; exact card_constraint_le.trans fits.constraints)
  have : Nonempty (Constraint n Q J n₀) := ⟨(0, fun _ => .inl (.inr 0))⟩
  obtain ⟨decode, decodes⟩ := distinct.hasLeftInverse
  refine LookupFormula.exists_universal (P := Arc Q J n₀ × Fin B)
    (Read := fun i k => {a : Arc Q J n₀ // a.1 (direction i) = k} × Fin B) (fun _ _ r => (r.1.1, r.2))
    (fun i k p => sliceTable (F i k) fun a => decode fun j => p (a, j)) (by rw [Fintype.card_prod, card_arc, Fintype.card_fin])
    (by simp) ?_ (fun i k => ?_) (fun i k p => (hasCirc_sliceTable _ _).mono fits.entries) fun f small => ?_
  · have := few.trans (Real.rpow_le_rpow_of_exponent_le one_le_two fits.products)
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  · refine Nat.le_of_mul_le_mul_right (le_trans ?_ fits.pointers) (Nat.two_pow_pos J)
    rw [Fintype.card_prod, Fintype.card_fin, mul_right_comm]
    exact Nat.mul_le_mul_right B ((card_slice _ k).trans card_arc.le)
  · obtain ⟨G⟩ := exists_network small fits.large
    obtain ⟨d, describes⟩ := G.exists_description fits.room
    refine ⟨fun position => encode (d position.1) position.2, fun x => ?_⟩
    rw [← congrFun describes x, described_eq_sum wires]
    exact sum_congr rfl fun i _ => prod_congr rfl fun k _ =>
      congrArg (sliceTable (F i k) · x) (funext fun a => decodes (d a.1))

end CircuitMinimization.Identity
