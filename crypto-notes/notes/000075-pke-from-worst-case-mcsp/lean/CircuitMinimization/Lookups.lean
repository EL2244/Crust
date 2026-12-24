import CircuitMinimization.Identity.Formula
import CircuitMinimization.Labels
import LearningDnf.LookupGenerator

/-! # The pseudorandom labels are sums of products of lookups

Write each of the hard circuits by the universal formula. The points turn into public tables and the circuits into secret pointers.
The masks of the scheme need nothing else about the circuits. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

/-- **Lemma 10.6.** Pseudorandom labels give a lookup generator with 2^A outputs at level L. Each output is a sum of 2^b products of K
lookups, at pointers of b bits. -/
theorem PseudorandomLabels.lookup_generator {n s J v ν K g L₀ A b L : ℕ} (labels : PseudorandomLabels n s J L₀)
    {F : LookupFormula n v ν K g} (universal : F.IsUniversal s) (factors : 0 < K) (pointers : g ≤ b)
    (products : J * 2 ^ g ≤ 2 ^ b) (outputs : A ≤ L₀) (level : L + g + 2 ≤ L₀) : LearningDnf.HasLookupGenerator A K b L := by
  choose d describes using fun ω τ => universal.covers _ (labels.small ω τ)
  -- A distinguisher reads few entries of the tables, and each of them is cheap to compute from the points.
  let tables (x : Fin (2 ^ L₀) → Fin J → V n) (r : Fin (2 ^ L₀)) (i : Fin J × Fin ν) (k : Fin K) (p : V g) : F2 :=
    F.entry i.2 k p (x r i.1)
  have cheap : LocalCirc tables (2 ^ g) := .pi fun r => .pi fun i => .pi fun k => .pi fun p =>
    ((universal.cheap i.2 k p).comp_proj (f := fun x : Fin (2 ^ L₀) → Fin J → V n => x r i.1) (by fun_prop)).localCirc
  have room : 2 ^ L + (2 * 2 ^ L + 1) * 2 ^ g ≤ 2 ^ L₀ := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos level)
    have := Nat.le_mul_of_pos_right (2 ^ L) (Nat.two_pow_pos g)
    have := Nat.le_mul_of_pos_left (2 ^ g) (Nat.two_pow_pos L)
    rw [pow_add, pow_add, add_mul, mul_assoc 2]
    omega
  have random := labels.random.weaken cheap Function.injective_id room
  have same (ω r) : ∑ τ, labels.f ω τ (labels.point ω r τ) =
      ∑ i : Fin J × Fin ν, ∏ k, tables (labels.point ω) r i k (F.pointer i.2 k (d ω i.1)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun τ _ => (congrFun (describes ω τ) _).symm
  simp only [same] at random
  let G : LearningDnf.LookupGenerator (Fin (2 ^ L₀)) (Fin J × Fin ν) (Fin K) (V g) L :=
    ⟨.of labels.Ω, fun ω i k => F.pointer i.2 k (d ω i.1), fun ω => tables (labels.point ω), random⟩
  have : Nonempty (Fin K) := ⟨⟨0, factors⟩⟩
  refine G.resize ?_ ?_ le_rfl ?_ le_rfl <;> simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  · exact Nat.pow_le_pow_right two_pos outputs
  · exact (Nat.mul_le_mul_left J universal.few).trans products
  · exact Nat.pow_le_pow_right two_pos pointers

end CircuitMinimization
