import EKEX.Quantum.Rules
import EKEX.Cost

/-! # Listing nearly all of a set

We repeat one search, which finds something new as long as more than `r` elements are missing. The paper goes on to the last
element, with searches of growing length; we can stop early because the rest of the solver needs only part of the list. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset Complexity
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {G : GateSet} {k r : ℕ} {Z : Finset (I → ZMod p)} {z : I → ZMod p}

/-- Neither `z` nor `-z` is on the list. -/
def New (list : Fin k → I → ZMod p) (z : I → ZMod p) : Prop := ∀ t, z ≠ list t ∧ z ≠ -list t

open Classical in
def missing (Z : Finset (I → ZMod p)) (list : Fin k → I → ZMod p) : Finset (I → ZMod p) := Z.filter (New list)

omit [Coordinates I] in
theorem mem_missing {list : Fin k → I → ZMod p} : z ∈ missing Z list ↔ z ∈ Z ∧ New list z := by simp [missing]

/-- The set consists of pairs of opposite vectors. -/
def InPairs (Z : Finset (I → ZMod p)) : Prop := ∀ z ∈ Z, -z ∈ Z ∧ -z ≠ z

theorem missing_cons (z : I → ZMod p) (list : Fin k → I → ZMod p) :
    missing Z (Matrix.vecCons z list) = ((missing Z list).erase z).erase (-z) := by
  ext y; simp only [mem_missing, mem_erase, New, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨c, b, a, d⟩, fun ⟨c, b, a, d⟩ => ⟨a, ⟨b, c⟩, d⟩⟩

/-- A potential that every success divides by four. -/
def debt (r n : ℕ) : ℝ := if r < n then 2 ^ n else 0

theorem debt_le (r n : ℕ) : debt r n ≤ 2 ^ n := by unfold debt; split; exacts [le_rfl, by positivity]

theorem ex_debt_le (pairs : InPairs Z) {list : Fin k → I → ZMod p} {μ : Law (I → ZMod p)}
    (finds : r < #(missing Z list) → 0.951 ≤ μ.pr (· ∈ missing Z list)) :
    (μ.ex fun z => debt r #(missing Z (Matrix.vecCons z list))) ≤ 0.287 * debt r #(missing Z list) := by
  have fewer (z) : #(missing Z (Matrix.vecCons z list)) ≤ #(missing Z list) := by
    rw [missing_cons]; exact card_erase_le.trans card_erase_le
  by_cases many : r < #(missing Z list)
  case neg => exact μ.ex_le_const fun z => by rw [debt, debt, ite_eq_right many, ite_eq_right (by have := fewer z; omega), mul_zero]
  refine (μ.ex_mono (ψ := fun z => if z ∈ missing Z list then 2 ^ #(missing Z list) / 4 else 2 ^ #(missing Z list))
    fun z => (debt_le ..).trans ?_).trans ?_
  · split
    case isFalse => exact pow_le_pow_right₀ one_le_two (fewer z)
    next m =>
    obtain ⟨inside, new⟩ := mem_missing.1 m
    rw [missing_cons, ← card_erase_add_one m, ← card_erase_add_one (mem_erase.2 ⟨(pairs z inside).2, mem_missing.2
      ⟨(pairs z inside).1, fun t => ⟨fun e => (new t).2 (neg_eq_iff_eq_neg.1 e), fun e => (new t).1 (neg_inj.1 e)⟩⟩⟩)]
    exact le_of_eq (by ring)
  · rw [Law.ex_ite, debt, ite_eq_left many]
    have : (0 : ℝ) ≤ 2 ^ #(missing Z list) := by positivity
    linarith [mul_le_mul_of_nonneg_right (finds many) this]

/-- **Repeating a search.** -/
theorem exists_lister {R : ℝ} (size : Fintype.card I ≤ 2 ^ 14) (Z : Code p I → Finset (I → ZMod p)) (Good : LongHash → Code p I → Prop)
    (pairs : ∀ X, InPairs (Z X))
    (search : ∀ k ≤ 1000, ∃ K : LongHash → Code p I × (Fin k → I → ZMod p) → Law (I → ZMod p), Quantum G K R ∧
      ∀ H X list, Good H X → r < #(missing (Z X) list) → 0.951 ≤ (K H (X, list)).pr (· ∈ missing (Z X) list)) (few : k ≤ 1000) :
    ∃ K : LongHash → Code p I → Law (Fin k → I → ZMod p), Quantum G K (k * (R + 2 ^ 114) + 2 ^ 114) ∧
      ∀ H X, Good H X → ((K H X).pr fun list => r < #(missing (Z X) list)) ≤ 0.287 ^ k * 2 ^ #(Z X) / 2 ^ (r + 1) := by
  obtain ⟨K, cost, owes⟩ : ∃ K : LongHash → Code p I → Law (Fin k → I → ZMod p), Quantum G K (k * (R + 2 ^ 114) + 2 ^ 114) ∧
      ∀ H X, Good H X → ((K H X).ex fun list => debt r #(missing (Z X) list)) ≤ 0.287 ^ k * 2 ^ #(Z X) := by
    induction k with
    | zero =>
      refine ⟨_, (((Samples.pure (Circuit.const (α := Code p I) (0 : Fin 0 → I → ZMod p))).mono (Nat.zero_le (2 ^ 100))).quantum
        (by clear search; circuit)).mono (by norm_num), fun H X _ => (debt_le ..).trans ?_⟩
      rw [pow_zero, one_mul]; exact pow_le_pow_right₀ one_le_two (card_le_card fun _ m => (mem_missing.1 m).1)
    | succ k ih =>
      have fewer : k ≤ 1000 := by omega
      obtain ⟨K, cost, owes⟩ := ih fewer
      obtain ⟨K', cost', finds⟩ := search k fewer
      clear search ih
      refine ⟨_, (cost.bind (cost'.call (s := 2 ^ 100) (before := fun x => x) (after := fun x => Matrix.vecCons x.2 x.1.2)
        (by circuit) (by circuit) (by circuit))).mono (by push_cast; linarith), fun H X good => ?_⟩
      refine (Law.ex_mono (K H X) fun list => ex_debt_le (pairs X) (finds H X list good)).trans ?_
      rw [Law.ex_const_mul, pow_succ]; linarith [owes H X good]
  refine ⟨K, cost, fun H X good => ?_⟩
  refine ((Law.pr_mono _ fun list many => ?_).trans (Law.pr_ge_le _ (φ := fun list => debt r #(missing (Z X) list))
    (fun _ => by unfold debt; split <;> positivity) (by positivity))).trans (div_le_div_of_nonneg_right (owes H X good) (by positivity))
  rw [debt, ite_eq_left many]; exact pow_le_pow_right₀ one_le_two many

end EKEX.Ends
