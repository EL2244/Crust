import CircuitBounds.Switching.Queries
import CircuitBounds.Switching.Tests
import Shared.ProofSystems.Bazzi.Theorem
/-!
# Bounded independence fools the tests (Section 12.3)

The record of a cell may depend on the strings of many earlier gates, so a test is not a small CNF in all the strings. But
it is one in the strings of a single gate, and Bazzi's theorem applies. So the uniform records are replaced by the real ones
for one gate at a time, in the order of the circuit.
-/
noncomputable section
namespace CircuitBounds.Switching
open Finset Complexity ProofSystems
variable {A G B I Bit Pos Tag Key : Type} {k Q q s D : ℕ}

/-- If `q` queries give the record of any cell, a test is a CNF in the bits that are queried. -/
theorem IsTest.exists_cnf {T : Table B Pos Tag → Prop} (test : IsTest k Q T) {table : (I → Bool) → Table B Pos Tag}
    (readable : ∀ v, HasDecisionTree (fun r => (table r).record v) q) :
    ∃ Φ : CNF I, Φ.length ≤ Q * 2 ^ (k * q) ∧ ∀ r, Φ.Holds r ↔ T (table r) := by
  induction test with
  | always => exact ⟨[], Nat.zero_le _, by simp [CNF.Holds]⟩
  | @and Q T P S _ few depends ih =>
    obtain ⟨Φ, short, right⟩ := ih
    obtain ⟨Φ', short', right'⟩ := cnf_of_queries (P := fun r => P (table r)) <|
      (queries_each readable S fun _ _ => depends _ _).mono (Nat.mul_le_mul_right q few)
    refine ⟨Φ ++ Φ', by rw [List.length_append, Nat.succ_mul]; omega, fun r => ?_⟩
    exact List.forall_mem_append.trans (and_congr (right r) (right' r))

/-- The table with other records for the gate `g`. -/
def Table.replace [DecidableEq G] (z : Table (A × G) Pos Tag) (g : G) (new : A → Block Pos Tag) : Table (A × G) Pos Tag :=
  fun b => if b.2 = g then new b.1 else z b

variable [Finite A] [Finite Bit] [Finite Pos] [Nonempty Pos] [Finite Tag] [Nonempty Tag] [Finite Key] [Nonempty Key]
  {string : Key → A × Bit → Bool} {T : Table (A × G) Pos Tag → Prop}

/-- With all other records fixed, those of one gate fool the test. -/
theorem IsTest.one_gate [DecidableEq G] (test : IsTest k Q T) (independent : (law string).KWiseUniform D) (pos : 1 ≤ s)
    (enough : 441 * s ^ 2 ≤ D) (small : Q * 2 ^ (k * q) ≤ 2 ^ s) (z : Table (A × G) Pos Tag) (g : G)
    {φ : A → (Bit → Bool) → Block Pos Tag} (uniform : ∀ α, law (φ α) = unif (Block Pos Tag))
    (readable : ∀ α σ, HasDecisionTree (fun r => (φ α r).cell σ) q) :
    ((unif Key).pr fun key => T (z.replace g fun α => φ α fun j => string key (α, j))) ≤
      ((unif (A → Block Pos Tag)).pr fun new => T (z.replace g new)) + 1 / 2 ^ s := by
  let blocks (r : A × Bit → Bool) (α : A) := φ α fun j => r (α, j)
  obtain ⟨Φ, short, right⟩ := test.exists_cnf (table := fun r => z.replace g (blocks r)) (q := q) fun ⟨⟨α, g'⟩, σ⟩ => by
    by_cases here : g' = g <;> simp only [Table.record, Table.replace, here, ite_true, ite_false]
    exacts [queries_rename (readable α σ) (α, ·), Complexity.HasDecisionTree.const _]
  have ideal : law blocks = unif (A → Block Pos Tag) :=
    calc _ = law fun (r : A → Bit → Bool) α => φ α (r α) := law_equiv (Equiv.curry A Bit Bool) fun r α => φ α (r α)
      _ = _ := by rw [law_pi_eq_pi, funext uniform, unif_fun A]
  have fooled := (abs_le.1 (bazzi_two_pow independent pos enough (short.trans small))).2
  rw [Law.pr_congr _ right, Law.pr_congr _ right, pr_unif_comp ideal fun new => T (z.replace g new)] at fooled
  exact sub_le_iff_le_add'.1 fooled

/-- The second half of **Lemma 12.4**: the real records fool the tests. -/
theorem FreshRecords.fools [Fintype G] [LinearOrder G] {records : (G → A × Bit → Bool) → Table (A × G) Pos Tag}
    (fresh : FreshRecords records q) (independent : (law string).KWiseUniform D) (pos : 1 ≤ s) (enough : 441 * s ^ 2 ≤ D)
    (small : Q * 2 ^ (k * q) ≤ 2 ^ s) :
    Fools (law fun κ : G → Key => records fun g => string (κ g)) (unif _) k Q (Fintype.card G / 2 ^ s) := by
  intro j short T test
  -- The gates in S have their real records, and the others have uniform ones.
  let mixed (S : Finset G) (κ : G → Key) (u : G → A → Block Pos Tag) : Table (A × G) Pos Tag :=
    fun b => if b.2 ∈ S then records (fun g => string (κ g)) b else u b.2 b.1
  let accepts (S) := (unif (G → Key)).ex fun κ => (unif (G → A → Block Pos Tag)).pr fun u => T (mixed S κ u)
  have step (g S) (earlier : ∀ g' ∈ S, g' < g) : accepts (insert g S) ≤ accepts S + 1 / 2 ^ s := by
    classical
    choose φ record uniform readable using fun κ : G → Key => fresh fun g => string (κ g)
    have unchanged (κ : G → Key) (key) {g₁} (le : g₁ ≤ g) (g') (lt : g' < g₁) :
        string (Function.update κ g key g') = string (κ g') := by rw [Function.update_of_ne (lt.trans_le le).ne]
    have real (κ u key) : mixed (insert g S) (Function.update κ g key) u =
        (mixed S κ u).replace g fun α => φ κ α g fun j => string key (α, j) := by
      funext ⟨α, g'⟩
      by_cases here : g' = g
      · simp [mixed, Table.replace, here, record κ α g _ (unchanged κ key le_rfl)]
      by_cases before : g' ∈ S
      · simp [mixed, Table.replace, here, before, record κ α g' _ (unchanged κ key (earlier g' before).le),
          record κ α g' _ fun _ _ => rfl]
      · simp [mixed, Table.replace, here, before]
    have ideal (κ u new) : mixed S κ (Function.update u g new) = (mixed S κ u).replace g new := by
      have : g ∉ S := fun mem => lt_irrefl g (earlier g mem)
      funext ⟨α, g'⟩
      by_cases here : g' = g <;> simp [mixed, Table.replace, here, this]
    calc accepts (insert g S)
        = (unif (G → Key)).ex fun κ => (unif (G → A → Block Pos Tag)).ex fun u =>
            (unif Key).pr fun key => T ((mixed S κ u).replace g fun α => φ κ α g fun j => string key (α, j)) := by
          simp only [accepts, Law.pr_eq, ← real]
          rw [unif_fun G Key, Law.ex_pi_update _ g]
          exact Law.ex_congr _ fun κ => Law.ex_comm ..
      _ ≤ (unif (G → Key)).ex fun κ => (unif (G → A → Block Pos Tag)).ex fun u =>
            ((unif (A → Block Pos Tag)).pr fun new => T ((mixed S κ u).replace g new)) + 1 / 2 ^ s :=
          Law.ex_mono _ fun κ => Law.ex_mono _ fun u => test.one_gate independent pos enough
            ((Nat.mul_le_mul_right _ short).trans small) _ g (uniform κ · g) (readable κ · g)
      _ = accepts S + 1 / 2 ^ s := by
          simp only [Law.ex_add, Law.ex_const, ← ideal, accepts, unif_fun G (A → Block Pos Tag)]
          exact congrArg (· + _) (Law.ex_congr _ fun κ => (Law.pr_pi_update _ g fun u => T (mixed S κ u)).symm)
  have all (S) : accepts S ≤ accepts ∅ + #S / 2 ^ s := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert g S earlier ih =>
      rw [card_insert_of_notMem fun mem => lt_irrefl g (earlier g mem), Nat.cast_succ, add_div]
      linarith [step g S earlier]
  have first : accepts ∅ = (unif _).pr T := by
    simp only [accepts, mixed, notMem_empty, ite_false, Law.ex_const]
    exact pr_unif_equiv ⟨fun u b => u b.2 b.1, fun z g α => z (α, g), fun _ => rfl, fun _ => rfl⟩ T
  have last : accepts univ = (law fun κ : G → Key => records fun g => string (κ g)).pr T := by
    simp only [accepts, mixed, mem_univ, ite_true]
    simp only [Law.pr, Law.ex_const, ex_law]
  simpa only [first, last, card_univ] using all univ

end CircuitBounds.Switching
