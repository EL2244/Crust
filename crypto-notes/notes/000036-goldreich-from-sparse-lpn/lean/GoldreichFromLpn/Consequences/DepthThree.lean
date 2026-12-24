import GoldreichFromLpn.Definitions
import Shared.Complexity.Bits.Binary
import Shared.Complexity.Boolean.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# The generator as a circuit of depth 3

Let the key have `2 ^ l` bits, and read the first `K l` bits of a string as a tuple of `K` positions. For a fixed key,
the function from strings to the labels of their tuples is an OR of ANDs of clauses.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset Function

/-- A circuit from a layered graph. The gate `v` is the OR or the AND of the wires in `args v`. -/
theorem exists_andOr_circuit {ι V : Type} [Fintype V] {d : ℕ} (args : V → List (ι ⊕ V)) (isOr : V → Bool)
    (top : V) (level : V → Fin d) (below : ∀ v u, .inr u ∈ args v → level u < level v) (value : (ι → Bool) → V → Bool)
    (eq : ∀ x v, value x v ↔
      if isOr v then ∃ p ∈ args v, p.elim x (value x) = true else ∀ p ∈ args v, p.elim x (value x) = true) :
    ∃ C : Circuit ι Unit, C.Over (fun g => ∃ k, g = .and k ∨ g = .or k) ∧ C.DepthAtMost d ∧ C.size = Fintype.card V ∧
      C.wires = ∑ v, (args v).length ∧ ∀ x, C.eval x () = value x top := by
  obtain ⟨C, e, size, gates, wires, depth, eval⟩ := Circuit.exists_of_graph
    (fun v => ⟨(args v).length, if isOr v then (Gate.or _).fn else (Gate.and _).fn⟩)
    (fun v i => ((args v).get i).map id .inr) (fun _ : Unit => .inr (.inr top)) (fun v => level v)
    (fun v (i : Fin (args v).length) u => by
      have mem := (args v).get_mem i
      generalize (args v).get i = p at mem ⊢
      rcases p with _ | u' <;> rintro ⟨⟩
      exact below v u mem)
    value fun x v => by
      have read (p : ι ⊕ V) : (p.map id .inr).elim x (Sum.elim id (value x)) = p.elim x (value x) := by cases p <;> rfl
      rw [Bool.eq_iff_iff, eq]
      simp only [read]
      cases isOr v
      exacts [List.forall_mem_iff_get.trans decide_eq_true_iff.symm,
        List.exists_mem_iff_get.trans decide_eq_true_iff.symm]
  refine ⟨C, fun j => ⟨(args (e j)).length, ?_⟩, depth d fun v => (level v).2, size, wires, fun x => by rw [eval]; rfl⟩
  rw [gates]
  cases isOr (e j)
  exacts [.inl rfl, .inr rfl]

/-- An OR of ANDs of clauses. The term `a` has the clauses in `clauses a`, and the clause `b` is the OR of the inputs
`literal b j`. -/
theorem exists_or_and_or {ι A B J : Type} [Fintype A] [Fintype B] [Fintype J] (clauses : A → Finset B)
    (literal : B → J → ι) : ∃ C : Circuit ι Unit, C.Over (fun g => ∃ k, g = .and k ∨ g = .or k) ∧ C.DepthAtMost 3 ∧
      C.size = 1 + (Fintype.card A + Fintype.card B) ∧
      C.wires ≤ Fintype.card A + (Fintype.card A * Fintype.card B + Fintype.card B * Fintype.card J) ∧
      ∀ x, C.eval x () ↔ ∃ a, ∀ b ∈ clauses a, ∃ j, x (literal b j) := by
  classical
  let Clause (x : ι → Bool) (b : B) := ∃ j, x (literal b j) = true
  let Term (x : ι → Bool) (a : A) := ∀ b ∈ clauses a, Clause x b
  obtain ⟨C, gates, depth, size, wires, eval⟩ := exists_andOr_circuit (ι := ι) (V := Unit ⊕ A ⊕ B) (d := 3)
    (args := Sum.elim (fun _ => univ.toList.map fun a => .inr (.inr (.inl a))) <|
      Sum.elim (fun a => (clauses a).toList.map fun b => .inr (.inr (.inr b)))
        fun b => univ.toList.map fun j => .inl (literal b j))
    (isOr := Sum.elim (fun _ => true) (Sum.elim (fun _ => false) fun _ => true)) (top := .inl ())
    (level := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) fun _ => 0)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp)
    (fun x => Sum.elim (fun _ => ∃ a, Term x a) (Sum.elim (Term x ·) (Clause x ·)))
    (by rintro x (_ | _ | _) <;> simp [Term, Clause])
  refine ⟨C, gates, depth, by simp [size], ?_, fun x => (eval x).symm ▸ decide_eq_true_iff⟩
  simpa [wires, Fintype.sum_sum_type] using sum_le_card_nsmul univ _ _ fun a _ => card_le_univ (clauses a)

variable {K l n : ℕ}

/-- The variable that holds the `b`-th binary digit of the `j`-th position. -/
def digitAt (fits : K * l ≤ n) (j : Fin K) (b : Fin l) : Fin n := (finProdFinEquiv (j, b)).castLE fits

/-- The tuple with which a string begins. -/
def tupleOf (fits : K * l ≤ n) (z : Str n) (j : Fin K) : Fin (2 ^ l) := ⟨num fun b => z (digitAt fits j b), num_lt _⟩

theorem tupleOf_eq_iff (fits : K * l ≤ n) {z : Str n} {j : Fin K} {i : Fin (2 ^ l)} :
    tupleOf fits z j = i ↔ ∀ b, z (digitAt fits j b) = bin l i b := by
  rw [← funext_iff, ← num_injective.eq_iff, num_bin i.2, Fin.ext_iff]
  rfl

/-- The paper's `F_x`: the label of the string's tuple, or 0 if this tuple has a repeated entry. -/
def target (fits : K * l ≤ n) (P : Str K → F2) (x : Str (2 ^ l)) (z : Str n) : F2 :=
  if Injective (tupleOf fits z) then P fun j => x (tupleOf fits z j) else 0

/-- There is a term for each `y` with `P y = 1`. Its clauses forbid that two entries are both `i`, and that the entry
`j` is an `i` with `x i ≠ y j`. -/
theorem target_eq_one_iff (fits : K * l ≤ n) (P : Str K → F2) (x : Str (2 ^ l)) (z : Str n) : target fits P x z = 1 ↔
    ∃ y, P y = 1 ∧ ∀ i j j', j ≠ j' ∨ x i ≠ y j → tupleOf fits z j ≠ i ∨ tupleOf fits z j' ≠ i := by
  rw [target]
  generalize tupleOf fits z = a
  constructor
  · intro h
    split_ifs at h with injective
    · exact ⟨_, h, fun i j j' forbidden => by have := @injective j j'; grind⟩
    · exact absurd h zero_ne_one
  · rintro ⟨y, accepts, clauses⟩
    have injective : Injective a := fun j j' same => by_contra fun ne => by
      simpa [same] using clauses (a j) j j' (.inl ne)
    have bits : (fun j => x (a j)) = y := funext fun j => by simpa using clauses (a j) j j
    rwa [ite_eq_left injective, bits]

/-- **The circuit is small.** It has `O(n)` gates and `O(n log n)` wires. -/
theorem target_mem_depthThree (P : Str K → F2) :
    ∀ᶠ n in atTop, ∀ l, 2 ^ l ≤ n → ∀ (fits : K * l ≤ n) (x : Str (2 ^ l)), target fits P x ∈ depthThree n := by
  classical
  have small (a b : ℕ) :
      ∀ᶠ n : ℕ in atTop, 1 + (a + n * b) ≤ n ^ 2 ∧ a + (a * (n * b) + n * b * (2 * Nat.log 2 n)) ≤ n ^ 2 := by
    growth
  filter_upwards [small (Fintype.card {y // P y = 1}) (K * K)] with n small l short fits x
  have digits := Nat.le_log_of_pow_le one_lt_two short
  obtain ⟨C, gates, depth, size, wires, eval⟩ := exists_or_and_or (A := {y // P y = 1})
    (B := Fin (2 ^ l) × Fin K × Fin K) (J := Bool × Fin l) (fun y => {c | c.2.1 ≠ c.2.2 ∨ x c.1 ≠ y.1 c.2.1})
    fun c p => (digitAt fits (if p.1 then c.2.2 else c.2.1) p.2, bin l c.1 p.2 + 1)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at size wires
  refine ⟨C, gates, depth, size.trans_le (le_trans (by gcongr) small.1), wires.trans (le_trans (by gcongr) small.2),
    fun z => ?_⟩
  have differ : ∀ a b : F2, a = b + 1 ↔ ¬a = b := by decide
  simp [eval, target_eq_one_iff, tupleOf_eq_iff, differ]

end GoldreichFromLpn
