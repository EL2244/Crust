import Shared.ProofSystems.CNF
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Local rules as clauses

A table has `N` rows, each from a fixed finite set. A rule that relates three rows is a constant number of clauses in the bits
of these rows: one clause for each pattern that it forbids.
-/

noncomputable section

namespace SizeDepth.Reduction

open Complexity ProofSystems

variable {R I : Type} {e : List Bool → Tree} {N : List Bool → ℕ} {P : List Bool → (ℕ → R) → Prop}

/-- The numbers of three rows. -/
abbrev Triple : Type := Binary ℕ × Binary ℕ × Binary ℕ

/-- The property `P x t` of an input `x` and a table `t` with `N x` rows is a conjunction of local rules. For each `k < M x`, a
rule asks for a fixed relation between the bit `k` of the input and each of `L x` triples of rows. The list of these triples
is found in polynomial time from `k` and some short data `e x`. -/
inductive IsLocal (e : List Bool → Tree) (N : List Bool → ℕ) : (List Bool → (ℕ → R) → Prop) → Prop
  | rule {P : List Bool → (ℕ → R) → Prop} (rel : Option Bool → R → R → R → Prop) (L M : List Bool → ℕ)
      (rows : List Bool → (i k : ℕ) → Triple)
      (iff : ∀ x t, P x t ↔
        ∀ i < L x, ∀ k < M x, rel x[k]? (t (rows x i k).1.val) (t (rows x i k).2.1.val) (t (rows x i k).2.2.val))
      (inside : ∀ x, ∀ i < L x, ∀ k < M x,
        k < N x ∧ (rows x i k).1.val < N x ∧ (rows x i k).2.1.val < N x ∧ (rows x i k).2.2.val < N x)
      (quick : PTime (ext e fun _ => Binary ℕ) fun p =>
        if p.2.val < M p.1 then (List.range (L p.1)).map fun i => rows p.1 i p.2.val else []) : IsLocal e N P
  | and {P Q : List Bool → (ℕ → R) → Prop} : IsLocal e N P → IsLocal e N Q → IsLocal e N fun x t => P x t ∧ Q x t

theorem IsLocal.congr (h : IsLocal e N P) {x : List Bool} {t t' : ℕ → R} (same : ∀ j < N x, t j = t' j) : P x t ↔ P x t' := by
  induction h with
  | rule rel L M rows iff inside =>
    rw [iff, iff]
    refine forall₂_congr fun i hi => forall₂_congr fun k hk => ?_
    obtain ⟨-, first, second, third⟩ := inside x i hi k hk
    rw [same _ first, same _ second, same _ third]
  | and _ _ ih ih' => exact and_congr ih ih'

variable [Finite I]

/-- The Boolean variable for the bit `b` of the row `j`. -/
def variableOf (j : ℕ) (b : I) : Binary ℕ := ⟨Nat.card I * j + (Finite.equivFin I b).val⟩

@[simp] theorem variableOf_inj {j j' : ℕ} {b b' : I} : variableOf j b = variableOf j' b' ↔ j = j' ∧ b = b' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have eq := Binary.mk.inj h
  have row (j) (b : I) : (Nat.card I * j + (Finite.equivFin I b).val) / Nat.card I = j := by
    rw [Nat.mul_add_div (Finite.equivFin I b).pos, Nat.div_eq_of_lt (Finite.equivFin I b).2, Nat.add_zero]
  obtain rfl : j = j' := by rw [← row j b, eq, row]
  exact ⟨rfl, (Finite.equivFin I).injective (Fin.ext (Nat.add_left_cancel eq))⟩

variable [Coded I]

/-- The clause that says that the bits of the row `j` are not `u`. -/
def differs (j : ℕ) (u : I → Bool) : Clause (Binary ℕ) := (allOf I).map fun b => (variableOf j b, !u b)

theorem holds_differs {j : ℕ} {u : I → Bool} {a : Binary ℕ → Bool} :
    (differs j u).Holds a ↔ u ≠ fun b => a (variableOf j b) := by
  rw [Function.ne_iff]
  constructor
  · rintro ⟨l, mem, holds⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 mem
    exact ⟨b, (Bool.eq_not.1 holds).symm⟩
  · exact fun ⟨b, ne⟩ => ⟨_, List.mem_map_of_mem (mem_allOf b), Bool.eq_not.2 ne.symm⟩

theorem ptime_differs {α : Type} {e : α → Tree} {j : α → ℕ} {u : α → I → Bool} (hj : BTime e j) (hu : PTime e u) :
    PTime e fun a => differs (j a) (u a) := by
  have (index : I → ℕ) : PTime e fun a => (allOf I).map fun b => (Binary.mk (Nat.card I * j a + index b), !u a b) := by
    polytime
  exact this fun b => (Finite.equivFin I b).val

/-- The clauses that forbid some patterns on a triple of rows. -/
def forbid (patterns : List ((I → Bool) × (I → Bool) × (I → Bool))) (rows : Triple) : CNF (Binary ℕ) :=
  patterns.map fun u => differs rows.1.val u.1 ++ differs rows.2.1.val u.2.1 ++ differs rows.2.2.val u.2.2

theorem holds_forbid {patterns : List ((I → Bool) × (I → Bool) × (I → Bool))} {rows : Triple} {a : Binary ℕ → Bool} :
    (forbid patterns rows).Holds a ↔ (fun b => a (variableOf rows.1.val b), fun b => a (variableOf rows.2.1.val b),
      fun b => a (variableOf rows.2.2.val b)) ∉ patterns := by
  have append (C D : Clause (Binary ℕ)) : (C ++ D).Holds a ↔ C.Holds a ∨ D.Holds a := by
    simp only [Clause.Holds, List.mem_append, or_and_right, exists_or]
  simp only [CNF.Holds, forbid, List.forall_mem_map, append, holds_differs, ← List.forall_mem_ne']
  simp only [ne_eq, Prod.ext_iff, not_and_or, or_assoc]

/-- Local rules are written as clauses, in `N` pieces that are each found in polynomial time. The function `row` says how a
row is read from its bits. -/
theorem IsLocal.exists_clauses (h : IsLocal e N P) (row : (I → Bool) → R) :
    ∃ piece : List Bool → ℕ → Option Bool → CNF (Binary ℕ),
      (PTime (ext (ext e fun _ => Binary ℕ) fun _ => Option Bool) fun p => piece p.1.1 p.1.2.val p.2) ∧
      (∀ x k s, ∀ C ∈ piece x k s, ∀ l ∈ C, ∃ j < N x, ∃ b : I, variableOf j b = l.1) ∧
      ∀ x a, (∀ k < N x, (piece x k x[k]?).Holds a) ↔ P x fun j => row fun b => a (variableOf j b) := by
  classical
  induction h with
  | and _ _ ih ih' =>
    obtain ⟨piece, quick, closed, holds⟩ := ih
    obtain ⟨piece', quick', closed', holds'⟩ := ih'
    refine ⟨fun x k s => piece x k s ++ piece' x k s, quick.append quick',
      fun x k s => List.forall_mem_append.2 ⟨closed x k s, closed' x k s⟩, fun x a => ?_⟩
    simp only [← holds, ← holds', CNF.Holds, List.forall_mem_append, forall_and]
  | rule rel L M rows iff inside quick =>
    obtain ⟨bad, mem_bad⟩ : ∃ bad : Option Bool → List ((I → Bool) × (I → Bool) × (I → Bool)),
        ∀ s u, u ∈ bad s ↔ ¬rel s (row u.1) (row u.2.1) (row u.2.2) :=
      ⟨fun s => (allOf _).filter fun u => ¬rel s (row u.1) (row u.2.1) (row u.2.2), by simp⟩
    obtain ⟨triples, listed, all⟩ : ∃ triples : List Bool → ℕ → List Triple,
        (PTime (ext e fun _ => Binary ℕ) fun p => triples p.1 p.2.val) ∧
        ∀ x k (p : Triple → Prop), (∀ w ∈ triples x k, p w) ↔ k < M x → ∀ i < L x, p (rows x i k) :=
      ⟨fun x k => if k < M x then (List.range (L x)).map (rows x · k) else [], quick, fun x k p => by
        by_cases h : k < M x <;> simp [h, -Prod.forall]⟩
    refine ⟨fun x k s => (triples x k).flatMap fun w => forbid (bad s) w, by polytime [ptime_differs],
      fun x k s => ?_, fun x a => ?_⟩
    · simp only [List.forall_mem_flatMap, all, forbid, differs, List.forall_mem_map, List.forall_mem_append]
      intro hk i hi _ _
      obtain ⟨-, first, second, third⟩ := inside x i hi k hk
      exact ⟨⟨fun b _ => ⟨_, first, b, rfl⟩, fun b _ => ⟨_, second, b, rfl⟩⟩, fun b _ => ⟨_, third, b, rfl⟩⟩
    · have flat (l : List Triple) (f : Triple → CNF (Binary ℕ)) : CNF.Holds (l.flatMap f) a ↔ ∀ w ∈ l, (f w).Holds a :=
        List.forall_mem_flatMap
      simp only [iff, flat, all, holds_forbid, mem_bad, not_not]
      exact ⟨fun h i hi k hk => h k (inside x i hi k hk).1 hk i hi, fun h k _ hk i hi => h i hi k hk⟩

end SizeDepth.Reduction
