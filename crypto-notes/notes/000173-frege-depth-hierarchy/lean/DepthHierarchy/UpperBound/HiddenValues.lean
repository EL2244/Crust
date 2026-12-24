import DepthHierarchy.UpperBound.ShortArguments
import DepthHierarchy.Formulas.Lift
/-!
# A wide term reads the value (Lemma 13.1)

A term of `q + 1` literals can say that a row is uncolored and holds a given value. Short arguments with such terms pass facts about
the uncolored rows along the chains, and conclude that each variable has exactly one hidden value, and that these values
satisfy `τ`. A number such as the 14 in `Short S H Γ (e + 14)` adds up the steps of the argument, and all that matters is that it is
constant.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK Lift
variable {τ : ThreeCNF} {q K e : ℕ} {S : System (Var τ q K)} {H : Set (Line (Var τ q K))} {Γ : Line (Var τ q K)}

/-- The `q` literals which say that row `r` of the table `X` is uncolored. -/
def uncolored (X : Table τ q) (r : Fin K) : List (Literal (Var τ q K)) := (List.finRange q).map fun w => (.color X r w, false)

@[simp] theorem length_uncolored (X : Table τ q) (r : Fin K) : (uncolored X r).length = q := by simp [uncolored]

/-- For some row `r`, all the literals `t r` are true. -/
def someRow {V : Type} (t : Fin K → List (Literal V)) : Line V := (List.finRange K).map fun r => term (t r)

/-- The line `P(ℓ)`: the literal `ℓ` of `τ` is true in some uncolored row of the table of its variable. -/
def hidden (q K : ℕ) (ℓ : Literal τ.Var) : Line (Var τ q K) := someRow fun r => (.value ℓ.1 r, ℓ.2) :: uncolored (.ofVar ℓ.1) r

/-- The system has the clauses of the lift, and terms of `q + 1` literals. -/
structure WideTerms (S : System (Var τ q K)) : Prop where
  clause : ∀ c, Lift.lit c ∈ S.clauses
  allowed : ∀ t, t.length ≤ q + 1 → S.Allowed (term t)
  shares : 0 < q
  rows : 2 * q < K
  breadth : K < S.breadth

/-- Two different rows of `X` are not both uncolored. -/
def AtMostOne (S : System (Var τ q K)) (X : Table τ q) (e : ℕ) : Prop :=
  ∀ H Γ (r r' : Fin K), r ≠ r' → Short S H (bar (uncolored X r ++ uncolored X r') ++ Γ) e

/-- If the variable `p` is true, clauses copy the literals `t` to the literals `t'`. -/
def Copies (S : System (Var τ q K)) (p : Var τ q K) (t t' : List (Literal (Var τ q K))) : Prop :=
  ∀ l' ∈ t', ∃ l ∈ t, ![(p, false), negate l, l'] ∈ S.clauses

theorem table_zero (ch : Chain τ) : ch.table (0 : Fin (q + 1)) = ch.source := by simp [Chain.table]

theorem negate_holds (c : τ.Clause) (j) (i : Fin (q + 1)) (r : Fin K) (b) : negate (holds c j i r b) = holds c j i r (!b) := by
  induction i using Fin.cases with
  | zero => cases b <;> simp [holds]
  | succ i => simp [holds]

namespace WideTerms
variable (hS : WideTerms S) {t : Fin K → List (Literal (Var τ q K))}
include hS

theorem table_last (ch : Chain τ) : ch.table (Fin.last q) = ch.target := by simp [Chain.table, hS.shares.ne']

theorem le_breadth {n : ℕ} (h : n ≤ 2 * q + 1) : n ≤ S.breadth := h.trans (le_trans hS.rows hS.breadth.le)

theorem fits (wide : ∀ r, (t r).length ≤ q + 1) : Fits S (someRow t) :=
  ⟨by simpa [someRow] using hS.breadth.le, List.forall_mem_map.2 fun r _ => hS.allowed _ (wide r)⟩

/-- To use "some row", consider each row in turn. -/
theorem rowCases (wide : ∀ r, (t r).length ≤ q + 1) (h : Short S H (someRow t ++ Γ) e)
    (each : ∀ r, Short S H (bar (t r) ++ Γ) e) : Short S H Γ (e + 3) :=
  .cutAll (hS.fits wide) h.succ <| List.forall_mem_map.2 fun r _ =>
    .orRule (Θ := bar (t r)) (by simp [neg_term]) (fun _ => id) (.literals (hS.le_breadth (by have := wide r; omega)) negate)
      ((each r).weaken fun φ => by simp only [List.mem_append, List.mem_cons]; tauto)

/-- To prove "some row", name the row. -/
theorem thisRow (wide : ∀ r, (t r).length ≤ q + 1) (goal : someRow t ⊆ Γ) (r : Fin K)
    (each : ∀ l ∈ t r, Short S H (.lit l :: Γ) e) : Short S H Γ (e + 1) :=
  .andRule (goal (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)) (.literals (hS.le_breadth (by have := wide r; omega)) id)
    (List.forall_mem_map.2 each)

/-- Every row has a partner. -/
theorem partnerCases (ch i forward r) (each : ∀ s, Short S H (.lit (partner ch i forward r s, false) :: Γ) e) :
    Short S H Γ (e + 6) :=
  .splitCases hS.breadth (fun piece => hS.clause (.somePartner ch i forward r piece)) each

/-! ## At most one row is uncolored -/

theorem atMostOne_root : AtMostOne S .root e := by
  have colored : ∀ {H Γ} (r : Fin K), r.val ≠ 0 → bar (uncolored .root r) ⊆ Γ → Short S H Γ e := fun r hr sub =>
    .clause (hS.clause (.root r ⟨r % q, Nat.mod_lt _ hS.shares⟩)) fun _ => sub (by simp [Lift.lit, uncolored, hr])
  intro H Γ r r' ne
  obtain hr | hr : r.val ≠ 0 ∨ r'.val ≠ 0 := by omega
  · exact colored r hr (by simp [bar])
  · exact colored r' hr (by simp [bar])

/-- Two uncolored rows would have two uncolored partners in the table before. -/
theorem atMostOne_target (ch : Chain τ) (h : AtMostOne S ch.source (e + 14)) : AtMostOne S ch.target (e + 16) := by
  intro H Γ r r' ne
  rw [← hS.table_last]
  refine Short.rounds (ι := {p : Fin K × Fin K // p.1 ≠ p.2})
    (fun i p => bar (uncolored (ch.table i) p.1.1 ++ uncolored (ch.table i) p.1.2)) (hS.le_breadth (by omega))
    ((Fintype.card_subtype_le _).trans (by simpa [sq] using Nat.mul_le_mul hS.breadth.le hS.breadth.le))
    (fun _ _ => .literals (hS.le_breadth (by simp; omega)) negate) (fun p => table_zero (q := q) ch ▸ h H Γ _ _ p.2) ?_ ⟨(r, r'), ne⟩
  rintro i H' - before ⟨⟨s, s'⟩, ne⟩
  refine hS.partnerCases ch i false s fun r => hS.partnerCases ch i false s' fun r' => ?_
  by_cases same : r = r'
  · exact .clause (hS.clause (.onePartner ch i true r s s' ne)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, same])
  refine .establish (uncolored (ch.table i.castSucc) r ++ uncolored (ch.table i.castSucc) r') (hS.le_breadth (by simp; omega))
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun w _ => ?_, List.forall_mem_map.2 fun w _ => ?_⟩)
    (.earlier (before ⟨(r, r'), same⟩))
  · exact .clause (hS.clause (.sameColor ch i r s w true)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, uncolored])
  · exact .clause (hS.clause (.sameColor ch i r' s' w true)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, uncolored])

/-- **Lemma 13.1(a)**, for the table of a variable. -/
theorem atMostOne_var (y : τ.Var) : AtMostOne S (.ofVar y) (e + 16) := hS.atMostOne_target (.toVar y) hS.atMostOne_root

/-- **Lemma 13.1(a)**, for the table of a clause. -/
theorem atMostOne_clause (c : τ.Clause) : AtMostOne S (.ofClause c) (e + 18) :=
  hS.atMostOne_target (.toClause c 0) (hS.atMostOne_var _)

/-! ## Following the uncolored row along a chain -/

/-- Equation (13.2). A property that the matchings copy passes from some row of the first table to some row of the last. -/
theorem transport (ch : Chain τ) (t : Fin (q + 1) → Fin K → List (Literal (Var τ q K))) (wide : ∀ i r, (t i r).length ≤ q + 1)
    (copies : ∀ (i : Fin q) r s, Copies S (.matched ch i r s) (t i.castSucc r) (t i.succ s))
    (start : Short S H (someRow (t 0) ++ Γ) (e + 10)) : Short S H (someRow (t (Fin.last q)) ++ Γ) (e + 12) := by
  refine Short.rounds (ι := Unit) (fun i _ => someRow (t i)) (hS.le_breadth (by omega)) (Nat.pow_pos (hS.le_breadth (by omega)))
    (fun i _ => hS.fits (wide i)) (fun _ => start) (fun i H' _ before _ => ?_) ()
  refine hS.rowCases (wide i.castSucc) (.earlier (before ())) fun r => hS.partnerCases ch i true r fun s =>
    hS.thisRow (wide i.succ) (fun φ hφ => by simp [hφ]) s fun l' hl' => ?_
  obtain ⟨l, hl, copy⟩ := copies i r s l' hl'
  exact .clause copy (by simp [Fin.forall_fin_succ, partner, hl])

theorem copies_uncolored (ch : Chain τ) (i : Fin q) (r s : Fin K) :
    Copies S (.matched ch i r s) (uncolored (ch.table i.castSucc) r) (uncolored (ch.table i.succ) s) :=
  List.forall_mem_map.2 fun w hw => ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, hS.clause (.sameColor ch i r s w false)⟩

/-- The table of a variable has an uncolored row, because the root table has one. -/
theorem some_uncolored (y : τ.Var) : Short S H (someRow (uncolored (.ofVar y)) ++ Γ) (e + 12) := by
  rw [show Table.ofVar y = _ from (hS.table_last (.toVar y)).symm]
  refine hS.transport (.toVar y) (fun i => uncolored ((Chain.toVar y).table i)) (by simp) (hS.copies_uncolored _) ?_
  have first : 0 < K := Nat.zero_lt_of_lt hS.rows
  refine hS.thisRow (t := uncolored .root) (by simp) (by simp [table_zero, Chain.source]) ⟨0, first⟩
    (List.forall_mem_map.2 fun w _ => .clause (hS.clause (.root ⟨0, first⟩ w)) (by simp [Lift.lit]))

/-- **Lemma 13.1(b).** Each variable receives a value. -/
theorem has_value (y : τ.Var) (goal : ∀ b, hidden q K (y, b) ⊆ Γ) : Short S H Γ (e + 15) := by
  refine hS.rowCases (by simp) (hS.some_uncolored y) fun r => ?_
  have read : ∀ b, Short S H (.lit (.value y r, !b) :: (bar (uncolored (.ofVar y) r) ++ Γ)) (e + 10) := fun b =>
    hS.thisRow (t := fun r => (.value y r, b) :: uncolored (.ofVar y) r) (by simp) (fun φ hφ => by simp [goal b hφ]) r
      fun l hl => .excludedMiddle l (.head _) (by obtain rfl | hl := List.mem_cons.1 hl <;> simp [*])
  exact .establish [(.value y r, true)] (hS.le_breadth (by simp)) (by simpa using read false) (read true)

/-- If the `j`th literal of `c` is false, then some uncolored row of the table of `c` has 0 in column `j`. -/
theorem false_column (c : τ.Clause) (j : Fin 3) (goal : hidden q K (τ.lit c j) ⊆ Γ)
    (each : ∀ r, Short S H (bar (holds c j (Fin.last q) r false :: uncolored (.ofClause c) r) ++ Γ) (e + 17)) :
    Short S H Γ (e + 20) := by
  rw [show Table.ofClause c = _ from (hS.table_last (.toClause c j)).symm] at each
  refine hS.rowCases (by simp) (hS.transport (.toClause c j)
    (fun i r => holds c j i r false :: uncolored ((Chain.toClause c j).table i) r) (by simp) (fun i r s => ?_) ?_) each
  · refine List.forall_mem_cons.2 ⟨⟨_, .head _, ?_⟩, fun l' hl' => ?_⟩
    · rw [negate_holds]; exact hS.clause (.sameValue c j i r s false)
    · exact (hS.copies_uncolored _ i r s l' hl').imp fun l hl => ⟨.tail _ hl.1, hl.2⟩
  · refine hS.has_value (τ.lit c j).1 fun b => ?_
    obtain rfl | rfl : b = (τ.lit c j).2 ∨ b = !(τ.lit c j).2 := by cases b <;> simp
    · exact List.subset_append_of_subset_right _ goal
    · exact List.subset_append_of_subset_left _ (by simp [hidden, holds, table_zero, Chain.source])

/-- **Lemma 13.1(c).** The hidden values satisfy each clause, since they meet in the one uncolored row of its table. -/
theorem satisfies (c : τ.Clause) (goal : ∀ j, hidden q K (τ.lit c j) ⊆ Γ) : Short S H Γ (e + 27) := by
  refine hS.false_column c 0 (goal 0) fun r₀ => hS.false_column c 1 (fun φ hφ => by simp [goal 1 hφ]) fun r₁ =>
    hS.false_column c 2 (fun φ hφ => by simp [goal 2 hφ]) fun r₂ => ?_
  obtain ⟨rfl, rfl⟩ | ne | ne : (r₀ = r₁ ∧ r₀ = r₂) ∨ r₀ ≠ r₁ ∨ r₀ ≠ r₂ := by omega
  · exact .clause (hS.clause (.row c r₀)) (by simp [Lift.lit, Fin.forall_fin_succ, negate_holds])
  all_goals
    refine (hS.atMostOne_clause c H Γ _ _ ne).weaken fun φ => ?_
    simp only [bar, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rintro ((h | h) | h) <;> simp only [h, true_or, or_true]

/-- **Lemma 13.1(d).** No variable receives both values. -/
theorem one_value (ℓ : Literal τ.Var) {φ ψ} (hφ : φ ∈ hidden q K ℓ) (hψ : ψ ∈ hidden q K (negate ℓ)) :
    Short S H (φ.neg :: ψ.neg :: Γ) (e + 18) := by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hφ
  obtain ⟨r', -, rfl⟩ := List.mem_map.1 hψ
  rw [neg_term, neg_term]
  refine .orRule (.tail _ (.head _)) (List.Subset.refl _) (.literals (hS.le_breadth (by simp; omega)) negate) ?_
  refine .orRule (List.mem_append_right _ (.head _)) (List.Subset.refl _) (.literals (hS.le_breadth (by simp; omega)) negate) ?_
  by_cases same : r = r'
  · exact .excludedMiddle (.value ℓ.1 r, ℓ.2) (by simp [same]) (by simp)
  · refine (hS.atMostOne_var ℓ.1 H Γ r r' same).weaken fun φ => ?_
    simp only [bar, negate_fst, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rintro ((h | h) | h) <;> simp only [h, true_or, or_true]

end WideTerms
end DepthHierarchy.Upper
