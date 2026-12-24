import FregeModP.SequentCalculus.Translation
import FregeModP.Background.Clauses
/-!
# A sequent proof of the pigeonhole tautology is a strategy for the Prover

The Liar cannot call the tautology true, for the Prover would follow it down to a false clause. Nor can the Liar call
it false, for binary search in the proof would find a false sequent with true premises.
-/
namespace FregeModP.SequentCalculus
open ProofSystems WideFormula UpperBounds
open Game hiding depth
variable {p k d h n : ℕ} {V ι : Type} {Φ : CNF V} {s : Sequent p V} {premises sequents : List (Sequent p V)}

private theorem proves_each {G : Game p V} {l : List ι} {P : ι → Answers p V → Prop} (short : l.length ≤ n)
    (each : ∀ i ∈ l, G.Proves h (P i)) : G.Proves (n * h) fun α => ∀ i ∈ l, P i α :=
  (Proves.all fun j => each (l.get j) (l.get_mem j)).imp (fun α => (List.forall_mem_iff_get (p := (P · α))).2)
    (Nat.mul_le_mul_right h (by simpa using short))

/-! ## Following the proof -/

/-- The disjunction that a sequent stands for. -/
def meaning (s : Sequent p V) : WideFormula p V := gate .or (s.1.map .not ++ s.2)

theorem Small.of_clause (small : Small k d (meaning s)) {a : Literal (WideFormula p V)} (mem : a ∈ clause s) :
    Small k d a.1 := by
  obtain ⟨A, _ | _⟩ := a
  · exact (small.of_mem (List.mem_append_left _ (List.mem_map_of_mem (mem_clause.1 mem)))).of_not
  · exact small.of_mem (List.mem_append_right _ (mem_clause.1 mem))

/-- A sequent is true if one of its formulas makes it true. -/
theorem proves_meaning (small : Small k d (meaning s)) {a : Literal (WideFormula p V)} (mem : a ∈ clause s) :
    (game p Φ k d).Proves (k + 200) fun α => α a.1.toFormula = a.2 → α (meaning s).toFormula = true := by
  obtain ⟨A, _ | _⟩ := a
  · replace mem : A.not ∈ s.1.map .not ++ s.2 := List.mem_append_left _ (List.mem_map_of_mem (mem_clause.1 mem))
    exact ((Decides.or.introduce small mem).and (proves_expected (small.of_mem mem))).imp (by grind [expected, meaning])
  · exact (Decides.or.introduce small (List.mem_append_right _ (mem_clause.1 mem))).mono

/-- If a sequent is true, the Prover finds a formula that makes it true. -/
theorem proves_of_meaning {P : Answers p V → Prop} (small : Small k d (meaning s))
    (each : ∀ a ∈ clause s, (game p Φ k d).Proves h fun α => α a.1.toFormula = a.2 → P α) :
    (game p Φ k d).Proves (h + 100 + k + 200) fun α => α (meaning s).toFormula = true → P α := by
  refine Decides.or.eliminate small (List.forall_mem_append.2 ⟨List.forall_mem_map.2 ?_, ?_⟩) <;> intro A mem small
  · exact ((each (A, false) (mem_clause.2 mem)).and (proves_expected small)).imp (by grind [expected])
  · exact (each (A, true) (mem_clause.2 mem)).mono

/-- **One inference.** A Liar who accepts the premises has to accept the conclusion. -/
theorem Step.proves [NeZero p] (step : Step premises s) (small : ∀ t ∈ s :: premises, Small k d (meaning t)) :
    (game p Φ k d).Proves (6 * k + 1600 + 600 * p * (k + 1)) fun α =>
      (∀ t ∈ premises, α (meaning t).toFormula = true) → α (meaning s).toFormula = true := by
  rw [List.forall_mem_cons] at small
  have reason (t) (ht : t ∈ premises) := proves_of_meaning (Φ := Φ) (h := k + 200) (small.2 t ht)
    (P := fun α => α (meaning s).toFormula = true ∨ ∃ a ∈ clause t, a ∉ clause s ∧ α a.1.toFormula = a.2)
    fun a ha => by
      by_cases shared : a ∈ clause s
      · exact (proves_meaning small.1 shared).imp fun _ holds value => .inl (holds value)
      · exact .obvious fun _ value => .inr ⟨a, ha, shared, value⟩
  have table (a) (ha : a ∈ principal s) := proves_expected (Φ := Φ) (small.1.of_clause (principal_subset s ha))
  have enough (a) (ha : a ∈ principal s) := proves_meaning (Φ := Φ) small.1 (principal_subset s ha)
  have order : (game p Φ k d).Proves (600 * p * (k + 1)) fun α => IgnoresOrder s fun A => α A.toFormula := by
    by_cases reordered : ∃ g l l', l.Perm l' ∧ s = ([gate g l], [gate g l'])
    · obtain ⟨g, l, l', perm, rfl⟩ := reordered
      refine (proves_perm perm (small.1.of_clause (a := (gate g l, false)) (by simp [clause]))
        (small.1.of_clause (a := (gate g l', true)) (by simp [clause]))).imp fun α same g l l' _ eq => ?_
      cases eq
      exact same
    · exact .obvious fun α g l l' perm eq => absurd ⟨g, l, l', perm, eq⟩ reordered
  refine (((proves_each step.length_premises reason).and
    ((proves_each (length_principal s) table).and (proves_each (length_principal s) enough))).and order).imp ?_
  rintro α ⟨⟨reasons, tables, enough⟩, order⟩ accepted
  by_contra denied
  obtain ⟨a, ha, value⟩ := step.local_soundness (fun A => α A.toFormula) tables order
    fun t ht => (reasons t ht (accepted t ht)).resolve_left denied
  exact denied (enough a ha value)

/-- **A derivation.** The Liar has to accept the conjunction of all its sequents. -/
theorem proves_derivation [NeZero p] (derivation : Derivation Step sequents)
    (small : Small k d (gate .and (sequents.map meaning))) :
    (game p Φ k d).Proves (9 * k + 2000 + 600 * p * (k + 1)) fun α =>
      α (gate .and (sequents.map meaning)).toFormula ≠ false := by
  refine (Decides.and.search (h := 8 * k + 1800 + 600 * p * (k + 1)) small fun s earlier suffix => ?_).mono
  obtain ⟨premises, step, derived⟩ : ∃ premises, Step premises s ∧ premises ⊆ earlier := by
    clear small
    induction derivation <;> grind [List.suffix_cons_iff]
  replace small : Small k d (gate .and ((s :: earlier).map meaning)) := small.of_suffix (suffix.map _)
  have inference := step.proves (Φ := Φ) fun t ht =>
    small.of_mem (List.mem_map_of_mem (List.cons_subset_cons s derived ht))
  have accepted := proves_each step.length_premises fun t ht => Decides.and.introduce (Φ := Φ)
    (small.of_suffix (List.suffix_cons ..)) (List.mem_map_of_mem (f := meaning) (derived ht))
  exact (inference.and accepted).imp (by grind)

/-- The conjunction of all sequents of a proof is not much larger or deeper than the proof. -/
theorem Proof.small {A : WideFormula p V} (proof : Proof A d sequents) (short : sequentsSize sequents < 2 ^ k) :
    Small (k + 1) (d + 2) (gate .and (sequents.map meaning)) := by
  refine ⟨?_, depth_gate_le.2 (List.forall_mem_map.2 fun s hs => depth_gate_le.2 ?_)⟩
  · have each (s : Sequent p V) : (meaning s).size ≤ 2 * (((s.1 ++ s.2).map size).sum + 1) := by
      rw [meaning, size]
      induction s.1 with
      | nil => grind
      | cons B l ih => have := size_toFormula B; grind [size]
    have : ((sequents.map meaning).map size).sum ≤ 2 * sequentsSize sequents := by
      rw [sequentsSize, ← List.sum_map_mul_left, List.map_map]
      exact List.sum_le_sum fun s _ => each s
    rw [size]
    omega
  · have := proof.depth_le s hs
    grind [depth]

/-! ## Following the tautology -/

private theorem enforces : (game p Φ k d).Enforces Φ k (k + 8) := enforces_against (by omega) (by omega) le_rfl

/-- The Liar cannot say that a pigeon has no hole. -/
theorem proves_pigeon (i : Fin (n + 1)) :
    let A : WideFormula p (Cell (n + 1) n) := gate .or ((List.finRange n).map fun j => var (i, j))
    Small k d A → (game p (PHP (n + 1) n) k d).Proves (2 * k + 300) fun α => α A.toFormula ≠ false := by
  intro A small
  have short : (row i : Finset (Cell (n + 1) n)).card ≤ 2 ^ k :=
    (Finset.card_le_card_of_injOn (t := .univ) Prod.snd (by simp [Set.MapsTo]) (by simp [Set.InjOn])).trans
      (by simpa using small.length_le)
  refine (enforces ((row i).toList.map (·, true)) (List.mem_append_left _ (mem_forEach.2 ⟨i, mem_atLeastOne.2 rfl⟩))
    (by simpa using short) (h := k + 100) (List.forall_mem_map.2 fun e he => ?_)).mono
  obtain rfl : e.1 = i := by simpa using he
  exact (Decides.or.introduce (A := var e) small (List.mem_map.2 ⟨e.2, by simp⟩)).imp
    (by simp +contextual [toFormula, A])

/-- The Liar cannot say that two pigeons share a hole. -/
theorem proves_hole {i i' : Fin (n + 1)} (j : Fin n) (ne : i ≠ i') :
    let A : WideFormula p (Cell (n + 1) n) := gate .and [var (i, j), var (i', j)]
    Small k d A → (game p (PHP (n + 1) n) k d).Proves (2 * k + 300) fun α => α A.toFormula ≠ true := by
  intro A small
  have mem : [((i, j), false), ((i', j), false)] ∈ PHP (n + 1) n :=
    List.mem_append_right _ (mem_forEach.2 ⟨j, mem_atMostOne.2 ⟨(i, j), by simp, (i', j), by simp [ne]⟩⟩)
  refine (enforces _ mem small.length_le (h := k + 100) fun a ha => ?_).mono
  exact (Decides.and.introduce (A := var a.1) small (by grind)).imp (by rw [toFormula.eq_1]; grind)

/-- **The Liar has to deny the pigeonhole tautology.** -/
theorem proves_not_tautology (small : Small k d (pigeonholeTautology p n)) :
    (game p (PHP (n + 1) n) k d).Proves (4 * k + 800) fun α => α (pigeonholeTautology p n).toFormula ≠ true := by
  refine (Decides.or.eliminate (h := 3 * k + 600) small ?_).mono
  rw [List.forall_mem_cons, List.forall_mem_singleton]
  refine ⟨fun small => ?_, fun small => ?_⟩
  · have seated := Decides.and.eliminate (P := fun _ => False) small.of_not
      (List.forall_mem_map.2 fun i _ => proves_pigeon i)
    exact (seated.and (proves_expected small)).imp (by grind [expected])
  · refine (Decides.or.eliminate (h := 2 * k + 300) small ?_).mono
    simp only [List.forall_mem_flatMap, List.forall_mem_map]
    exact fun j _ i _ i' lt => proves_hole j (by grind)

/-- **A sequent proof of size below 2^k lets the Prover win in O(k) rounds.** -/
theorem Proof.wins [NeZero p] {sequents : List (Sequent p (Cell (n + 1) n))}
    (proof : Proof (pigeonholeTautology p n) d sequents) (short : sequentsSize sequents < 2 ^ k) :
    (game p (PHP (n + 1) n) (k + 1) (d + 2)).Proves (15 * k + 4000 + 600 * p * (k + 1 + 1)) fun _ => False := by
  have small := proof.small short
  have last := List.mem_map_of_mem (f := meaning) proof.goal_mem
  have goal : (pigeonholeTautology p n, true) ∈ clause ([], [pigeonholeTautology p n]) := .head _
  have accepted := (proves_derivation (Φ := PHP (n + 1) n) proof.derivation small).and
    (Decides.and.introduce small last)
  have denied := proves_of_meaning (P := fun _ => False) (small.of_mem last)
    (List.forall_mem_singleton.2 (proves_not_tautology ((small.of_mem last).of_clause goal)))
  exact (accepted.and denied).imp (by grind)

end FregeModP.SequentCalculus
