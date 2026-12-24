import DenseCNF.Statements
import Shared.ProofSystems.ParityResolution.Basic
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# If P = NP, then Res(⊕) is automatable

This tests the definition of `Automatable`, and nothing depends on it. If P = NP, then a refutation can be checked in
polynomial time, so one of any given length can be found. The machine tries each length in turn.
-/
noncomputable section
namespace DenseCNF.Search
open ProofSystems Complexity

/-! ## Checking a refutation -/

/-- The line `C` is true at the assignment that the string `w` spells. -/
def HoldsAt (C : LinearClause ℕ) (w : List Bool) : Prop :=
  ∃ e ∈ C, e.1.foldr (fun v b => decide (w.getD v false ≠ b)) false = e.2

theorem holdsAt_iff {C : LinearClause ℕ} {w : List Bool} {x : ℕ → Bool}
    (spells : ∀ e ∈ C, ∀ v ∈ e.1, w.getD v false = x v) : HoldsAt C w ↔ C.Holds x := by
  have fold (vs : List ℕ) (h : ∀ v ∈ vs, w.getD v false = x v) :
      vs.foldr (fun v b => decide (w.getD v false ≠ b)) false = parity x vs := by
    induction vs <;> grind [parity]
  exact exists_congr fun e => and_congr_right fun he => by rw [fold e.1 (spells e he)]

/-- A number above all the variables of `C`. -/
def varBound (C : LinearClause ℕ) : ℕ := (C.map Prod.fst).flatten.sum + 1

theorem holdsAt_range {C : LinearClause ℕ} {n : ℕ} (x : ℕ → Bool) (hn : varBound C ≤ n) :
    HoldsAt C ((List.range n).map x) ↔ C.Holds x := by
  refine holdsAt_iff fun e he v hv => ?_
  have : v < n :=
    hn.trans' (Nat.succ_le_succ (List.le_sum_of_mem (List.mem_flatten_of_mem (List.mem_map_of_mem he) hv)))
  simp [this]

/-- The triples of lines in which the third follows from the first two. -/
def inferences : Set (LinearClause ℕ × LinearClause ℕ × LinearClause ℕ) :=
  {t | ∀ x, t.1.Holds x → t.2.1.Holds x → t.2.2.Holds x}

/-- A wrong inference has a short counterexample. -/
theorem polyDecidable_inferences (collapse : P = NP) : PolyDecidable inferences := by
  let Triple := LinearClause ℕ × LinearClause ℕ × LinearClause ℕ
  have test : PDec (ext (enc (β := Triple)) fun _ => List Bool)
      fun p => HoldsAt p.1.1 p.2 ∧ HoldsAt p.1.2.1 p.2 ∧ ¬HoldsAt p.1.2.2 p.2 := by unfold HoldsAt Triple; polytime
  have wrong := PIn.exists_length_le (C := P) (e := enc (β := Triple))
    (b := fun t => varBound t.1 + varBound t.2.1 + varBound t.2.2)
    (q := fun t w => HoldsAt t.1 w ∧ HoldsAt t.2.1 w ∧ ¬HoldsAt t.2.2 w) (by unfold varBound Triple; polytime) test.pIn
  refine PDec.polyDecidable ((pIn_P.1 (wrong.mono collapse.ge)).not.congr fun t => ⟨?_, fun none x hA hB => ?_⟩)
  · rintro follows ⟨w, -, counterexample⟩
    simp only [holdsAt_iff (x := (w.getD · false)) fun _ _ _ _ => rfl] at counterexample
    exact counterexample.2.2 (follows _ counterexample.1 counterexample.2.1)
  · refine by_contra fun hC => none ⟨(List.range (varBound t.1 + varBound t.2.1 + varBound t.2.2)).map x, by simp, ?_⟩
    rw [holdsAt_range x (by omega), holdsAt_range x (by omega), holdsAt_range x (by omega)]
    exact ⟨hA, hB, hC⟩

theorem derivation_iff (Φ lines : List (LinearClause ℕ)) : Derivation (ParityResolution.Infers Φ) lines ↔
    ∀ i < lines.length, lines.getD i [] ∈ Φ ∨
      ∃ A ∈ lines.drop (i + 1), ∃ B ∈ lines.drop (i + 1), (A, B, lines.getD i []) ∈ inferences := by
  induction lines with
  | nil => simp [Derivation.nil]
  | cons C lines ih =>
    rw [List.length_cons, Nat.forall_lt_succ_left]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, ← ih]
    constructor
    · rintro (_ | ⟨earlier, step, premises⟩)
      refine ⟨?_, earlier⟩
      cases step with
      | clause given => exact .inl given
      | @implied A B _ follows => exact .inr ⟨A, premises (by simp), B, premises (by simp), follows⟩
    · rintro ⟨given | ⟨A, hA, B, hB, follows⟩, earlier⟩
      · exact earlier.cons (.clause given) (by simp)
      · exact earlier.cons (.implied (A := A) (B := B) follows) (by simp [hA, hB])

/-- The pairs of a CNF and one of its refutations. -/
def refutations : Set (CNF ℕ × List (LinearClause ℕ)) := {p | ParityResolution.Refutation p.1.toLinear p.2}

theorem polyDecidable_refutations (collapse : P = NP) : PolyDecidable refutations := by
  have := polyDecidable_inferences collapse
  simp only [refutations, ParityResolution.Refutation, derivation_iff]
  generalize inferences = I at this
  polytime

/-! ## Finding one -/

variable {R : Set (CNF ℕ × List (LinearClause ℕ))}

/-- Given the length of a solution, we can find one. -/
theorem exists_search (collapse : P = NP) (hR : PolyDecidable R) :
    ∃ find : CNF ℕ × ℕ → List (LinearClause ℕ), PolyTime find ∧
      ∀ Φ lines, (Φ, lines) ∈ R → (Φ, find (Φ, codeLength lines)) ∈ R := by
  obtain ⟨read, fast_read, read_encode⟩ : ∃ read : List Bool → List (LinearClause ℕ),
      PolyTime read ∧ ∀ lines, read (encode lines) = lines :=
    ⟨fun w => (ofPrefix (List (LinearClause ℕ)) w).getD [], PTime.polyTime (by ptime), by simp⟩
  have hard : HardFor NP {b : Bool | b = true} := fun L hL =>
    open Classical in ⟨fun x => decide (x ∈ L), mem_P_iff.1 (collapse ▸ hL), by simp⟩
  obtain ⟨first, fast, finds⟩ := hard.exists_first (e := enc (β := CNF ℕ × ℕ)) (n := fun p => p.2)
    (q := fun p w => (p.1, read w) ∈ R) (by ptime) (PDec.pIn (by polytime))
  replace fast : PolyTime first := (fast.ptime (PTime.congr (f := fun x => x.2) (by ptime) (by simp))).polyTime
  exact ⟨fun p => read (first p), by polytime, fun Φ lines solves =>
    ((finds (Φ, codeLength lines)).2 (encode lines) rfl (by rwa [read_encode])).1⟩

/-- Trying each length in turn takes time polynomial in the least one that works. -/
theorem exists_automation (collapse : P = NP) (hR : PolyDecidable R) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ Φ lines, (Φ, lines) ∈ R →
      ∃ found, (Φ, found) ∈ R ∧ M.Outputs (encode Φ) (encode found) (poly c (codeLength Φ + codeLength lines)) := by
  classical
  obtain ⟨find, fast, finds⟩ := exists_search collapse hR
  let Solvable := {Φ : CNF ℕ // ∃ k, (Φ, find (Φ, k)) ∈ R}
  let least (Φ : Solvable) : ℕ := Nat.find Φ.2
  have clock : PDec (enc (β := Solvable × ℕ)) fun p => least p.1 ≤ p.2 := by
    have : PDec (enc (β := CNF ℕ × ℕ)) fun p => ∃ k < p.2 + 1, (p.1, find (p.1, k)) ∈ R := by polytime
    exact (this.pull (e' := enc (β := Solvable × ℕ)) (fun p => (p.1.1, p.2)) PTree.self).congr fun p => by
      simp [least, Nat.find_le_iff]
  obtain ⟨M, c, runs⟩ := (polyTimeIn_iff_ptime (f := fun Φ : Solvable => find (Φ.1, least Φ)) clock).2
    (fast.ptime.pull (e' := paddedBy least) (fun Φ : Solvable => (Φ.1, least Φ)) PTree.self)
  refine ⟨M, 2 * c, fun Φ lines solves => ?_⟩
  let input : Solvable := ⟨Φ, _, finds Φ lines solves⟩
  refine ⟨find (Φ, least input), Nat.find_spec input.2, (runs input).mono ?_⟩
  have : least input ≤ codeLength lines := Nat.find_min' _ (finds Φ lines solves)
  show (codeLength Φ + least input + 1) ^ c ≤ _
  rw [poly, pow_mul]
  exact (Nat.pow_le_pow_left (by nlinarith [codeLength_pos Φ, codeLength_pos lines]) c).trans (Nat.le_add_right ..)

end Search

theorem automatable_otherwise : AutomatableOtherwise := fun collapse =>
  Search.exists_automation collapse (Search.polyDecidable_refutations collapse)

end DenseCNF
