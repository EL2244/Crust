import BlackBoxHypothesis.Answers
import BlackBoxHypothesis.Sizes
import Shared.Complexity.Computability.Partrec

/-!
# Algorithms with few queries and unlimited time

Two facts that hold for any property.

* An algorithm with unlimited time can query its oracle on a sample and search for a small circuit that reproduces the answers. So
  it may as well be *given* such a circuit (`decidableInFewQueries_of_lookalike`).
* An algorithm must query every point at which a flip changes the answer. So few queries imply low sensitivity
  (`DecidableInFewQueries.sensitivity_le`).
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography

/-! ## Asking, thinking, and asking again -/

section TwoPhases

variable {X Y Z Q R : Type} (sample : X → List Q) (think : X → List R → Y) (M : OracleAlgorithm Y Q R Z) (rounds : X → ℕ)

/-- Ask the questions in `sample x`, think about the answers, and run `M` on the result. Any rounds left over are wasted. -/
def twoPhases : OracleAlgorithm X Q R Z where
  rounds := rounds
  query x l := (sample x)[l.length]?.getD (M.query (think x (l.take (sample x).length)) (l.drop (sample x).length))
  output x l := M.output (think x (l.take (sample x).length))
    ((l.drop (sample x).length).take (M.rounds (think x (l.take (sample x).length))))

theorem run_twoPhases (O : Q → R) (x : X) (enough : (sample x).length + M.rounds (think x ((sample x).map O)) ≤ rounds x) :
    (twoPhases sample think M rounds).run O x = M.run O (think x ((sample x).map O)) := by
  have first (k : ℕ) (le : k ≤ (sample x).length) :
      (twoPhases sample think M rounds).answers O x k = ((sample x).take k).map O := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have next : (twoPhases sample think M rounds).query x ((twoPhases sample think M rounds).answers O x k) =
          (sample x)[k] := by
        change Option.getD _ _ = _
        rw [OracleAlgorithm.length_answers, List.getElem?_eq_getElem le, Option.getD_some]
      rw [OracleAlgorithm.answers, next, ih (by omega), List.take_succ_eq_append_getElem le, List.map_append]
      rfl
  have second (k : ℕ) : (twoPhases sample think M rounds).answers O x ((sample x).length + k) =
      (sample x).map O ++ M.answers O (think x ((sample x).map O)) k := by
    induction k with
    | zero => simp [first, OracleAlgorithm.answers]
    | succ k ih =>
      rw [← add_assoc, OracleAlgorithm.answers, ih]
      simp [twoPhases, OracleAlgorithm.answers]
  obtain ⟨k, total⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left enough)
  rw [OracleAlgorithm.run, show (twoPhases sample think M rounds).rounds x = _ from total, second]
  simp [twoPhases, OracleAlgorithm.run, take_answers M O _ (show M.rounds (think x ((sample x).map O)) ≤ k by omega)]

end TwoPhases

/-! ## Trying all small circuits -/

/-- One can write down a list that contains all circuits up to a given size. -/
theorem exists_list_of_circuits : ∃ all : ℕ → List BoolCircuit, TuringComputable all ∧ ∀ s C, C.size ≤ s → C ∈ all s := by
  obtain ⟨c, short⟩ := exists_codeLength_le
  have parse : PolyTime (ofPrefix BoolCircuit) := PTime.polyTime (by ptime)
  have blank : PolyTime fun s => List.replicate (poly c s) [false, true] := by polytime
  refine ⟨fun s => (List.replicate (poly c s) [false, true]).sections.filterMap (ofPrefix BoolCircuit),
    (blank.ptime.ctime.sections.filterMap (parse.asRule _)).computable, fun s C small => ?_⟩
  have fits : (encode C).length ≤ poly c s := (short C).trans (by unfold poly; gcongr)
  have every (w : List Bool) : w ∈ (List.replicate w.length [false, true]).sections := by
    induction w with
    | nil => simp
    | cons b w ih => cases b <;> simpa [List.replicate_succ] using ih
  refine List.mem_filterMap.2 ⟨encode C ++ List.replicate (poly c s - (encode C).length) false, ?_, ofPrefix_append ..⟩
  simpa [fits] using every (encode C ++ List.replicate (poly c s - (encode C).length) false)

/-- Exhaustive search finds a small circuit that gives prescribed answers, if there is one. -/
theorem exists_search : ∃ search : ℕ × List (List F2) × List F2 → BoolCircuit, TuringComputable search ∧
    ∀ (h : BoolFun) (s : ℕ) (sample : List (List F2)), h.HasSize s →
      (search (s, sample, sample.map h.onString)).size ≤ s ∧
        ∀ x ∈ sample, (search (s, sample, sample.map h.onString)).fn.onString x = h.onString x := by
  obtain ⟨all, listing, mem⟩ := exists_list_of_circuits
  obtain ⟨-, C₀, -⟩ := BoolFun.exists_hasSize ⟨0, fun _ => 0⟩
  let fits (p : ℕ × List (List F2) × List F2) (C : BoolCircuit) : Bool := C.size ≤ p.1 ∧ p.2.1.map C.fn.onString = p.2.2
  have test : PTime (ext enc fun _ => BoolCircuit) fun p => fits p.1 p.2 := by
    unfold fits
    ptime [BoolCircuit.ptime_onString]
  have default : PolyTime fun o : Option BoolCircuit => o.getD C₀ := by polytime
  refine ⟨fun p => ((all p.1).find? (fits p)).getD C₀, default.ptime.ctime.computable.comp
    ((listing.comp (by computable)).ctime.find? test.ctime).computable, ?_⟩
  rintro _ s sample ⟨C, rfl, small⟩
  obtain ⟨C', found⟩ := Option.isSome_iff_exists.1 <|
    List.find?_isSome (p := fits (s, sample, sample.map C.fn.onString)).2 ⟨C, mem s C small, by simp [fits, small]⟩
  simp only [found, Option.getD_some]
  simpa only [fits, decide_eq_true_eq, List.map_inj_left] using List.find?_some found

/-- A function of circuit size at most `s`, with a circuit of that size that agrees with it on a sample. -/
structure Lookalike (sample : ℕ × ℕ → List (List F2)) where
  h : BoolFun
  s : ℕ
  C : BoolCircuit
  hasSize : h.HasSize s
  size_le : C.size ≤ s
  agree : ∀ x ∈ sample (h.inputs, s), C.fn.onString x = h.onString x

open Classical in
/-- If a property can be decided in polynomial time from an oracle and a lookalike, then few queries to the oracle are enough. -/
theorem decidableInFewQueries_of_lookalike {property : Set BoolFun} {sample : ℕ × ℕ → List (List F2)} (easy : PolyTime sample)
    (decides : OTime (fun a : Lookalike sample => enc (a.h.inputs, a.s, a.C)) (fun a => decide (a.h ∈ property))
      fun a => a.h.onString) : DecidableInFewQueries property := by
  obtain ⟨M, fast, correct⟩ := decides.exists_algorithm
  obtain ⟨search, searching, finds⟩ := exists_search
  let think (x : ℕ × ℕ) (answers : List F2) := (x.1, x.2, search (x.2, sample x, answers))
  obtain ⟨c, few⟩ : ∃ c, ∀ a : Lookalike sample,
      (sample (a.h.inputs, a.s)).length + M.rounds (a.h.inputs, a.s, a.C) ≤ poly c a.s := by
    have count : PolyTime fun y : ℕ × ℕ × BoolCircuit => (sample (y.1, y.2.1)).length + M.rounds y := by
      polytime [fast.rounds]
    have size : PTime (fun a : Lookalike sample => enc a.s) fun a => a.s := PTree.self
    obtain ⟨d, short⟩ := exists_codeLength_le
    have circuit : PSize (fun a : Lookalike sample => enc a.s) fun a => a.C := (size.poly d).pbound.of_le fun a =>
      (codeLength_eq a.C).ge.trans ((short a.C).trans (by unfold poly; gcongr; exact a.size_le))
    obtain ⟨c, -, le⟩ := (count.ptime.pbound.pull_of_size (fun a : Lookalike sample => (a.h.inputs, a.s, a.C))
      ((size.pbound.of_le fun a => a.hasSize.inputs_lt.le).size_enc_nat.pair (size.size.pair circuit))).exists_le_poly 0
    exact ⟨c, le⟩
  have thinking : TuringComputable fun p : (ℕ × ℕ) × List F2 => think p.1 (p.2.take (sample p.1).length) := by
    unfold think
    computable
  obtain ⟨rounds, query, output, -⟩ := fast
  refine ⟨twoPhases sample think M fun x => poly c x.2, c, fun _ _ => rfl, TuringComputable.computable ?_,
    TuringComputable.computable ?_, fun h s small => ?_⟩
  · unfold twoPhases
    computable
  · unfold twoPhases
    computable
  · obtain ⟨size_le, agree⟩ := finds h s (sample (h.inputs, s)) small
    let a : Lookalike sample := ⟨h, s, _, small, size_le, agree⟩
    rw [run_twoPhases _ _ _ _ _ _ (few a), show M.run _ (think _ _) = _ from correct a, decide_eq_true_eq]

/-! ## Sensitivity -/

/-- Flipping one value at most doubles the size. -/
theorem BoolFun.HasSize.flip {h : BoolFun} {s : ℕ} (small : h.HasSize s) (x : Str h.inputs) : (h.flip x).HasSize (2 * s) := by
  obtain ⟨gates, circ, le⟩ := BoolFun.hasSize_iff.1 small
  have flipped : HasCirc (Function.update h.eval x (h.eval x + 1)) (gates + len (Str h.inputs) + 1) :=
    (circ.op (· + ·) (hasCirc_eq_const x)).congr fun y => by by_cases same : y = x <;> simp [same]
  exact BoolFun.hasSize_iff.2 ⟨_, flipped, by simp [BoolFun.flip]; omega⟩

/-- A property that can be decided in few queries has low sensitivity. -/
theorem DecidableInFewQueries.sensitivity_le {property : Set BoolFun} (few : DecidableInFewQueries property) :
    ∃ c, ∀ (h : BoolFun) (s : ℕ), h.HasSize s → sensitivity property h ≤ poly c s := by
  classical
  obtain ⟨S, c, rounds, -, -, correct⟩ := few
  obtain ⟨d, -, le⟩ := (show PTime enc fun s : ℕ => poly c (2 * s) by ptime).pbound.exists_le_poly (t := fun s => s) 0
  refine ⟨d, fun h s small => le_trans ?_ (le s)⟩
  let asked (i : ℕ) : Str h.inputs := fun t => (S.query (h.inputs, 2 * s) (S.answers h.onString (h.inputs, 2 * s) i)).getD t 0
  have unnoticed (x : Str h.inputs) (never : ∀ i < poly c (2 * s), asked i ≠ x) : h.flip x ∈ property ↔ h ∈ property := by
    have same := answers_congr S (O := h.onString) (O' := (h.flip x).onString) (h.inputs, 2 * s) _ fun i lt =>
      Function.update_of_ne (never i lt) _ _
    rw [← correct _ _ (small.flip x), ← correct h (2 * s) (small.mono (by omega))]
    simp only [OracleAlgorithm.run, show (h.flip x).inputs = h.inputs from rfl, rounds, same]
  rw [sensitivity, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_le_card (t := (Finset.range (poly c (2 * s))).image asked) fun x sensitive => ?_).trans
    (Finset.card_image_le.trans (by simp))
  by_contra never
  exact (Finset.mem_filter.1 sensitive).2 (unnoticed x (by simpa using never))

end BlackBoxHypothesis
