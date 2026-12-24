import ParityInterpolation.Interpolation
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Boolean.Compose

/-!
# Interpolants (the end of Section 5)

Number the `m` variables of `A` and `B` consecutively, and give the number `m` to any others that occur in the lines. Discard
the clauses that the refutation does not use, and write each line with at most `m + 2` equations. What is left has length
polynomial in `S` and `m`. Build it into the algorithm of Theorem 1.1, and turn the algorithm into a circuit.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity ProofSystems

/-- At most `S` clauses, each of at most `m + 2` equations with at most `m + 1` terms, in the variables up to `m`. -/
def IsShort (S m : ℕ) (Φ : List (LinearClause ℕ)) : Prop :=
  Φ.length ≤ S ∧ ∀ C ∈ Φ, C.length ≤ m + 2 ∧ ∀ e ∈ C, e.1.length ≤ m + 1 ∧ ∀ v ∈ e.1, v ≤ m

/-- A refutation whose length is polynomial in `S` and `m`, with `n` shared variables. -/
structure ShortRefutation where
  (S m n : ℕ)
  (A B lines : List (LinearClause ℕ))
  n_le : n ≤ m
  short : IsShort S m A ∧ IsShort S m B ∧ IsShort S m lines
  valid : ∀ x : Fin n → Bool, Dispute.Valid ⟨A, B, lines, List.ofFn x⟩

/-- A short refutation is built into a circuit that names the honest player, if there is one. -/
theorem ShortRefutation.exists_circuit : ∃ c, ∀ R : ShortRefutation, ∃ f : (Fin R.n → Bool) → Bool,
    InSize .binary f (quasipoly c R.S R.m) ∧ ∀ x b, Dispute.Honest ⟨R.A, R.B, R.lines, List.ofFn x⟩ b → f x = b := by
  obtain ⟨liar, fast, lies⟩ := exists_liar
  let e (R : ShortRefutation) := enc ((R.A, R.B, R.lines), R.n, 2 ^ R.S.log2 ^ 8)
  have hn : PTime e (·.n) := PTree.self.snd.fst
  have advice : PTime e fun R => (R.A, R.B, R.lines) := PTree.self.fst
  have time : PTime e fun R => 2 ^ R.S.log2 ^ 8 := PTree.self.snd.snd
  have bits : PTime (ext e fun R => Fin R.n → Bool) fun p => List.ofFn p.2 := by ptime
  have runs := fast.ptime (e := ext e fun R => Fin R.n → Bool) (x := fun p => ⟨_, p.1.valid p.2⟩)
    (advice.fst.weaken.pair (advice.snd.fst.weaken.pair (advice.snd.snd.weaken.pair bits)))
    (time.weaken.pbound.two_pow_of_le fun p => Nat.pow_le_pow_left (by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right p.1.short.2.2.1) 8)
  obtain ⟨size, small, circuit⟩ := PTime.hasCirc (e := e) (X := fun R => Fin R.n → Bool) (f := fun R x => !liar ⟨_, R.valid x⟩)
    runs.boolNot (by ptime) (by ptime)
  -- What is built in has length polynomial in `S` and `m`.
  let e' (R : ShortRefutation) := enc (R.S, R.m, 2 ^ R.S.log2 ^ 8)
  have hS : PBound e' (·.S) := PTime.pbound PTree.self.fst
  have hm : PBound e' (·.m) := PTime.pbound PTree.self.snd.fst
  have time' : PTime e' fun R => 2 ^ R.S.log2 ^ 8 := PTree.self.snd.snd
  obtain ⟨b, hb, le⟩ : SmallIf e' fun R => IsShort R.S R.m := .list hS <| .list (hm.add (.const 2)) <|
    ((SmallIf.list (hm.add (.const 1)) (.le hm)).prod (.of_bounded (P := fun _ _ => True) (.const Bool))).mono
      fun _ _ h => ⟨h, trivial⟩
  have length : PSize e' fun R => ((R.A, R.B, R.lines), R.n, 2 ^ R.S.log2 ^ 8) :=
    .pair (.pair (hb.of_le fun R => le R _ R.short.1)
      (.pair (hb.of_le fun R => le R _ R.short.2.1) (hb.of_le fun R => le R _ R.short.2.2)))
      ((hm.of_le (·.n_le)).size_enc_nat.pair time'.size)
  obtain ⟨c, bound⟩ := exists_quasipoly (small.pull_of_size id length)
  exact ⟨c, fun R => ⟨_, ((circuit R).mono (bound R)).inSize, fun x b honest =>
    Bool.not_eq.2 fun eq => lies ⟨_, R.valid x⟩ (eq ▸ honest)⟩⟩

/-- Any refutation in the variables up to `m` can be made short, and so it has such a circuit too. -/
theorem exists_circuit_of_variables_le : ∃ c, ∀ (n m : ℕ) (A B lines : List (LinearClause ℕ)), n ≤ m →
    (∀ v ∈ variablesOf lines, v ≤ m) → (∀ x : Fin n → Bool, Dispute.Valid ⟨A, B, lines, List.ofFn x⟩) →
    ∃ f : (Fin n → Bool) → Bool,
      InSize .binary f (quasipoly c lines.length m) ∧ ∀ x b, Dispute.Honest ⟨A, B, lines, List.ofFn x⟩ b → f x = b := by
  obtain ⟨c, circuit⟩ := ShortRefutation.exists_circuit
  refine ⟨c, fun n m A B lines n_le below valid => ?_⟩
  rw [variablesOf, List.forall_mem_flatMap] at below
  -- Shorten every line, and keep only the axioms that are lines.
  choose! shorten few short empty fewer same using fun C hC =>
    exists_short_clause C fun v hv => Nat.lt_succ_of_le (below C hC v hv)
  let used (Φ : List (LinearClause ℕ)) := (lines.filter (· ∈ Φ)).map shorten
  have mem_used {Φ C} (inLines : C ∈ lines) (hC : C ∈ Φ) : shorten C ∈ used Φ :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨inLines, decide_eq_true hC⟩)
  have isShort {Φ : List (LinearClause ℕ)} (sub : Φ.Sublist lines) : IsShort lines.length m (Φ.map shorten) :=
    ⟨by simpa using sub.length_le, List.forall_mem_map.2 fun C hC =>
      have hC := sub.subset hC
      ⟨few C hC, fun e he => ⟨short C hC e he, fun v hv => below C hC v (fewer C hC (List.mem_flatMap.2 ⟨e, he, hv⟩))⟩⟩⟩
  have occurs {Φ v} (hv : v ∈ variablesOf (used Φ)) : v ∈ variablesOf Φ := by
    rw [variablesOf, List.flatMap_map] at hv
    obtain ⟨C, hC, hv⟩ := List.mem_flatMap.1 hv
    exact List.mem_flatMap.2 ⟨C, of_decide_eq_true (List.mem_filter.1 hC).2, fewer C (List.mem_filter.1 hC).1 hv⟩
  -- The result is still a refutation.
  obtain ⟨f, size, correct⟩ := circuit
    { S := lines.length, m, n, A := used A, B := used B, lines := lines.map shorten, n_le
      short := ⟨isShort List.filter_sublist, isShort List.filter_sublist, isShort (.refl _)⟩
      valid := fun x => ⟨fun v inA inB => (valid x).shared v (occurs inA) (occurs inB),
        refutation_map (valid x).refutation id same (empty [] (valid x).refutation.2 rfl) fun C inLines hC =>
          List.mem_append.2 ((List.mem_append.1 hC).imp (mem_used inLines) (mem_used inLines))⟩ }
  -- A solution of `A` or `B` satisfies the shortened axioms too.
  have solves {Φ a} (solution : ∀ C ∈ Φ, LinearClause.Holds C a) : ∀ C ∈ used Φ, LinearClause.Holds C a :=
    List.forall_mem_map.2 <| List.forall_mem_filter.2 fun C inLines hC => (same C inLines a).2 (solution C (of_decide_eq_true hC))
  exact ⟨f, size, fun x b ⟨a, ha, solution⟩ => correct x b ⟨a, ha, by cases b <;> exact solves solution⟩⟩

/-- **Every refutation has an interpolant of quasipolynomial size.** -/
theorem interpolants : Interpolants := by
  obtain ⟨c, circuit⟩ := exists_circuit_of_variables_le
  refine ⟨c, fun n A B lines h => ?_⟩
  -- List the variables of `A` and `B`, beginning with those of `x`. These are all that the circuit reads.
  let xs := {v ∈ A.vars ∪ B.vars | v < n}.toList
  let rest := {v ∈ A.vars ∪ B.vars | ¬v < n}.toList
  have mem_xs {v} : v ∈ xs ↔ v ∈ A.vars ∪ B.vars ∧ v < n := mem_toList.trans mem_filter
  have listed (v) (hv : v ∈ A.vars ∪ B.vars) : v ∈ xs ++ rest := by
    simp only [List.mem_append, xs, rest, mem_toList, mem_filter, hv, true_and, em]
  have count : (xs ++ rest).length = #(A.vars ∪ B.vars) := by
    rw [List.length_append, length_toList, length_toList, card_filter_add_card_filter_not]
  obtain ⟨f, size, correct⟩ := circuit xs.length (xs ++ rest).length _ _ (lines.map (renumber (xs ++ rest))) (by simp)
    (by rw [variablesOf_renumber]; exact List.forall_mem_map.2 fun _ _ => List.idxOf_le_length) fun x =>
      numbered_valid listed (fun v hv => mem_xs.2 ⟨inter_subset_union hv, h.shared v hv⟩) h.refutation List.length_ofFn
  rw [List.length_map, count] at size
  let wire (i : Fin xs.length) : Fin n := ⟨xs[i.val], (mem_xs.1 (List.getElem_mem _)).2⟩
  have separates (x : Fin n → Bool) (b : Bool) : SatisfiableAt (if b then A else B) x → f (fun i => x (wire i)) = b := by
    refine fun ⟨a, ha, solution⟩ => correct _ b ?_
    simp only [← ha, wire, List.ofFn_getElem_eq_map]
    exact numbered_honest listed solution
  exact ⟨_, size.rename wire, fun x => ⟨separates x true, separates x false⟩⟩

end ParityInterpolation
