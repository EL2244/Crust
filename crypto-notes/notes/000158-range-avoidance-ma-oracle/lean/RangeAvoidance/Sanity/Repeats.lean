import RangeAvoidance.Oracles.Machines

/-!
# The oracle may change its mind (Lemma 6.4(a))

In the statements an oracle is a function, so it answers a borderline question in the same way each time. Nothing is lost
if it may instead choose each answer during the run. The algorithm just sticks to the first answer that it got.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Repeats

variable {X Y : Type} (M : OracleAlgorithm X (List Bool) Bool Y) (x : X)

/-- The first round in which the question that follows the answers `u` is asked. -/
def earliest (u : List Bool) : ℕ :=
  Nat.find (⟨u.length, by rw [List.take_length]⟩ : ∃ j, M.query x (u.take j) = M.query x u)

/-- The first `k` answers that the algorithm uses when it is given the answers `l`. -/
def used (l : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => used l k ++ [l.getD (earliest M x (used l k)) false]

variable {M x} {l : List Bool} {j k : ℕ}

theorem earliest_le (u : List Bool) : earliest M x u ≤ u.length := Nat.find_min' _ (by rw [List.take_length])

theorem length_used : (used M x l k).length = k := by induction k <;> simp [used, *]

theorem take_used (le : j ≤ k) : (used M x l k).take j = used M x l j := by
  induction le with
  | refl => exact List.take_of_length_le length_used.le
  | step le ih => rw [used, List.take_append_of_le_length (length_used.symm ▸ le), ih]

theorem used_take (le : j ≤ k) : used M x (l.take k) j = used M x l j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have early : earliest M x (used M x l j) < k := ((earliest_le _).trans_eq length_used).trans_lt le
    simp [used, ih (by omega), early]

/-- The answers that are used are those of one consistent oracle. -/
theorem exists_oracle {Q : Problem} (right : ∀ k < l.length, RightAbout Q (M.query x (used M x l k)) (l.getD k false)) :
    ∃ O, Q.SolvedBy O ∧ ∀ k ≤ l.length, M.answers O x k = used M x l k := by
  classical
  let O (q : List Bool) : Bool :=
    if h : ∃ k, k < l.length ∧ M.query x (used M x l k) = q then l.getD (Nat.find h) false else Q.yes.boolIndicator q
  have consistent (q : List Bool) : RightAbout Q q (O q) := by
    dsimp only [O]
    split
    · next h => simpa only [(Nat.find_spec h).2] using right _ (Nat.find_spec h).1
    · exact ⟨(solvedBy_yes Q).1 q, (solvedBy_yes Q).2 q⟩
  have answer (k : ℕ) (lt : k < l.length) : O (M.query x (used M x l k)) = l.getD (earliest M x (used M x l k)) false := by
    have le : earliest M x (used M x l k) ≤ k := (earliest_le _).trans_eq length_used
    obtain ⟨same, first⟩ := (Nat.find_eq_iff _).1 (rfl : earliest M x (used M x l k) = earliest M x (used M x l k))
    rw [take_used le] at same
    exact (dite_eq_left ⟨k, lt, rfl⟩).trans <| congrArg (l.getD · false) <| (Nat.find_eq_iff _).2
      ⟨⟨le.trans_lt lt, same⟩, fun j early h => first j early (by rw [take_used (by omega), h.2])⟩
  refine ⟨O, ⟨fun q => (consistent q).1, fun q => (consistent q).2⟩, fun k le => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [OracleAlgorithm.answers, ih (by omega), answer k le, used]

variable [Coded X] [Coded Y]

theorem ptime_used (hM : M.IsPolyTime) :
    PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => used M p.1 p.2 p.2.length := by
  have := ptime_query hM
  have : PTime (ext (enc : X → Tree) fun _ => List Bool) fun p => earliest M p.1 p.2 :=
    .find _ (by ptime) (PTime.var.length.pbound.of_le fun _ => earliest_le _)
  exact PTime.recursion (σ := fun p : Σ _ : X, List Bool => used M p.1 p.2)
    (fun p _ u => u ++ [p.2.getD (earliest M p.1 u) false]) (fun _ _ => rfl)
    (.length_le PTime.var.length.pbound (.const Bool)) (fun _ _ le => length_used.trans_le le) PTime.var.length .nil (by ptime)

end Repeats

open Repeats

variable {X Y : Type} [Coded X] [Coded Y]

/-- Every algorithm has a version whose output, after any right answers, is the output with some consistent oracle. -/
theorem exists_steadfast {M : OracleAlgorithm X (List Bool) Bool Y} (hM : M.IsPolyTime) :
    ∃ M' : OracleAlgorithm X (List Bool) Bool Y, M'.IsPolyTime ∧ ∀ (Q : Problem) x l, l.length = M'.rounds x →
      Dialogue (fun u => RightAbout Q (M'.query x u)) l → ∃ O, Q.SolvedBy O ∧ M'.output x l = M.run O x := by
  refine ⟨⟨M.rounds, fun x l => M.query x (used M x l l.length), fun x l => M.output x (used M x l l.length)⟩,
    isPolyTime_of_ptime hM.rounds.ptime ((ptime_query hM).substAlong (f := M.query) Sigma.fst ptree_ext (ptime_used hM))
      ((ptime_output hM).substAlong (f := M.output) Sigma.fst ptree_ext (ptime_used hM)), fun Q x l len dialogue => ?_⟩
  obtain ⟨O, consistent, same⟩ := exists_oracle (M := M) (x := x) (l := l) (Q := Q) fun k lt => by
    simpa [List.length_take_of_le lt.le, used_take le_rfl, lt, -List.length_take] using dialogue k lt
  exact ⟨O, consistent, congrArg (M.output x) ((same _ le_rfl).symm.trans (congrArg _ len))⟩

/-- **Lemma 6.4(a).** A function of `FP ^ C` is computed even if each answer outside the promise depends on the run so far. -/
theorem InFP.any_answers {C : Set Problem} {f : X → Y} (h : InFP C f) :
    ∃ Q ∈ C, ∃ M : OracleAlgorithm X (List Bool) Bool Y, M.IsPolyTime ∧ ∀ x (l : List Bool), l.length = M.rounds x →
      (∀ k (_ : k < l.length), RightAbout Q (M.query x (l.take k)) l[k]) → M.output x l = f x := by
  obtain ⟨Q, hQ, M, hM, run⟩ := h
  obtain ⟨M', hM', some⟩ := exists_steadfast hM
  refine ⟨Q, hQ, M', hM', fun x l len right => ?_⟩
  obtain ⟨O, consistent, eq⟩ := some Q x l len right
  rw [eq, run O consistent]

/-- The same for `E ^ C`. -/
theorem ELoose_any_answers {C : Set Problem} {L : Lang} (h : L ∈ ELoose C) :
    ∃ Q ∈ C, ∃ M : OracleAlgorithm (List Bool × ℕ) (List Bool) Bool Bool, M.IsPolyTime ∧ ∀ (x l : List Bool),
      l.length = M.rounds (x, 2 ^ x.length) → (∀ k (_ : k < l.length), RightAbout Q (M.query (x, 2 ^ x.length) (l.take k)) l[k]) →
        M.output (x, 2 ^ x.length) l = L.boolIndicator x := by
  obtain ⟨Q, hQ, M, hM, run⟩ := h
  obtain ⟨M', hM', some⟩ := exists_steadfast hM
  refine ⟨Q, hQ, M', hM', fun x l len right => ?_⟩
  obtain ⟨O, consistent, eq⟩ := some Q _ l len right
  rw [eq, run O consistent]

end RangeAvoidance
