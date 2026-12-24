import ParityInterpolation.Games.Constants

/-!
# All the levels (Proposition 6.3)

Level 0 solves one move. Each further level doubles the depth, raises the quotas, and merges two lists.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity

variable {V Λ : Type} [DecidableEq V] [DecidableEq Λ] {G : Arena V} {d i s m : ℕ}

/-! ## One move -/

/-- Unless Alice can force a won leaf, the short list has the labels of the children that are not won. -/
def oneMove (d : ℕ) (G : Arena V) : Solver V (Fin (d + 2)) Λ := fun I =>
  let labels (c : Bool) := if G.child I.root c ∈ I.won then ∅ else I.labels (G.child I.root c)
  if (if G.owner I.root = true then ∃ c, G.child I.root c ∈ I.won else ∀ c, G.child I.root c ∈ I.won) then none
  else some fun k => if k.val = 0 then labels false ∪ labels true else ∅

omit [DecidableEq V] in
/-- What the two players can force, they can force together. -/
theorem Arena.Forces.meet {u : V} {P Q : V → Prop} (hP : G.Forces true u P) (hQ : G.Forces false u Q) :
    ∃ c, P (G.child u c) ∧ Q (G.child u c) := by
  unfold Forces at hP hQ
  cases h : G.owner u <;> simp only [h, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at hP hQ
  exacts [hQ.imp fun c h => ⟨hP c, h⟩, hP.imp fun c h => ⟨h, hQ c⟩]

omit [DecidableEq V] in
theorem Arena.forces_not {u : V} {P : V → Prop} (h : ¬G.Forces true u P) : G.Forces false u (¬P ·) := by
  unfold Forces at h ⊢
  cases owner : G.owner u <;> simp only [owner, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h ⊢
  exacts [not_forall.1 h, not_exists.1 h]

theorem oneMove_solves (hd : 2 ≤ d) (ρ : ℝ) :
    Solves G s 1 (fun k : Fin (d + 2) => quota ρ k) (listLength d 0 ·) (oneMove (Λ := Λ) d G) where
  won {I} _ eq bob := by
    have alice : G.Forces true I.root (· ∈ I.won) := by_contra fun no => nomatch (ite_eq_right no).symm.trans eq
    obtain ⟨c, won, notWon⟩ := alice.meet bob.forces
    exact notWon won
  length {I _} hI eq k := by
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 eq
    have each (p) : ∑ l ∈ if p ∈ I.won then ∅ else I.labels p, I.weight l ≤ 1 := by
      split_ifs with won
      exacts [zero_le_one, hI.leaf p won]
    by_cases short : k.val = 0
    · have two : (2 : ℚ) ≤ shortLength d := by exact_mod_cast Nat.le_self_pow (by omega) 2
      simp only [listLength, ite_eq_left short, pow_one]
      exact (sum_union_le hI.nonneg _ _).trans ((add_le_add (each _) (each _)).trans (by linarith))
    · simp only [ite_eq_right short, sum_empty, Nat.cast_nonneg]
  catches {I _ H} _ eq cover := by
    obtain ⟨no, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 eq
    obtain ⟨c, covered, notWon⟩ := cover.forces.meet (G.forces_not (P := (· ∈ I.won)) no)
    obtain ⟨l, inH, onLeaf⟩ := covered.resolve_left notWon
    exact ⟨0, Nat.one_le_cast.2 (card_pos.2 ⟨l, by cases c <;> simp [inH, notWon, onLeaf]⟩)⟩

/-! ## The next level -/

/-- After the quotas are raised, the old short list has the quota `1 + r`. It joins the first long list. -/
def merge (L : Option (Fin (d + 2)) → Finset Λ) (k : Fin (d + 2)) : Finset Λ :=
  if k.val = 0 then L none else L (some k) ∪ if k.val = 1 then L (some 0) else ∅

/-- The lengths after the depth is doubled. -/
def doubledLength (d i k : ℕ) : ℕ := shortLength d ^ 2 * listLength d i k

theorem room_to_double (hd : 2 ≤ d) (f g : ℕ) :
    (d + 2) ^ 3 * (listLength d i f * listLength d i g) ≤ doubledLength d i (f + g) := by
  have grades : (d + 2) ^ 3 ≤ shortLength d ^ 1 := (Nat.pow_le_pow_left (grades_le hd) 3).trans <| by
    rw [← pow_mul, pow_one]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine (Nat.mul_le_mul_right _ grades).trans ?_
  simp only [doubledLength, listLength, ← pow_add]
  refine Nat.pow_le_pow_right shortLength_pos ?_
  rw [Nat.mul_add]
  split_ifs <;> omega

omit [DecidableEq V] in
theorem Solves.merge (hd : 2 ≤ d) {A : Solver V (Option (Fin (d + 2))) Λ}
    (h : Solves G s m (fun g : Option (Fin (d + 2)) => g.elim 1 fun k => quota (baseQuota d (i + 1)) k + (parameters d).r)
      (fun g => g.elim (shortLength d) fun k => shortLength d * doubledLength d i k) A) :
    Solves G s m (fun k : Fin (d + 2) => quota (baseQuota d (i + 1)) k) (listLength d (i + 1) ·) fun I => (A I).map merge where
  won hI eq := h.won hI (Option.map_eq_none_iff.1 eq)
  length {I _} hI eq k := by
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 eq
    unfold ParityInterpolation.merge
    by_cases short : k.val = 0
    · simpa only [listLength, ite_eq_left short, pow_one, Option.elim_none] using h.length hI hL none
    have old : ∑ l ∈ if k.val = 1 then L (some 0) else ∅, I.weight l ≤ (shortLength d * doubledLength d i 0 : ℕ) := by
      split_ifs
      exacts [h.length hI hL (some 0), Nat.cast_nonneg _]
    rw [ite_eq_right short]
    refine (sum_union_le hI.nonneg _ _).trans ((add_le_add (h.length hI hL (some k)) old).trans ?_)
    rw [← Nat.cast_add, Nat.cast_le]
    simp only [Option.elim_some, doubledLength, listLength, ite_eq_right short, ite_true]
    have two : 2 ≤ shortLength d := Nat.le_self_pow (by omega) 2
    generalize shortLength d = c at two ⊢
    calc _ = c ^ (6 * i * k + 3) + c ^ 4 := by ring
      _ ≤ c ^ (6 * i * k + 4) + c ^ (6 * i * k + 4) := by gcongr <;> omega
      _ ≤ c ^ (6 * i * k + 4) * c := by rw [← mul_two]; gcongr
      _ ≤ _ := Nat.pow_le_pow_right (i := 6 * i * k + 4 + 1) (by omega) (by rw [Nat.mul_succ 6, Nat.add_mul]; omega)
  catches {_ _ H} hI eq cover := by
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 eq
    obtain ⟨g, caught⟩ := h.catches hI hL cover
    suffices ∃ k : Fin (d + 2), L g ⊆ ParityInterpolation.merge L k ∧
        quota (baseQuota d (i + 1)) k ≤ g.elim 1 fun k => quota (baseQuota d (i + 1)) k + (parameters d).r from
      this.imp fun k ⟨sub, le⟩ => (le.trans caught).trans (Nat.cast_le.2 (card_le_card (inter_subset_inter_left sub)))
    obtain _ | k := g
    · exact ⟨0, Subset.rfl, le_rfl⟩
    by_cases short : k = 0
    · refine ⟨1, by simp [ParityInterpolation.merge, short], ?_⟩
      have := baseQuota_le (i := i + 1) hd
      simp only [quota, short, Fin.val_one, Option.elim_some, Fin.val_zero, one_ne_zero, ite_true, ite_false]
      linarith
    · exact ⟨k, by simp [ParityInterpolation.merge, short], le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

variable [Fintype V]

/-- The algorithm of level `i + 1`, given that of level `i`. The labels are the numbers below `n`. -/
def nextLevel (d i : ℕ) (A : ∀ n, Solver V (Fin (d + 2)) (Fin n)) (n : ℕ) : Solver V (Fin (d + 2)) (Fin n) := fun I =>
  let doubled := doubleDepth (fun k => listLength d i k.val) (A n) (renamed finProdFinEquiv (A (n * (d + 2))))
  (raiseQuotas (parameters d) (fun k => doubledLength d i k.val) doubled I).map merge

/-- The paper's algorithm `𝒜ᵢ`. -/
def level (d : ℕ) (G : Arena V) : ℕ → ∀ n, Solver V (Fin (d + 2)) (Fin n)
  | 0 => fun _ => oneMove d G
  | i + 1 => nextLevel d i (level d G i)

/-- **Proposition 6.3,** without the running time. Level `i` solves the instances of depth `2 ^ i` with the grades of
level `i`. -/
theorem level_solves (hd : 2 ≤ d) (hi : i ≤ d) {n : ℕ} (labels : n * (d + 2) ^ i ≤ (parameters d).N) :
    Solves G (2 ^ d) (2 ^ i) (fun k : Fin (d + 2) => quota (baseQuota d i) k) (listLength d i ·) (level d G i n) := by
  induction i generalizing n with
  | zero => exact oneMove_solves hd _
  | succ i ih =>
    have upperLabels : n * (d + 2) * (d + 2) ^ i ≤ (parameters d).N := by rwa [mul_assoc, ← pow_succ']
    have lower := ih (n := n) (by omega) ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))).trans upperLabels)
    have upper := (ih (by omega) upperLabels).renamed finProdFinEquiv
    have doubled := lower.doubleDepth (T' := (doubledLength d i ·)) upper (quotas_suffice hd hi) (fun _ => listLength_pos)
      fun f g k eq => eq ▸ room_to_double hd f g
    rw [← baseQuota_succ, ← two_mul, ← pow_succ'] at doubled
    exact .merge hd <| doubled.raiseQuotas (by simpa using parameters_suffice hd)
      (fun _ => Nat.mul_pos (Nat.pow_pos shortLength_pos) listLength_pos)
      ((Fintype.card_fin n).trans_le ((Nat.le_mul_of_pos_right _ (by positivity)).trans labels))
      fun _ => quota_pos hd hi

end ParityInterpolation
