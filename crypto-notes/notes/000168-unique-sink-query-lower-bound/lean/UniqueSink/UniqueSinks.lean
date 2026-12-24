import UniqueSink.Construction.Runs

/-!
# Every script gives an acyclic unique sink orientation

This is Section 4 of the paper, with the objective function of Section 6.3. Nothing here depends on phases or levels. All
that is asked of a script is that it never writes again on a block that it has found light.

The key is `exists_witness_of_history_lt` (Lemma 4.2): of two vertices with different histories, the one with the larger
history has a witness pointing toward the other. (Our order on histories is the reverse of the paper's.) This gives the
criterion of Szabó and Welzl, and shows that every edge leads to a smaller history, or else to the same target with one
disagreement fewer.
-/

namespace UniqueSink
open Finset

variable {n h : ℕ} {u v z : Vertex n} {i j : Fin n}

/-! ## A criterion for unique sinks -/

@[simp] theorem neighbor_self : neighbor v i i = !v i := Function.update_self ..

theorem neighbor_of_ne (other : j ≠ i) : neighbor v i j = v j := Function.update_of_ne other ..

@[simp] theorem neighbor_neighbor : neighbor (neighbor v i) i = v := by simp [neighbor]

theorem neighbor_ne : neighbor v i ≠ v := fun same => by simpa using congrFun same i

/-- The sinks of a face are its vertices at which no free direction is outgoing. -/
theorem sink_of_face_iff {s : Outmap n} {free : Finset (Fin n)} {w : Vertex n} (hv : v ∈ face free w) :
    (∀ u ∈ face free w, ¬Edge s v u) ↔ ∀ i ∈ free, i ∉ s v := by
  refine ⟨fun sink i hi out => sink (neighbor v i) (fun j hj => ?_) ⟨i, out, rfl⟩, ?_⟩
  · rw [neighbor_of_ne (by rintro rfl; exact hj hi), hv j hj]
  · rintro sink _ hu ⟨i, out, rfl⟩
    have fixed : i ∉ free := fun hi => sink i hi out
    simpa using (hu i fixed).trans (hv i fixed).symm

/-- **The criterion of Szabó and Welzl.** It is enough that any two vertices differ in a direction that is outgoing at
exactly one of them. -/
theorem isUniqueSinkOrientation_of_criterion {s : Outmap n}
    (criterion : ∀ u v, u ≠ v → ∃ i, u i ≠ v i ∧ (i ∈ s v ↔ i ∉ s u)) : IsUniqueSinkOrientation s where
  one_direction v i := by
    obtain ⟨j, differ, once⟩ := criterion (neighbor v i) v neighbor_ne
    obtain rfl : j = i := by_contra fun other => differ (neighbor_of_ne other)
    exact once
  unique_sink free w := by
    -- A vertex is determined by its face and its outgoing directions within that face, so every such pair occurs.
    let label (v : Vertex n) : Vertex n := fun i => if i ∈ free then i ∈ s v else v i
    have injective : label.Injective := fun u v same => by_contra fun ne => by
      obtain ⟨i, differ, once⟩ := criterion u v ne
      have := congrFun same i
      by_cases hi : i ∈ free <;> simp [label, hi, once, differ] at this
    refine (existsUnique_congr fun v => ?_).1
      ((Finite.injective_iff_bijective.1 injective).existsUnique fun i => if i ∈ free then false else w i)
    rw [and_congr_right sink_of_face_iff, funext_iff]
    refine (forall_congr' fun i => ?_).trans forall_and
    by_cases hi : i ∈ free <;> simp [label, hi]

/-! ## The orientation of a script -/

namespace Script

/-- The target of `v` is what its run makes of the zero vector. -/
def target (s : Script n) (h : ℕ) (v : Vertex n) : Vertex n := result (run h v s []) fun _ => false

/-- **Definition 3.3.** The outgoing edges of a vertex are those that lead toward its target. -/
def outmap (s : Script n) (h : ℕ) : Outmap n := fun v => {i | s.target h v i ≠ v i}

theorem mem_outmap {s : Script n} : i ∈ s.outmap h v ↔ s.target h v i ≠ v i := by simp [outmap]

end Script

variable {s : Script n} {sets : List (Block n)}

/-- Of the witnesses of `v` that survive in a witness set, one agrees with any vertex `u` for which the set is light. -/
theorem exists_witness_of_light {S : Block n} (s : Script n) (hS : S ∈ sets) (written : S.IsIn z) (heavy : S.Heavy h v)
    (light : ¬S.Heavy h u) : ∃ i ∈ S.coords, u i ≠ v i ∧ S.bits i = u i ∧ result (run h v s sets) z i = u i := by
  obtain ⟨i, lasts, agrees⟩ := not_subset.1 fun sub => light (le_trans (survives_run s hS heavy) (card_le_card sub))
  obtain ⟨inS, disagrees⟩ := Block.mem_witnesses.1 (mem_persistent.1 lasts).1
  replace agrees : S.bits i = u i := by simpa [inS] using agrees
  have final := result_ne_of_persistent (z := z) lasts fun _ => written inS ▸ disagrees
  exact ⟨i, inS, agrees ▸ disagrees, agrees, by rw [← agrees, Bool.eq_not_of_ne final, Bool.eq_not_of_ne disagrees]⟩

/-- **Lemma 4.2.** If `u` has the smaller history, then in some coordinate where the two vertices differ, both targets
agree with `u`. -/
theorem exists_witness_of_history_lt (keeps : s.KeepsLightBlocks) (written : ∀ S ∈ sets, S.IsIn z)
    (lt : history (run h u s sets) < history (run h v s sets)) :
    ∃ i, u i ≠ v i ∧ result (run h u s sets) z i = u i ∧ result (run h v s sets) z i = u i := by
  induction s generalizing sets z with
  | halt => exact absurd lt (List.not_lt_nil _)
  | block B next ih =>
    have hv : Allowed h v sets B := by_contra fun refused => by simp [run_of_refused refused] at lt
    by_cases hu : Allowed h u sets B
    · rw [run_of_allowed hu rfl, run_of_allowed hv rfl, history_cons, history_cons, List.cons_lt_cons_iff] at lt
      rcases lt with parted | ⟨same, lt⟩
      · -- The runs part at a test. The block is light for `u`, which keeps it, and is a witness set for `v`.
        obtain ⟨light, heavy⟩ := Bool.lt_iff.1 parted
        rw [run_of_allowed hu light, run_of_allowed hv heavy]
        obtain ⟨i, inB, differ, agrees, final⟩ := exists_witness_of_light (sets := afterWrite sets B true) (next true)
          List.mem_cons_self (B.isIn_write z) (of_decide_eq_true heavy) (of_decide_eq_false light)
        refine ⟨i, differ, ?_, final⟩
        rw [result_cons, result_of_not_writes (keeps.1.not_writes (by simpa using inB)), B.isIn_write z inB, agrees]
      · dsimp only at same
        rw [same] at lt
        rw [run_of_allowed hu same, run_of_allowed hv rfl]
        exact ih _ (keeps.2 _) (isIn_afterWrite written B _) lt
    · -- The runs part at a write. What it would leave of some witness set is light for `u`, and is a witness set for `v`.
      rw [run_of_refused hu, run_of_allowed hv rfl]
      obtain ⟨S, hS, light⟩ : ∃ S ∈ sets, ¬(B.leaves S).Heavy h u := by simpa [Allowed] using hu
      obtain ⟨i, inS, differ, agrees, final⟩ := exists_witness_of_light (next _)
        (leaves_mem_afterWrite hS B (B.Heavy h v)) ((written S hS).leaves_write B) (hv S hS) light
      exact ⟨i, differ, ((written S hS).leaves B inS).trans agrees, final⟩

namespace Script.KeepsLightBlocks
variable (keeps : s.KeepsLightBlocks)
include keeps

/-- Any two vertices differ in a coordinate where their targets agree. -/
theorem exists_targets_agree (h : ℕ) (ne : u ≠ v) : ∃ i, u i ≠ v i ∧ s.target h u i = s.target h v i := by
  rcases lt_trichotomy (history (run h u s [])) (history (run h v s [])) with lt | same | lt
  · obtain ⟨i, differ, hu, hv⟩ := exists_witness_of_history_lt (z := fun _ => false) keeps (List.forall_mem_nil _) lt
    exact ⟨i, differ, hu.trans hv.symm⟩
  · obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
    exact ⟨i, differ, by rw [target, run_eq_of_history_eq same, target]⟩
  · obtain ⟨i, differ, hv, hu⟩ := exists_witness_of_history_lt (z := fun _ => false) keeps (List.forall_mem_nil _) lt
    exact ⟨i, differ.symm, hu.trans hv.symm⟩

/-- **Proposition 4.3.** -/
theorem isUniqueSinkOrientation (h : ℕ) : IsUniqueSinkOrientation (s.outmap h) :=
  isUniqueSinkOrientation_of_criterion fun u v ne => by
    obtain ⟨i, differ, agree⟩ := keeps.exists_targets_agree h ne
    refine ⟨i, differ, ?_⟩
    rw [mem_outmap, mem_outmap, agree, Bool.eq_not_of_ne differ]
    cases s.target h v i <;> cases v i <;> decide

/-- **Proposition 4.4.** Along an edge, either the history decreases, or it stays and one outgoing edge is gone. -/
theorem progress (out : i ∈ s.outmap h v) :
    history (run h (neighbor v i) s []) < history (run h v s []) ∨
      history (run h (neighbor v i) s []) = history (run h v s []) ∧ s.outmap h (neighbor v i) = (s.outmap h v).erase i := by
  rw [mem_outmap] at out
  rcases lt_trichotomy (history (run h (neighbor v i) s [])) (history (run h v s [])) with lt | same | lt
  · exact .inl lt
  · have targets : s.target h (neighbor v i) = s.target h v := by rw [target, run_eq_of_history_eq same, target]
    refine .inr ⟨same, Finset.ext fun j => ?_⟩
    rw [mem_erase, mem_outmap, mem_outmap, targets]
    by_cases hj : j = i
    · simp [hj, Bool.eq_not_of_ne out]
    · simp [neighbor_of_ne hj, hj]
  · obtain ⟨j, differ, hv, -⟩ := exists_witness_of_history_lt (z := fun _ => false) keeps (List.forall_mem_nil _) lt
    obtain rfl : j = i := by_contra fun other => differ (neighbor_of_ne other).symm
    exact absurd hv out

/-- So there is no directed cycle. -/
theorem isAcyclic (h : ℕ) : IsAcyclic (s.outmap h) := by
  let rank (v : Vertex n) := toLex (history (run h v s []), #(s.outmap h v))
  have edge (v u) : Edge (s.outmap h) v u → rank v > rank u := by
    rintro ⟨i, out, rfl⟩
    exact Prod.Lex.toLex_lt_toLex.2
      ((keeps.progress out).imp_right fun ⟨same, fewer⟩ => ⟨same, fewer ▸ card_erase_lt_of_mem out⟩)
  exact fun v cycle => lt_irrefl (rank v) (Relation.transGen_minimal (r' := InvImage (· > ·) rank) edge v v cycle)

end Script.KeepsLightBlocks

/-! ## The objective function -/

/-- The position of a binary string, in lexicographic order, among the strings of length below `d`. -/
def position : (d : ℕ) → List Bool → ℕ
  | d + 1, o :: σ => (if o then 2 ^ d else 1) + position d σ
  | _, _ => 0

theorem position_lt {d : ℕ} {σ : List Bool} (short : σ.length < d) : position d σ + 1 < 2 ^ d := by
  induction d generalizing σ with
  | zero => omega
  | succ d ih =>
    have := Nat.two_pow_pos d
    cases σ with
    | nil => show 0 + 1 < _; omega
    | cons o σ =>
      have := ih (Nat.lt_of_succ_lt_succ short)
      rw [position]
      split <;> omega

theorem position_lt_position {d : ℕ} {σ σ' : List Bool} (short : σ.length < d) (lt : σ < σ') :
    position d σ < position d σ' := by
  induction d generalizing σ σ' with
  | zero => omega
  | succ d ih =>
    have := Nat.two_pow_pos d
    match σ, σ' with
    | _, [] => exact absurd lt (List.not_lt_nil _)
    | [], o :: σ' => show 0 < _; rw [position]; split <;> omega
    | o :: σ, o' :: σ' =>
      replace short : σ.length < d := Nat.lt_of_succ_lt_succ short
      rcases List.cons_lt_cons_iff.1 lt with first | ⟨rfl, rest⟩
      · obtain ⟨rfl, rfl⟩ := Bool.lt_iff.1 first
        have := position_lt short
        show 1 + position d σ < 2 ^ d + position d σ'
        omega
      · exact Nat.add_lt_add_left (ih short rest) _

/-- A set of directions, read as a binary number. -/
def number (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

private theorem number_eq (S : Finset (Fin n)) : number S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by simp [number]

theorem number_lt (S : Finset (Fin n)) : number S < 2 ^ n := number_eq S ▸ Nat.geomSum_lt le_rfl (by simp)

theorem number_injective : (number (n := n)).Injective := fun S T same =>
  map_injective Fin.valEmbedding (geomSum_injective le_rfl (by rwa [number_eq, number_eq] at same))

namespace Script

/-- The objective function ranks the vertices first by history, and then by their disagreements with the target. -/
def value (s : Script n) (h : ℕ) (v : Vertex n) : ℕ := 2 ^ n * position n (history (run h v s [])) + number (s.outmap h v)

private theorem value_lt_of_position_lt {m : ℕ} (lt : position n (history (run h v s [])) < m) : s.value h v < 2 ^ n * m :=
  (Nat.add_lt_add_left (number_lt _) _).trans_le (Nat.mul_le_mul_left (2 ^ n) lt)

variable (shallow : s.depth < n)
include shallow

theorem value_lt (h : ℕ) (v : Vertex n) : s.value h v < 4 ^ n := by
  rw [show 4 ^ n = 2 ^ n * 2 ^ n from Nat.mul_pow 2 2 n]
  exact value_lt_of_position_lt (Nat.lt_of_succ_lt (position_lt ((length_history_le s []).trans_lt shallow)))

theorem value_lt_value (lt : history (run h u s []) < history (run h v s [])) : s.value h u < s.value h v :=
  (value_lt_of_position_lt (position_lt_position ((length_history_le s []).trans_lt shallow) lt)).trans_le
    (Nat.le_add_right _ _)

theorem value_injective (h : ℕ) : (s.value h).Injective := by
  intro u v equal
  rcases lt_trichotomy (history (run h u s [])) (history (run h v s [])) with lt | same | lt
  · exact absurd equal (value_lt_value shallow lt).ne
  · have targets : s.target h u = s.target h v := by rw [target, run_eq_of_history_eq same, target]
    rw [value, value, same, Nat.add_right_inj] at equal
    funext i
    have := Finset.ext_iff.1 (number_injective equal) i
    rw [mem_outmap, mem_outmap, targets] at this
    revert this
    cases s.target h v i <;> cases u i <;> cases v i <;> decide
  · exact absurd equal (value_lt_value shallow lt).ne'

/-- The objective function induces the orientation. -/
theorem descent_value (keeps : s.KeepsLightBlocks) (h : ℕ) : descent (s.value h) = s.outmap h := by
  have downhill {v i} (out : i ∈ s.outmap h v) : s.value h (neighbor v i) < s.value h v := by
    rcases keeps.progress out with lt | ⟨same, fewer⟩
    · exact value_lt_value shallow lt
    · rw [value, value, same, fewer, Nat.add_lt_add_iff_left, number, number, ← add_sum_erase _ _ out]
      exact Nat.lt_add_of_pos_left (Nat.two_pow_pos _)
  funext v
  ext i
  refine ⟨fun lower => ?_, fun out => mem_filter.2 ⟨mem_univ _, downhill out⟩⟩
  refine ((keeps.isUniqueSinkOrientation h).one_direction v i).2 fun back => (mem_filter.1 lower).2.asymm ?_
  simpa using downhill back

theorem isCompletelyUnimodal (keeps : s.KeepsLightBlocks) (h : ℕ) : IsCompletelyUnimodal (s.value h) :=
  ⟨value_injective shallow h, (descent_value shallow keeps h).symm ▸ keeps.isUniqueSinkOrientation h⟩

end Script
end UniqueSink
