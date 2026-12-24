import Mathlib
import Shared.ProofSystems.Resolution
import Shared.ProofSystems.Expansion
/-!
# Expanding formulas need wide refutations

The argument of Ben-Sasson and Wigderson. A clause mentions every boundary variable of a minimal set of constraints that
implies it. So a narrow line that follows from `r` constraints follows from `r / 2` of them, and this is inherited along a
narrow refutation, all the way to the empty clause.

`exists_wide_line_of_constraints` is the general statement, and `exists_wide_line` takes the clauses as the constraints.
-/
namespace ProofSystems.Resolution
variable {V ι : Type} [DecidableEq V]

/-- The variable `v` can repair one constraint of `R`: wherever the other constraints hold, some value of `v` makes them all
hold. -/
def Repairs (holds : ι → (V → Bool) → Prop) (R : Finset ι) (v : V) : Prop :=
  ∃ i ∈ R, ∀ x, (∀ j ∈ R, j ≠ i → holds j x) → ∃ b, ∀ j ∈ R, holds j (Function.update x v b)

theorem holds_update {C : Clause V} {v : V} (hv : v ∉ C.vars) (x : V → Bool) (b : Bool) :
    C.Holds (Function.update x v b) ↔ C.Holds x :=
  exists_congr fun l => and_congr_right fun hl => by
    rw [Function.update_of_ne]
    rintro rfl
    exact hv (List.mem_toFinset.2 (List.mem_map_of_mem hl))

/-- A minimal set of constraints that implies `C` can be repaired only by variables of `C`. -/
theorem exists_minimal (holds : ι → (V → Bool) → Prop) (C : Clause V) (R : Finset ι)
    (h : ∀ x, (∀ i ∈ R, holds i x) → C.Holds x) :
    ∃ R' ⊆ R, (∀ x, (∀ i ∈ R', holds i x) → C.Holds x) ∧ ∀ v, Repairs holds R' v → v ∈ C.vars := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    by_cases done : ∀ v, Repairs holds R v → v ∈ C.vars
    · exact ⟨R, Finset.Subset.refl _, h, done⟩
    obtain ⟨v, ⟨i, hi, repair⟩, hv⟩ : ∃ v, Repairs holds R v ∧ v ∉ C.vars := by simpa using done
    obtain ⟨R', hs, hR'⟩ := ih (R.erase i) (Finset.erase_ssubset hi) fun x hx => by
      obtain ⟨b, hb⟩ := repair x fun j hj hne => hx j (Finset.mem_erase.2 ⟨hne, hj⟩)
      exact (holds_update hv x b).1 (h _ hb)
    exact ⟨R', hs.trans (Finset.erase_subset _ _), hR'⟩

/-- Suppose that each clause of `Φ` follows from one constraint in `I`, and that any `s ≤ r` of these constraints can be
repaired by at least `c s` variables. Then every refutation of `Φ` has a line with more than `c r / 2` literals. -/
theorem exists_wide_line_of_constraints {Φ lines : CNF V} (holds : ι → (V → Bool) → Prop) (I : Finset ι) {r c : ℝ}
    (hr : 1 ≤ r) (hc : 0 < c) (clauses : ∀ C ∈ Φ, ∃ i ∈ I, ∀ x, holds i x → C.Holds x)
    (expands : ∀ R ⊆ I, (R.card : ℝ) ≤ r → ∃ B : Finset V, c * R.card ≤ B.card ∧ ∀ v ∈ B, Repairs holds R v)
    (h : Refutation Φ lines) : ∃ C ∈ lines, c * r / 2 < C.length := by
  classical
  by_contra narrow
  replace narrow : ∀ C ∈ lines, (C.length : ℝ) ≤ c * r / 2 := fun C hC => not_lt.1 fun h => narrow ⟨C, hC, h⟩
  let Cheap (C : Clause V) := ∃ R ⊆ I, c * R.card ≤ C.length ∧ ∀ x, (∀ i ∈ R, holds i x) → C.Holds x
  have shrink (C : Clause V) (R) (hI : R ⊆ I) (hR : (R.card : ℝ) ≤ r) (h : ∀ x, (∀ i ∈ R, holds i x) → C.Holds x) :
      Cheap C := by
    obtain ⟨R', hs, himp, hvars⟩ := exists_minimal holds C R h
    obtain ⟨B, hB, hrep⟩ := expands R' (hs.trans hI) ((Nat.cast_le.2 (Finset.card_le_card hs)).trans hR)
    have : B.card ≤ C.length := (Finset.card_le_card fun v hv => hvars v (hrep v hv)).trans
      ((List.toFinset_card_le _).trans (List.length_map _).le)
    exact ⟨R', hs.trans hI, hB.trans (Nat.cast_le.2 this), himp⟩
  have all : ∀ C ∈ lines, Cheap C := by
    obtain ⟨hd, -⟩ := h
    induction hd with
    | nil => simp
    | @cons earlier premises C _ hstep hsub ih =>
      have narrow := (List.forall_mem_cons.1 narrow).2
      refine List.forall_mem_cons.2 ⟨?_, ih narrow⟩
      have two (A B : Clause V) (hA : A ∈ premises) (hB : B ∈ premises) (h : ∀ x, A.Holds x → B.Holds x → C.Holds x) :
          Cheap C := by
        obtain ⟨R, hRI, hR, iR⟩ := ih narrow A (hsub hA)
        obtain ⟨S, hSI, hS, iS⟩ := ih narrow B (hsub hB)
        refine shrink C (R ∪ S) (Finset.union_subset hRI hSI) ?_ fun x hx =>
          h x (iR x fun i hi => hx i (by simp [hi])) (iS x fun i hi => hx i (by simp [hi]))
        have : ((R ∪ S).card : ℝ) ≤ R.card + S.card := by exact_mod_cast Finset.card_union_le R S
        refine this.trans (le_of_mul_le_mul_left ?_ hc)
        linarith [narrow A (hsub hA), narrow B (hsub hB)]
      cases hstep with
      | clause hA hs =>
        obtain ⟨i, hi, himp⟩ := clauses _ hA
        exact shrink C {i} (by simpa) (by simpa) fun x hx => (himp x (hx i (by simp))).imp fun l hl => ⟨hs hl.1, hl.2⟩
      | @weaken A _ hs => exact two A A (by simp) (by simp) fun x _ ⟨l, hl, e⟩ => ⟨l, hs hl, e⟩
      | @resolve A B _ v hA hB =>
        refine two A B (by simp) (by simp) fun x ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ?_
        rcases List.mem_cons.1 (hA ha) with rfl | ha
        · rcases List.mem_cons.1 (hB hb) with rfl | hb
          · exact Bool.noConfusion (ea.symm.trans eb)
          · exact ⟨b, hb, eb⟩
        · exact ⟨a, ha, ea⟩
  obtain ⟨R, -, hR, himp⟩ := all [] h.2
  obtain rfl : R = ∅ := by
    have : (R.card : ℝ) ≤ 0 := le_of_mul_le_mul_left (by simpa using hR) hc
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 (by exact_mod_cast this))
  obtain ⟨l, hl, -⟩ := himp (fun _ => false) (by simp)
  cases hl

/-- A boundary variable repairs the one clause in which it occurs. -/
theorem repairs_of_mem_boundary {R : CNF V} {v : V} (hv : v ∈ R.boundary) :
    Repairs (fun (C : Clause V) x => C.Holds x) R.toFinset v := by
  have once := (Finset.mem_filter.1 hv).2
  rw [List.countP_eq_length_filter] at once
  obtain ⟨C, hC⟩ := List.length_eq_one_iff.1 once
  have only (D : Clause V) : D ∈ R ∧ v ∈ D.vars ↔ D = C := by
    rw [← List.mem_singleton, ← hC]; simp
  obtain ⟨hCR, hvC⟩ := (only C).2 rfl
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hvC)
  refine ⟨C, List.mem_toFinset.2 hCR, fun x hx => ⟨l.2, fun D hD => ?_⟩⟩
  by_cases e : D = C
  · exact ⟨l, e ▸ hl, by simp⟩
  · exact (holds_update (fun h => e ((only D).1 ⟨List.mem_toFinset.1 hD, h⟩)) x _).2 (hx D hD e)

/-- **Ben-Sasson and Wigderson.** If any `s ≤ r` clauses have at least `c s` boundary variables, then every refutation has a
line with more than `c r / 2` literals. -/
theorem exists_wide_line {Φ lines : CNF V} {r c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) (hΦ : Φ.BoundaryExpands r c)
    (h : Refutation Φ lines) : ∃ C ∈ lines, c * r / 2 < C.length := by
  refine exists_wide_line_of_constraints (fun (C : Clause V) x => C.Holds x) Φ.toFinset hr hc
    (fun C hC => ⟨C, List.mem_toFinset.2 hC, fun _ h => h⟩) (fun R hR hcard => ?_) h
  obtain ⟨L, hsub, hnodup, rfl⟩ : ∃ L : CNF V, L.Sublist Φ ∧ L.Nodup ∧ L.toFinset = R := by
    refine ⟨Φ.dedup.filter (· ∈ R), List.filter_sublist.trans (List.dedup_sublist _),
      (List.nodup_dedup _).sublist List.filter_sublist, Finset.ext fun C => ?_⟩
    simpa using fun hC => List.mem_toFinset.1 (hR hC)
  rw [List.toFinset_card_of_nodup hnodup] at hcard ⊢
  exact ⟨L.boundary, hΦ L hsub hcard, fun v => repairs_of_mem_boundary⟩

end ProofSystems.Resolution
