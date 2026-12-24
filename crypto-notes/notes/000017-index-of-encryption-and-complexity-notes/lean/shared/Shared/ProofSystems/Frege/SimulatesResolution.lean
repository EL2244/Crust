import Shared.ProofSystems.Frege.Disjunctions
import Shared.ProofSystems.Resolution.Basic
/-!
# Bounded-depth Frege simulates resolution

In every complete Frege system with 0, ¬ and ∨, a resolution refutation becomes a refutation of constant depth and polynomial
size. In particular every unsatisfiable CNF has a refutation of constant depth, so that lower bounds on their size are not vacuous.
-/
namespace ProofSystems.Frege
open Formula
variable {V : Type} {basis : List Connective} {F : System}

theorem Formula.within_ofClause (hnot : .not ∈ basis) (hor : .or ∈ basis) (h0 : .const false ∈ basis) {C : Clause V} {w}
    (h : C.length ≤ w) : (ofClause C).Within basis (3 * w + 1) 1 :=
  ⟨over_bigOr h0 hor (List.forall_mem_map.2 fun l _ => over_literal hnot l),
    by have := size_ofClause_le C; omega, (isClause_ofClause C).depth_le⟩

theorem Formula.literal_mem_disjuncts {C : Clause V} {l} (h : l ∈ C) : literal l ∈ (ofClause C).disjuncts := by
  rw [disjuncts_ofClause (List.ne_nil_of_mem h)]; exact List.mem_map_of_mem h

theorem Formula.disjuncts_ofClause_subset {C : Clause V} {Γ} (h : ∀ l ∈ C, literal l ∈ Γ) :
    (ofClause C).disjuncts ⊆ const false :: Γ := by
  by_cases hC : C = []
  · simp [hC, ofClause, bigOr, disjuncts]
  · rw [disjuncts_ofClause hC]
    exact List.subset_cons_of_subset _ (List.forall_mem_map.2 h)

/-- One step of resolution, of width at most `w`, takes `O(w²)` lines of size `O(w)`: rearrange the premises, then cut. -/
theorem disjunctionRules.resolution_step (hnot : .not ∈ basis) (hor : .or ∈ basis) (h0 : .const false ∈ basis)
    {Φ ps : CNF V} {C : Clause V} {w} (h : Resolution.Infers Φ ps C) (hw : ∀ A ∈ C :: ps, A.length ≤ w) :
    let Derives Γ := disjunctionRules.Derives (Within basis (10 * (w + 1)) 3) Γ (ofClause C) (35 * (w + 1) ^ 2)
    Derives (ps.map ofClause) ∨ ∃ A, (∃ B ∈ Φ, A.IsClause B) ∧ A.Within basis (10 * (w + 1)) 3 ∧ Derives [A] := by
  have hC := within_ofClause hnot hor h0 (hw C (.head _))
  have rearrange {A : Clause V} {B : Formula V} (hA : A.length ≤ w) (hB : B.Within basis (4 * (w + 1)) 2)
      (h : ∀ l ∈ A, literal l ∈ B.disjuncts) :
      disjunctionRules.Derives (Within basis (10 * (w + 1)) 3) [ofClause A] B (17 * (w + 1) ^ 2) :=
    ((disjunctionRules.rearrange hnot hor ((within_ofClause hnot hor h0 hA).mono (by omega) (by omega)) hB
      (disjuncts_ofClause_subset h)).mono fun _ h => h.mono (by omega) (by omega)).le (by grind)
  have weaken {A : Clause V} (hA : A.length ≤ w) (h : A ⊆ C) :=
    rearrange hA (hC.mono (by omega) (by omega)) fun l hl => literal_mem_disjuncts (h hl)
  cases h with
  | @clause B _ hB hs =>
    -- The clause `B` may repeat literals, so write it as the part of `C` that it occupies.
    classical
    have hlen := Nat.le_trans (List.length_filter_le (· ∈ B) C) (hw C (.head _))
    refine .inr ⟨ofClause (C.filter (· ∈ B)), ⟨B, hB, (isClause_ofClause _).congr fun l => ?_⟩,
      (within_ofClause hnot hor h0 hlen).mono (by omega) (by omega),
      (weaken hlen List.filter_sublist.subset).le (by omega)⟩
    simpa using @hs l
  | weaken hs => exact .inl ((weaken (hw _ (by simp)) hs).le (by omega))
  | resolve v hA hB =>
    have premise {A : Clause V} (b : Bool) (hA : A.length ≤ w) (h : A ⊆ (v, b) :: C) :=
      rearrange (B := (literal (v, b)).or (ofClause C)) hA
        ((Within.or hor ⟨over_literal hnot _, size_literal_le _, by simp⟩ hC).mono (by omega) (by omega))
        fun l hl => by
          obtain rfl | hl := List.mem_cons.1 (h hl)
          · exact List.mem_append_left _ (by simp)
          · exact List.mem_append_right _ (literal_mem_disjuncts hl)
    exact .inl ((((premise true (hw _ (by simp)) hA).weaken (by simp)).trans₂
      ((premise false (hw _ (by simp)) hB).weaken (by simp))
      (disjunctionRules.use 6 (var v) (ofClause C) (var v) (hC.mono (by omega) (by omega)))).le (by grind))

/-- **Bounded-depth Frege simulates resolution.** -/
theorem System.Complete.simulates_resolution (hF : F.Complete basis) (h0 : .const false ∈ basis) :
    ∃ c, ∀ {V : Type} {Φ source : CNF V} {w}, Resolution.Refutation Φ source → source.WidthAtMost w →
      ∃ lines, F.Refutation Φ lines ∧ proofSize lines ≤ c * (w + 1) ^ 3 * source.length ∧
        ∀ A ∈ lines, A.Over basis ∧ A.depth ≤ c := by
  obtain ⟨c, hpos, hc⟩ := hF.imitates disjunctionRules (disjunctionRules.over hF.not_mem hF.or_mem h0)
  refine ⟨360 * (c * c), fun {V Φ source w} h hw => ?_⟩
  obtain ⟨lines, hd, hmem, hlen, hP⟩ := System.translate (F := F) (H := fun A => ∃ C ∈ Φ, A.IsClause C)
      (P := Within basis (c * (10 * (w + 1))) (c + 3)) (n := c * (35 * (w + 1) ^ 2)) h.1 ofClause fun ps C infer sub => by
    obtain step | ⟨A, hΦ, hA, step⟩ :=
      disjunctionRules.resolution_step hF.not_mem hF.or_mem h0 infer fun A hA => hw A (sub hA)
    · exact .inl (hc (List.forall_mem_map.2 fun A hA =>
        (within_ofClause hF.not_mem hF.or_mem h0 (hw A (sub (.tail _ hA)))).mono (by omega) (by omega)) step)
    · exact .inr ⟨A, hΦ, hA.mono (Nat.le_mul_of_pos_left _ hpos) (by omega), hc (List.forall_mem_singleton.2 hA) step⟩
  refine ⟨lines, ⟨hd, hmem (List.mem_map_of_mem (f := ofClause) h.2)⟩, ?_, fun A hA => ⟨(hP A hA).over, ?_⟩⟩
  · have : 0 < c * (w + 1) ^ 2 := Nat.mul_pos hpos (Nat.pow_pos (by omega))
    calc proofSize lines ≤ lines.length * (c * (10 * (w + 1))) := proofSize_le fun A hA => (hP A hA).size_le
      _ ≤ 36 * (c * (w + 1) ^ 2) * source.length * (c * (10 * (w + 1))) :=
        Nat.mul_le_mul_right _ (Nat.le_trans hlen (Nat.mul_le_mul_right _ (by rw [Nat.mul_left_comm]; omega)))
      _ = _ := by grind
  · have := (hP A hA).depth_le
    have := Nat.le_mul_self c
    omega

/-- **Every unsatisfiable CNF has a refutation of constant depth.** -/
theorem System.Complete.refutes (hF : F.Complete basis) (h0 : .const false ∈ basis) :
    ∃ d, ∀ {V : Type} {Φ : CNF V}, ¬Φ.Satisfiable → ∃ lines, F.Refutation Φ lines ∧ ∀ A ∈ lines, A.Over basis ∧ A.depth ≤ d := by
  obtain ⟨c, hc⟩ := hF.simulates_resolution h0
  refine ⟨c, fun {V Φ} hΦ => ?_⟩
  obtain ⟨source, h⟩ := Resolution.refutable_iff.2 hΦ
  obtain ⟨lines, h, -, hd⟩ := hc (w := source.flatten.length) h fun C hC => (List.sublist_flatten_of_mem hC).length_le
  exact ⟨lines, h, hd⟩

/-- A complete system proves every tautology of its language. -/
theorem System.Complete.proves (hF : F.Complete basis) {A : Formula V} (hA : A.Over basis) (h : A.Tautology) :
    ∃ lines, F.Proof A lines ∧ ∀ B ∈ lines, B.Over basis := by
  classical
  -- Number the variables, prove the numbered formula, and substitute back.
  let back (i : Nat) : Formula V := (A.vars[i]?.map var).getD A
  obtain ⟨lines, hd, hmem, hover⟩ := hF.derives [] (A.subst fun v => var (A.vars.idxOf v))
    (List.forall_mem_singleton.2 (hA.subst fun _ => trivial)) fun x _ => by rw [eval_subst]; exact h _
  refine ⟨lines.map (.subst back), ⟨System.derivation_subst back hd nofun, List.mem_map.2 ⟨_, hmem, ?_⟩⟩,
    List.forall_mem_map.2 fun B hB => (hover B hB).subst fun i => ?_⟩
  · rw [subst_subst, subst_congr (τ := var), subst_var]
    intro v hv
    simp [subst, back, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv)]
  · unfold back; cases A.vars[i]? <;> simp [hA, Over]

end ProofSystems.Frege
