import ShiftConjugacy.Criterion
import ShiftConjugacy.NamedClass.StepNumbers
/-!
# The class of Theorem 3.1 is that of the sign-gyration invariants

The invariants of `Invariants` are well defined, and their class is the negative of `ob`.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift SignGyration Finset Matrix
variable {n m l k : ℕ}

/-! ## The invariants of an isomorphism -/

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

theorem IsEquivalence.self (A : Matrix ι ι ℤ) : IsEquivalence A A A := by simpa using IsEquivalence.pow A 1

theorem residue_pow (A : Matrix ι ι ℤ) (a : ℕ) : residue A A (A ^ a) = a • residue A A A := by
  induction a with
  | zero => rw [pow_zero, residue_one, zero_smul]
  | succ a ih => rw [pow_succ, residue_mul (.pow A a) (.self A), ih, succ_nsmul]

/-- The shift map has the same numbers on both sides of an equivalence. -/
theorem IsEquivalence.residue_shift (e : IsEquivalence A B R) : residue A A A = residue B B B := by
  have := (residue_mul (.self A) e).symm.trans ((congrArg _ e.AR).trans (residue_mul e (.self B)))
  exact add_right_cancel (this.trans (add_comm ..))

end

theorem StepSequence.value {A : IntMat n n} {B : IntMat m m} {M : IntMat n m} {a : ℕ} {c : ZMod k}
    (h : StepSequence k A B a M c) : IsEquivalence A B M ∧ c = a • residue A A A k - residue A B M k := by
  induction h with
  | @forward n m R S c h => exact ⟨⟨_, _, .step R S⟩, by rw [h.eq, zero_smul, zero_sub]⟩
  | @backward n m R S c h =>
    refine ⟨⟨_, _, .step S R⟩, ?_⟩
    have := residue_mul (⟨_, _, .step S R⟩ : IsEquivalence _ _ S) (⟨_, _, .step R S⟩ : IsEquivalence _ _ R)
    rw [h.eq, neg_neg, one_smul, this, Pi.add_apply, add_sub_cancel_left]
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, ?_⟩
    rw [ih.2, ih'.2, residue_mul ih.1 ih'.1, ← ih.1.residue_shift, add_smul, Pi.add_apply]
    abel

theorem IsEquivalence.exists_stepSequence {A : IntMat n n} {B : IntMat m m} {M : IntMat n m} (e : IsEquivalence A B M)
    (hk : 0 < k) (a : ℕ) : ∃ c, StepSequence k A B a M c := by
  induction a with
  | zero =>
    exact Steps.numbered_induction (motive := fun _ _ A B M => ∃ c, StepSequence k A B 0 M c) e.signedSteps
      (fun R S _ _ => ⟨_, .forward (exists_isStepNumber hk R S).choose_spec⟩) fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  | succ a ih =>
    obtain ⟨c, h⟩ := ih
    have back := StepSequence.backward (exists_isStepNumber hk B 1).choose_spec
    rw [Matrix.one_mul, Matrix.mul_one] at back
    exact ⟨_, Matrix.mul_one M ▸ h.trans back⟩

variable {A : Mat n} {B : Mat m} {φ : ModuleIso A B} {R R' : IntMat n m} {a b : ℕ} {c : ZMod k}

/-- The sign-gyration invariants of an isomorphism, from one of its matrices. -/
noncomputable def invariants (φ : ModuleIso A B) : ∀ k, ZMod k :=
  (exists_matrix_of_iso φ).choose_spec.choose • residue (toInt A) (toInt A) (toInt A) -
    residue (toInt A) (toInt B) (exists_matrix_of_iso φ).choose

theorem HasMatrix.invariants_eq (h : HasMatrix φ R a) (e : IsEquivalence (toInt A) (toInt B) R) :
    invariants φ = a • residue (toInt A) (toInt A) (toInt A) - residue (toInt A) (toInt B) R := by
  obtain ⟨h', e'⟩ := (exists_matrix_of_iso φ).choose_spec.choose_spec
  unfold invariants
  generalize (exists_matrix_of_iso φ).choose_spec.choose = b at h'
  generalize (exists_matrix_of_iso φ).choose = R' at h' e'
  obtain ⟨j, same⟩ := ((h.delay b).eventually_eq (add_comm b a ▸ h'.delay a)).exists
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_add, ← pow_add, ← pow_intertwine e.AR, ← pow_intertwine e'.AR] at same
  have := congrArg (residue (toInt A) (toInt B)) same
  rw [residue_mul (.pow _ _) e, residue_mul (.pow _ _) e', residue_pow, residue_pow, add_smul, add_smul] at this
  linear_combination (exp := 1) this

/-- **Proposition 11.4**, between non-negative matrices. Steps induce every isomorphism, and the sum of their numbers
does not depend on the steps. -/
theorem hasInvariant_iff (hk : 0 < k) : HasInvariant k φ c ↔ c = invariants φ k := by
  have value {c} : HasInvariant k φ c → c = invariants φ k := fun ⟨a, M, steps, induces⟩ => by
    rw [(hasMatrix_of_generators φ.toLinearMap fun i => (induces i).trans (atLevel_eq_sum ..).symm).invariants_eq
      steps.value.1]
    exact steps.value.2
  refine ⟨value, ?_⟩
  rintro rfl
  obtain ⟨M, a, h, e⟩ := exists_matrix_of_iso φ
  obtain ⟨c, steps⟩ := e.exists_stepSequence hk a
  have : HasInvariant k φ c := ⟨a, M, steps, fun i => by rw [h.generator, zero_add, atLevel_eq_sum]⟩
  exact value this ▸ this

/-- Their class is the negative of the one that the proofs use. -/
theorem mk_invariants (hA : InfiniteMixing A) (φ : ModuleIso A B) :
    Ob.mk (orbitCount A) (invariants φ) = -ob (orbitCount A) φ := by
  obtain ⟨M, a, h, e⟩ := exists_matrix_of_iso φ
  have mixing := (mixing_toInt A).2 hA
  have shifts := ob_eq_zero_of_steps mixing (.pow mixing.nonneg a)
  rw [residue_pow, orbits_toInt] at shifts
  rw [h.invariants_eq e, h.ob_eq hA e, eq_neg_iff_add_eq_zero, ← Ob.mk_add, sub_add_cancel, shifts]

theorem invariants_trans {C : Mat l} (φ : ModuleIso A B) (ψ : ModuleIso B C) :
    invariants (φ.trans ψ) = invariants φ + invariants ψ := by
  obtain ⟨M, a, h, e⟩ := exists_matrix_of_iso φ
  obtain ⟨M', b, h', e'⟩ := exists_matrix_of_iso ψ
  rw [(h.trans h').invariants_eq (e.trans e'), h.invariants_eq e, h'.invariants_eq e', residue_mul e e',
    ← e.residue_shift, add_smul]
  abel

/-- **The class of the invariants is computable.** -/
theorem exists_invariants_algorithm : ∃ program : _ →. List ℕ, Partrec program ∧
    ∀ {n m : ℕ} {A : Mat n} {B : Mat m} (φ : ModuleIso A B) (R), InfiniteMixing A → Represents R φ →
      ∃ residues ∈ program (isoInput A B R), (∀ k : Missing (orbitCount A), k.1 < residues.length) ∧
        Ob.mk (orbitCount A) (invariants φ) = Ob.mk _ fun k => residues.getD k 0 := by
  obtain ⟨program, partrec, spec⟩ := exists_residue_algorithm
  let negate (r : List ℕ) : List ℕ := (List.range r.length).map fun k => k.pred * r.getD k 0
  have primrec : Primrec negate := .list_map (Primrec.list_range.comp .list_length)
    (Primrec.nat_mul.comp₂ (Primrec.pred.comp₂ .right) ((Primrec.list_getD 0).comp₂ .left .right))
  refine ⟨fun x => (program x).map negate, partrec.map (primrec.to_comp.comp .snd).to₂, fun φ R hA hR => ?_⟩
  obtain ⟨r, prints, long, value⟩ := spec φ R hA hR
  refine ⟨_, Part.mem_map negate prints, fun k => by simpa [negate] using long k, ?_⟩
  rw [mk_invariants hA, value, neg_eq_iff_add_eq_zero, ← Ob.mk_add, ← Ob.mk_zero]
  refine Ob.mk_congr fun k pos _ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have full : (k : ZMod (k + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (k + 1)
  by_cases short : k + 1 < r.length
  · simp only [negate, Pi.add_apply, Pi.zero_apply]
    rw [List.getD_eq_getElem (List.map _ _) 0 (by simpa using short), List.getElem_map, List.getElem_range]
    push_cast [Nat.pred_succ]
    linear_combination (r.getD (k + 1) 0 : ZMod (k + 1)) * full
  · simp [negate, List.getD_eq_default _ _ (not_lt.1 short), List.getD_eq_default, not_lt.1 short]

/-! ## A test of the direction -/

open Regrouping in
/-- The shift map turns each orbit by one step. -/
theorem sgc_shift (A : Mat n) (k : ℕ) : sgc k (shiftBy A 1) = orbitCount A k := by
  let ψ (x : edgeShift A) : ℤ → Edge ℕ := fun i => arcEdge (arcAt x i)
  have inj : Function.Injective ψ := fun x y h =>
    Subtype.ext (funext fun i => arcAt_eq_iff.1 (arcEdge_injective (congrFun h i)))
  have period {x j} : Period (ψ x) j ↔ Period x.1 j :=
    period_congr fun i => (inj.eq_iff (a := shiftBy _ i x)).trans Subtype.ext_iff
  have reads := reads_reading (G := graph (number _) (number _) A) label_injective.injOn
  rw [sgc_eq_neg_signGyration _ ψ inj (cycles (graph (number _) (number _) A)) (reading name)
    (fun z => reading name (shift 1 z)) (fun j z => ?_) (fun j x p => p.shift 1) (fun _ => rfl) fun _ => rfl]
  · rw [signGyration, sum_eq_zero, add_zero, gyration, ← counts_graph.card_bases k, ← sum_neg_distrib, card_eq_sum_ones,
      Nat.cast_sum]
    · exact sum_congr rfl fun z hz => by rw [(reads k).start_shift (mem_of_mem_bases hz), (mem_bases.1 hz).2]; simp
    · refine fun j _ => sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun h => lt_asymm h.1 ?_
      simpa only [(reads j).necklace_shift, mem_of_mem_bases hx, mem_of_mem_bases hy] using h.2
  · rw [mem_cycles]
    refine ⟨fun ⟨path, p⟩ => ?_, ?_⟩
    · choose a ha using fun s => mem_graph_iff.1 (path s).1
      have meet (i) : (a i).2.1 = (a (i + 1)).1 := Fin.ext (by have := (path i).2; rwa [← ha, ← ha] at this)
      have e : ψ (ofArcs a meet) = z := funext ha
      exact ⟨_, e, period.1 (e ▸ p)⟩
    · rintro ⟨x, rfl, p⟩
      exact ⟨fun s => ⟨mem_graph_iff.2 ⟨_, rfl⟩, congrArg Fin.val (x.2 s).2⟩, period.2 p⟩

end ShiftConjugacy
