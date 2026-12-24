import QuantumIdealCipher.Equivalence.PrivateCipher.FirstCells
import QuantumIdealCipher.Background.MeasuredRuns
import QuantumIdealCipher.Background.EvenStates
import QuantumIdealCipher.Worlds.Measured

/-! # A compressed oracle that is not told the number of queries

After `j` queries the table has at most `j` entries. So call number `j` may use only the first `j + 1` cells, and a
cursor of its own. The state on sets of entries is then the same as with the whole table (`Same`). -/

noncomputable section
namespace QuantumIdealCipher.GrowingTable
open Matrix Shared.Quantum Compressed
open scoped Kronecker
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s t k n : ℕ}

/-! ## The registers -/

/-- All cells, and one cursor for each call. -/
abbrev Reserve (σ : Shape) (s n : ℕ) : Type := Table σ s (Word n) × ((j : Fin s) → Cursor (j + 1))

instance : DecidableEq (Table σ s (Word n)) := inferInstance
instance : Fintype (Table σ s (Word n)) := inferInstance
instance : DecidableEq (Reserve σ s n) := inferInstance
instance : Fintype (Reserve σ s n) := inferInstance

/-- What call number `j` leaves alone. -/
abbrev Rest (σ : Shape) (n : ℕ) (j : Fin s) : Type := {z : Reserve σ s n // z.1.front j.2 = default ∧ z.2 j = none}

/-- The registers that call number `j` uses, and the rest. -/
def splitAt (j : Fin s) : Memory σ (j + 1) n × Rest σ n j ≃ Reserve σ s n where
  toFun p := (.setFront (p.1.1.1, p.1.2) p.2.1.1, Function.update p.2.1.2 j p.1.1.2)
  invFun z := ((((z.1.front j.2).1, z.2 j), (z.1.front j.2).2),
    ⟨(.setFront (t := j + 1) default z.1, Function.update z.2 j none),
      Table.front_setFront .., Function.update_self ..⟩)
  left_inv := by
    rintro ⟨a, z, front, cursor⟩
    refine Prod.ext (by simp only [Table.front_setFront, Function.update_self]) (Subtype.ext (Prod.ext ?_ ?_))
    · exact (congrArg (Table.setFront · _) front.symm).trans (Table.setFront_setFront ..)
    · simp only [Function.update_idem, Function.update_eq_self_iff, cursor]
  right_inv z := Prod.ext (Table.setFront_setFront ..) (by simp only [Function.update_idem, Function.update_eq_self])

/-- The same split, beside the caller's register. -/
def callerAnd (Q : Type) (j : Fin s) : (Q × Memory σ (j + 1) n) × Rest σ n j ≃ Q × Reserve σ s n :=
  (Equiv.prodAssoc ..).trans ((Equiv.refl Q).prodCongr (splitAt j))

/-- The registers from number `j` on have not been used. -/
def Waiting (j : ℕ) (z : Reserve σ s n) : Prop := ∀ i : Fin s, j ≤ i → z.1.Blank i ∧ z.2 i = none

theorem exists_waiting : ∃ z : Reserve σ s n, Waiting 0 z :=
  ⟨(((fun _ => none, fun _ => 0), 0), fun _ => none), fun _ _ => ⟨⟨rfl, fun _ => rfl⟩, rfl⟩⟩

section
variable {j i : Fin s} (a : Memory σ (j + 1) n) (r : Rest σ n j)

theorem front_splitAt : (splitAt j (a, r)).1.front j.2 = (a.1.1, a.2) := Table.front_setFront ..

theorem cursor_splitAt : (splitAt j (a, r)).2 j = a.1.2 := Function.update_self ..

theorem cursor_splitAt_of_ne (other : i ≠ j) : (splitAt j (a, r)).2 i = r.1.2 i := Function.update_of_ne other ..

theorem blank_splitAt (late : j.val + 1 ≤ i) : (splitAt j (a, r)).1.Blank i ↔ r.1.1.Blank i := by
  simp only [Table.Blank, splitAt, Equiv.coe_fn_mk, Table.setFront, dite_eq_right (not_lt.2 late)]

end

/-! ## Two representations of one state on sets -/

/-- The state of the registers that represents a state on sets. -/
def repReserve (φ : SetState σ n) : Ket (Reserve σ s n) := fun z => if ∀ i, z.2 i = none then rep φ z.1.atRest else 0

theorem normSq_repReserve (φ : SetState σ n) : normSq (repReserve (s := s) φ) = normSq (rep (s := s) φ) := by
  trans ∑ T : Table σ s (Word n), ‖rep φ T.atRest‖ ^ 2
  · refine (Fintype.sum_of_injective (fun T => ((T, fun _ => none) : Reserve σ s n))
      (fun _ _ same => congrArg Prod.fst same) _ _ (fun z busy => ?_) fun T => by simp [repReserve]).symm
    rw [repReserve, ite_eq_right fun resting => busy ⟨z.1, Prod.ext rfl (funext resting).symm⟩]
    simp
  · refine Fintype.sum_of_injective Table.atRest
      (fun _ _ same => congrArg (fun m : Memory σ s n => (m.1.1, m.2)) same) _ _ (fun m busy => ?_) fun _ => rfl
    rw [rep, ite_eq_right fun resting => busy ⟨(m.1.1, m.2), Prod.ext (Prod.ext rfl resting.1.symm) rfl⟩]
    simp

/-- A state with at most `j + 1` entries is a product state across the split. -/
theorem repReserve_splitAt (j : Fin s) (r : Rest σ n j) : ∃ c : ℂ, ∀ φ : SetState σ n,
    (∀ I, j.val + 1 < I.card → φ I = 0) → ∀ a, repReserve φ (splitAt j (a, r)) = c * rep φ a := by
  classical
  refine ⟨if (∀ i, r.1.2 i = none) ∧ ∀ i : Fin s, j.val + 1 ≤ i → r.1.1.Blank i then 1 else 0, fun φ small a => ?_⟩
  have cursors : (∀ i, (splitAt j (a, r)).2 i = none) ↔ a.1.2 = none ∧ ∀ i, r.1.2 i = none :=
    (Function.forall_update_iff _ fun _ cursor => cursor = none).trans <| and_congr_right fun _ =>
      ⟨fun others i => if same : i = j then same ▸ r.2.2 else others i same, fun all i _ => all i⟩
  rw [repReserve, rep_front j.2 small, front_splitAt]
  simp only [cursors, forall₂_congr fun i late => blank_splitAt (i := i) a r late]
  obtain ⟨⟨labels, _ | cursor⟩, words⟩ := a
  · simp [ite_and]
  · simp [rep]

/-- The two vectors represent the same state, with at most `k` entries. -/
def Same (k : ℕ) (u : Ket (Reserve σ s n)) (v : Ket (Memory σ s n)) : Prop :=
  ∃ φ : SetState σ n, (∀ I, k < I.card → φ I = 0) ∧ (∀ z, u z = repReserve φ z) ∧ ∀ m, v m = rep φ m

theorem Same.zero : Same k (fun _ : Reserve σ s n => 0) fun _ => 0 :=
  ⟨0, fun _ _ => rfl, by simp [repReserve, rep], by simp [rep]⟩

theorem Same.sum {R : Type} [Fintype R] {u : R → Ket (Reserve σ s n)} {v : R → Ket (Memory σ s n)}
    (h : ∀ r, Same k (u r) (v r)) (c : R → ℂ) : Same k (fun z => ∑ r, c r * u r z) fun m => ∑ r, c r * v r m := by
  choose φ small hu hv using h
  refine ⟨fun I => ∑ r, c r * φ r I, fun I large => by simp [small _ I large], fun z => ?_, by simp [hv, rep_sum]⟩
  simp only [hu, repReserve, rep_sum]
  split_ifs <;> simp

theorem Same.normSq_eq {u : Ket (Reserve σ s n)} {v} : Same k u v → normSq u = normSq v
  | ⟨φ, _, hu, hv⟩ => by rw [funext hu, funext hv, normSq_repReserve]

theorem same_start : Same 0 (evenOver (Waiting 0)) (emptyTable σ s n) := by
  classical
  obtain ⟨c, nonneg, empty⟩ : ∃ c : ℝ, 0 ≤ c ∧ emptyTable σ s n = rep fun I => if I = ∅ then (c : ℂ) else 0 :=
    ⟨_, inv_nonneg.2 (norm₂_nonneg _), rfl⟩
  have same : Same 0 (keep (Waiting 0) fun _ => c) (emptyTable σ s n) := by
    have small (I : Finset (Entry σ (Word n))) (large : 0 < I.card) : (if I = ∅ then (c : ℂ) else 0) = 0 :=
      ite_eq_right (Finset.card_pos.1 large).ne_empty
    refine ⟨_, small, fun z => ?_, congrFun empty⟩
    have filled : (z.1.front s.zero_le).Filled 0 := ⟨le_rfl, (·.elim0), (·.elim0), (·.elim0), (·.elim0)⟩
    rw [repReserve, rep_front s.zero_le small, rep, ite_eq_left (And.intro rfl ⟨0, filled⟩),
      ite_eq_left (Finset.card_eq_zero.1 filled.card_content), ← ite_and]
    exact if_congr (by simp [Waiting, forall_and, and_comm]) rfl rfl
  exact eq_evenOver (E := Waiting 0) (same.normSq_eq.trans isState_emptyTable) nonneg rfl ▸ same

/-! ## The oracle

The caller's register has a second part, which goes to another operator `pass`. -/

variable {Q Q₀ R : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀] [DecidableEq Q₀] [Fintype R] [DecidableEq R]
  (registers : Q ≃ Q₀ × Question σ n) (pass : Op Q₀)
set_option linter.unusedSectionVars false

abbrev parts (t : ℕ) : Q × Memory σ t n ≃ Q₀ × Question σ n × Memory σ t n :=
  (registers.prodCongr (.refl _)).trans (.prodAssoc ..)

/-- One call, with a table of `t` cells. -/
def call (t : ℕ) : Op (Q × Memory σ t n) := (pass ⊗ₖ queryOp σ t n).submatrix (parts registers t) (parts registers t)

/-- The same with a true oracle. -/
def trueCall (O : Oracle σ (Word n)) : Op Q := (pass ⊗ₖ basisMap (trueQuery O)).submatrix registers registers

/-- The growing table, with `s` cells in reserve. -/
@[reducible] def oracle (s : ℕ) : StatefulOracle Q where
  Memory := Reserve σ s n
  start := evenOver (Waiting 0)
  call j := if lt : j < s then
    (call registers pass (j + 1) ⊗ₖ 1).submatrix (callerAnd Q ⟨j, lt⟩).symm (callerAnd Q ⟨j, lt⟩).symm else 1

theorem actsOn_call (j : Fin s) (r) :
    ActsOn ((oracle registers pass s).call j) (fun p => (p.1, splitAt j (p.2, r))) (call registers pass (j + 1)) := by
  dsimp only
  rw [dite_eq_left j.2]
  exact ((ActsOn.reindex (call registers pass (j + 1) ⊗ₖ (1 : Op (Rest σ n j))) (callerAnd Q j).symm).trans
    (.left _ r) :)

/-- A call has the same effect on sets of entries for every table that is large enough. -/
theorem exists_call_repAll {φ : Q → SetState σ n} (small : AtMost k φ) :
    ∃ φ', AtMost (k + 1) φ' ∧ ∀ t, k < t → call registers pass t *ᵥ repAll φ = repAll φ' := by
  let passed (a u I) := ∑ a', pass a a' * φ (registers.symm (a', u)) I
  have stillSmall (a z) : AtMost k fun y => passed a (question ⟨z, y⟩) := fun y I large => by
    simp [passed, small _ I large]
  refine ⟨fun x => respond (k + 1) (question.symm (registers x).2).1 _ (question.symm (registers x).2).2,
    fun x _ => respond_eq_zero (stillSmall (registers x).1 (question.symm (registers x).2).1) _,
    fun t lt => funext fun ⟨x, m⟩ => ?_⟩
  have factors : pass ⊗ₖ queryOp σ t n = (1 : Op Q₀) ⊗ₖ queryOp σ t n * pass ⊗ₖ 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [call, submatrix_mulVec_equiv, factors, ← mulVec_mulVec, Function.comp_apply, one_kronecker_mulVec]
  simp only [respond_small lt _ (stillSmall _ _)]
  refine .trans (congrFun (congrArg _ (funext fun p => ?_)) _)
    (congrFun (queryOp_repAll (passed (registers x).1)) ((registers x).2, m))
  rw [kronecker_one_mulVec]
  exact (rep_sum (pass (registers x).1) (fun a => φ (registers.symm (a, p.1))) p.2).symm

theorem same_call (j : Fin s) {ψ : Ket (Q × Reserve σ s n)} {χ : Ket (Q × Memory σ s n)}
    (h : ∀ x, Same j (fun z => ψ (x, z)) fun m => χ (x, m)) (x : Q) :
    Same (j + 1) (fun z => ((oracle registers pass s).call j *ᵥ ψ) (x, z))
      fun m => (call registers pass s *ᵥ χ) (x, m) := by
  choose φ small hψ hχ using h
  obtain rfl : χ = repAll φ := funext fun p => hχ p.1 p.2
  obtain ⟨φ', small', run⟩ := exists_call_repAll registers pass small
  refine ⟨φ' x, small' x, fun z => ?_, fun m => congrFun (run s j.2) (x, m)⟩
  obtain ⟨⟨a, r⟩, rfl⟩ := (splitAt j).surjective z
  obtain ⟨c, factor⟩ := repReserve_splitAt j r
  have slice : (fun p : Q × _ => ψ (p.1, splitAt j (p.2, r))) = c • repAll φ :=
    funext fun p => (hψ p.1 _).trans (factor _ (fun I large => small p.1 I (by omega)) p.2)
  refine (actsOn_call registers pass j r ψ (x, a)).trans ?_
  rw [factor _ (small' x), slice, mulVec_smul, run _ j.val.lt_succ_self]
  rfl

/-! ## Soundness -/

theorem same_run (O : Op R) (D : QueryAlgorithm (Q ⊕ R) Bool) (l : List Bool) (short : l.length ≤ s) (x) :
    Same (l.count true) (fun z => measuredState D (oracle registers pass s) O l (x, z))
      fun m => measuredRun D (emptyTable σ s n) (fun _ => eitherCall (call registers pass s) (O ⊗ₖ 1)) l (x, m) := by
  induction l generalizing x with
  | nil =>
    simpa [measuredState, measuredRun] using
      Same.sum (R := Unit) (fun _ => same_start (σ := σ) (s := s) (n := n)) fun _ => D.start x
  | cons b l ih =>
    replace ih := ih (Nat.le_of_succ_le short)
    rw [measuredState_cons, measuredRun]
    simp only [kronecker_one_mulVec]
    refine Same.sum (u := fun y z => _) (v := fun y m => _) ?_ (D.step l.length x)
    rintro ⟨y | y, w⟩
    · simp only [answerTo_inl (S := oracle registers pass s), onOuter_eitherCall_inl, proj_mulVec]
      cases b
      · simpa [mulVec] using Same.zero
      · simpa only [Sum.isLeft_inl, ite_true, List.count_cons_self] using
          same_call registers pass ⟨_, List.count_le_length.trans_lt short⟩ (ψ := fun p => _) (χ := fun p => _)
            (fun y => ih (.inl y, w)) y
    · simp only [answerTo_inr (S := oracle registers pass s), onOuter_eitherCall_inr, proj_mulVec, kronecker_one_mulVec]
      cases b
      · simpa [mulVec, dotProduct] using Same.sum (fun y => ih (.inr y, w)) (O y)
      · simpa [mulVec] using Same.zero

theorem serves_call (unitary : IsUnitary pass) :
    Serves (Equiv.punitProd _) 1 (fun O => trueCall registers pass O ⊗ₖ (1 : Op Unit)) (call registers pass s) := by
  have query : Serves (Equiv.punitProd _) 1 (fun O => trueCall registers 1 O ⊗ₖ (1 : Op Unit)) (call registers 1 s) :=
    Compresses.controlled (registers.symm.trans (Equiv.prodPUnit Q).symm) (fun _ => compresses_queryOp)
      (fun a O => (((ActsOn.left _ ()).trans (.reindex _ registers)).trans (.right (basisMap (trueQuery O)) a) :))
      fun a => .of_submatrix ((ActsOn.reindex _ (parts registers s)).trans (.right (queryOp σ s n) a) :)
  have beside : (pass ⊗ₖ 1).submatrix registers registers ⊗ₖ (1 : Op (Memory σ s n)) =
      (pass ⊗ₖ 1).submatrix (parts registers s) (parts registers s) := by
    rw [← one_kronecker_one (m := Question σ n) (n := Memory σ s n)]
    exact Matrix.ext fun _ _ => mul_assoc ..
  have both := query.mul (.const (isUnitary_reindex (unitary.kronecker isUnitary_one) registers) 0)
  rw [beside] at both
  simpa only [call, trueCall, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using both

/-- **The growing table imitates a uniformly random oracle.** -/
theorem sound (hpass : IsUnitary pass) {O' : Op R} (unitary : IsUnitary O') (D : QueryAlgorithm (Q ⊕ R) Bool)
    (room : 2 * D.queries ≤ s) :
    |(unif (Oracle σ (Word n))).ex (fun O => measuredAcceptance D (memoryless (trueCall registers pass O)) O') -
      measuredAcceptance D (oracle registers pass s) O'| ≤ s * queryError σ s n := by
  have whole := Serves.sound_measured (s := s) D
    (fun _ _ => (serves_call registers pass hpass).either (.const unitary 1)) (by omega) (isState_ket ())
  have start : tensor (ket ()) (emptyTable σ s n) ∘ (Equiv.punitProd _).symm = emptyTable σ s n :=
    funext fun _ => by simp
  rw [start] at whole
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) (Law.ex_congr _ fun O => measuredAcceptance_eq_measuredProb ..) ?_) whole
  refine Finset.sum_congr rfl fun outcomes _ => ?_
  rw [outcomeProb_eq_sum_fst, outcomeProb_eq_sum_fst]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases accepted : D.output x = true <;>
    simp only [accepted, outcomeProb_true, Bool.false_eq_true, outcomeProb_false]
  exact (same_run registers pass O' D _ (by simp; omega) x).normSq_eq

end QuantumIdealCipher.GrowingTable
