import NikeParties.Basic.Execution
import NikeParties.Basic.RandomTable
import Shared.Probability.PMF

/-!
# From the finite parts of the table to the whole

The part of the ideal key exchange that concerns private keys of up to `L` bits has the distribution `randomTable k L`.
An execution of a protocol depends on only one such part, so its probabilities can be computed there. Events that
concern longer and longer parts are handled by the Borel–Cantelli lemma.
-/

noncomputable section

namespace NikeParties

open Filter MeasureTheory
open ProbabilityTheory (uniformOn)
open scoped ProbabilityTheory
open Cryptography (Agrees)
open Cryptography.QueryAlg

variable {k L : ℕ} {T : Table} {α β : Type}

/-- The part of a table that concerns private keys of up to `L` bits. -/
def Table.upTo (T : Table) (k L : ℕ) : Table := fun p => if p ∈ points k L then T p else []

/-- A possible table of the ideal key exchange for `k` parties, with private keys of all lengths. -/
def Table.IsFull (T : Table) (k : ℕ) : Prop := ∀ p, (T p).length = p.width k

/-- The private key that a query presents. -/
def Query.privateKey (q : Query) : Word := q.fields.1

namespace Table.IsFull

theorem length_g (hT : T.IsFull k) (x : Word) : (T (.g x)).length = 3 * x.length := hT _

theorem upTo_mem_support (hT : T.IsFull k) (L : ℕ) : T.upTo k L ∈ (randomTable k L).support :=
  mem_support_randomTable.2 ⟨fun _ hp => ite_eq_right hp, fun p hp => by rw [upTo, ite_eq_left hp, hT]⟩

/-- The finite part answers exactly the queries with short private keys. -/
theorem answer_upTo (hT : T.IsFull k) (L : ℕ) (q : Query) :
    (T.upTo k L).answer q = if q.privateKey.length ≤ L then T.answer q else [] := by
  have pub (x : Word) : T.upTo k L (.g x) = if x.length ≤ L then T (.g x) else [] := if_congr g_mem_points rfl rfl
  obtain x | ⟨x, Y⟩ := q
  · exact pub x
  change T.upTo k L (.f (insert (T.upTo k L (.g x)) Y)) = if x.length ≤ L then T (.f (insert (T (.g x)) Y)) else []
  rw [pub]
  split_ifs with short
  · refine ite_eq_left_iff.2 fun outside =>
      (List.eq_nil_of_length_eq_zero ((hT _).trans (width_eq_zero fun L' h => outside ?_))).symm
    obtain ⟨n, -, same, few⟩ := f_mem_points.1 h
    have := (hT.length_g x).symm.trans (same _ (Finset.mem_insert_self ..))
    exact f_mem_points.2 ⟨n, by omega, same, few⟩
  · exact ite_eq_right_iff.2 fun h =>
      List.eq_nil_of_length_eq_zero ((hT _).trans (width_f h (Finset.mem_insert_self ..)))

end Table.IsFull

/-! ## The product measure -/

theorem uniformOn_length (n : ℕ) : uniformOn {w : Word | w.length = n} = (randomWord n).toPMF.toMeasure := by
  refine Measure.ext_of_singleton fun w => ?_
  rw [PMF.toMeasure_apply_singleton _ _ .of_discrete, Law.toPMF_apply, mass_randomWord,
    show {w : Word | w.length = n} = words n from Set.ext fun _ => mem_words.symm, ← Finset.coe_singleton,
    ProbabilityTheory.uniformOn_apply_finset]
  split_ifs with h <;> simp [h, ENNReal.ofReal_inv_of_pos]

instance (n : ℕ) : IsProbabilityMeasure (uniformOn {w : Word | w.length = n}) := by
  rw [uniformOn_length]
  infer_instance

instance isProbabilityMeasure_idealTable (k : ℕ) : IsProbabilityMeasure (idealTable k) := by
  unfold idealTable
  infer_instance

deriving instance Countable for Point

theorem ae_isFull (k : ℕ) : ∀ᵐ T ∂idealTable k, T.IsFull k :=
  ae_all_iff.2 fun p =>
    (measurePreserving_eval_infinitePi (fun p : Point => uniformOn {w : Word | w.length = p.width k})
      p).quasiMeasurePreserving.ae (p := fun w => w.length = p.width k) (ProbabilityTheory.ae_cond_mem .of_discrete)

/-- The table that has the given values, and is blank elsewhere. -/
def ofValues (value : points k L → Word) : Table := fun p => if h : p ∈ points k L then value ⟨p, h⟩ else []

theorem measurable_upTo [MeasurableSpace α] (F : Table → α) (k L : ℕ) : Measurable fun T : Table => F (T.upTo k L) :=
  (measurable_of_countable fun value : points k L → Word => F (ofValues value)).comp
    (Finset.measurable_restrict (X := fun _ => Word) (points k L))

theorem integral_upTo (F : Table → ℝ) : ∫ T, F (T.upTo k L) ∂idealTable k = (randomTable k L).ex F := by
  have product : (Measure.pi fun p : points k L => uniformOn {w : Word | w.length = p.val.width k}) =
      (Law.pi fun p : points k L => randomWord (p.val.width k)).toPMF.toMeasure :=
    Measure.ext_of_singleton fun value => by
      simp only [Measure.pi_singleton, uniformOn_length, PMF.toMeasure_apply_singleton _ _ (.singleton _),
        Law.toPMF_apply, Law.mass_pi, ENNReal.ofReal_prod_of_nonneg fun _ _ => Law.mass_nonneg ..]
  refine (integral_restrict_infinitePi _ (s := points k L) (X := fun _ => Word) (f := fun value => F (ofValues value))
    (measurable_of_countable _).aestronglyMeasurable).trans ?_
  rw [product, Law.integral_toPMF]
  rfl

theorem measureReal_upTo (E : Table → Prop) : (idealTable k).real {T | E (T.upTo k L)} = (randomTable k L).pr E := by
  rw [← integral_indicator_one (measurable_upTo E k L).setOf, Law.pr, ← integral_upTo]
  rfl

/-- The Borel–Cantelli lemma, for probabilities that fall geometrically. -/
theorem ae_eventually_not {bad : ℕ → Table → Prop} {C : ℝ}
    (h : ∀ᶠ L in atTop, (randomTable k L).pr (bad L) ≤ C / 2 ^ L) :
    ∀ᵐ T ∂idealTable k, ∀ᶠ L in atTop, ¬bad L (T.upTo k L) := by
  have summable : Summable fun L => (randomTable k L).pr (bad L) :=
    (summable_geometric_two.mul_left C).of_norm_bounded_eventually_nat <| h.mono fun L le => by
      simpa [abs_of_nonneg (Law.pr_nonneg ..), div_eq_mul_inv] using le
  refine ae_eventually_notMem (s := fun L => {T : Table | bad L (T.upTo k L)}) ?_
  simpa [← measureReal_upTo] using summable.tsum_ofReal_ne_top

/-! ## What depends on a finite part -/

/-- `F T` depends only on the private keys up to some length, which is the same for all tables. -/
def IsFinitary (k : ℕ) (F : Table → α) : Prop := ∀ᶠ L in atTop, ∀ T : Table, T.IsFull k → F (T.upTo k L) = F T

namespace IsFinitary

theorem const (a : α) : IsFinitary k fun _ => a := .of_forall fun _ _ _ => rfl

/-- `F` takes finitely many values, so one length serves for everything that can follow it. -/
theorem bind {F : Table → α} (hF : IsFinitary k F) (G : α → Table → β) (hG : ∀ a, IsFinitary k (G a)) :
    IsFinitary k fun T => G (F T) T := by
  obtain ⟨L₀, finite⟩ := Eventually.exists hF
  filter_upwards [hF, (eventually_all_finset (randomTable k L₀).support).2 fun S _ => hG (F S)] with L first rest T hT
  rw [first T hT, ← finite T hT]
  exact rest _ (hT.upTo_mem_support L₀) T hT

end IsFinitary

theorem isFinitary_apply (p : Point) : IsFinitary k fun T => T p := by
  by_cases h : ∃ L, p ∈ points k L
  · obtain ⟨L₀, mem⟩ := h
    exact (eventually_ge_atTop L₀).mono fun L le T _ =>
      ite_eq_left (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ le)) mem)
  · exact .of_forall fun L T hT => ite_eq_left_iff.2 fun _ =>
      (List.eq_nil_of_length_eq_zero ((hT p).trans (width_eq_zero (not_exists.1 h)))).symm

theorem isFinitary_run (A : Cryptography.QueryAlg Point Word α) : IsFinitary k fun T => A.run T := by
  induction A with
  | ret a => exact .const a
  | ask p next ih => exact (isFinitary_apply p).bind _ ih

theorem isFinitary_agrees (v : View) : IsFinitary k (Agrees · v) :=
  ((eventually_all_finite v.finite_toSet).2 fun e _ => isFinitary_apply e.1).mono fun _ same T hT =>
    propext (forall₂_congr fun e he => by rw [show T.upTo k _ e.1 = _ from same e he T hT])

theorem isFinitary_execution {m : ℕ} (P : OracleProtocol m) : IsFinitary k fun T => (P.withTable T).execution := by
  filter_upwards [(eventually_all_finset (allTapes P).support).2 fun tapes _ =>
    isFinitary_run (k := k) (byPoints (execute P tapes))] with L same T hT
  simp only [execution_eq_execute]
  exact Law.map_congr_support _ fun tapes mem => by simpa only [run_byPoints] using same tapes mem T hT

theorem measureReal_eq {E : Table → Prop} (hE : ∀ T : Table, T.IsFull k → E (T.upTo k L) = E T) :
    (idealTable k).real {T | E T} = (randomTable k L).pr E :=
  (measureReal_congr ((ae_isFull k).mono fun T hT => (hE T hT).symm)).trans (measureReal_upTo E)

/-- A conditional expectation that concerns a finite part of the table can be computed there. -/
theorem integral_cond_eq {E : Table → Prop} (hE : ∀ T : Table, T.IsFull k → E (T.upTo k L) = E T)
    (possible : idealTable k {T | E T} ≠ 0) :
    0 < (randomTable k L).pr E ∧ ∀ F G : Table → ℝ, (∀ T : Table, T.IsFull k → F T = G (T.upTo k L)) →
      ∫ T, F T ∂(idealTable k)[|{T | E T}] = ((randomTable k L).cond E).ex G := by
  classical
  have same : {T | E T} =ᵐ[idealTable k] {T : Table | E (T.upTo k L)} := (ae_isFull k).mono fun T hT => (hE T hT).symm
  have mass := measureReal_eq hE
  have pos : 0 < (randomTable k L).pr E := mass ▸ ENNReal.toReal_pos possible (measure_ne_top _ _)
  refine ⟨pos, fun F G hF => ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, setIntegral_congr_set same,
    ← integral_indicator (measurable_upTo E k L).setOf, Law.ex_cond pos, ← integral_upTo, ENNReal.toReal_inv,
    ← measureReal_def, mass, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact integral_congr_ae <| (ae_isFull k).mono fun T hT => by simp [Set.indicator_apply, hF T hT]

/-- Run `A` as if there were no private keys of more than `L` bits. -/
def confine (L : ℕ) (A : Alg α) : Alg α := A.subst fun q => if q.privateKey.length ≤ L then query q else ret []

theorem run_confine (hT : T.IsFull k) (A : Alg α) : (confine L A).run T.answer = A.run (T.upTo k L).answer := by
  refine (run_subst ..).trans (congrArg A.run (funext fun q => ?_))
  rw [hT.answer_upTo]
  split_ifs <;> rfl

theorem atMost_confine {A : Alg α} {n : ℕ} (h : A.AtMost n) : (confine L A).AtMost n :=
  (h.subst (c := 1) fun q => by split_ifs <;> simp).mono (by omega)

end NikeParties
