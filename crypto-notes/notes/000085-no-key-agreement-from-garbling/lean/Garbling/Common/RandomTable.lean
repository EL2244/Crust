import Garbling.Common.Locality
import Garbling.Definitions.Attack
import Shared.Cryptography.Ideal.Protocols
import Shared.Probability.Measure.Distance

/-!
# The random table and its finite parts

Whatever depends only on the entries in a finite set `s` is measurable, and has the same law for the whole random table
as for `tableOn mode s`. This applies to every experiment of bounded cost.
-/

noncomputable section
namespace Garbling
open Cryptography MeasureTheory Classical

deriving instance Countable for Shape, LabeledCircuit, GarbledPair, Query, Answer

variable {mode : Mode} {s : Finset Query}

instance : IsProbabilityMeasure (randomTable mode) := by unfold randomTable; infer_instance

/-- Independent samples from finite laws are distributed by the product measure. -/
theorem toMeasure_pi {ι : Type} [Fintype ι] (μ : ι → Law Answer) :
    (Law.pi μ).toMeasure = .pi fun i => (μ i).toMeasure := by
  refine ext_iff_measureReal_singleton.2 fun x => ?_
  rw [Law.toMeasure_real _ (.singleton x), Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  exact (Law.mass_pi μ x).trans (Finset.prod_congr rfl fun i _ => ((μ i).toMeasure_real (.singleton (x i))).symm)

theorem measurable_of_dependsOn {α : Type} [MeasurableSpace α] [Nonempty α] {φ : Table → α} (h : DependsOn φ s) :
    Measurable φ := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 h
  exact (measurable_of_countable g).comp s.measurable_restrict

theorem integral_randomTable {φ : Table → ℝ} (h : DependsOn φ s) :
    ∫ H, φ H ∂randomTable mode = (tableOn mode s).ex φ := by
  obtain ⟨g, rfl⟩ : ∃ g : (s → Answer) → ℝ, φ = fun H => g (s.restrict H) := dependsOn_iff_exists_comp.1 h
  rw [randomTable, integral_restrict_infinitePi _ (measurable_of_countable g).aestronglyMeasurable, ← toMeasure_pi,
    Law.integral_toMeasure _ (measurable_of_countable g), tableOn, Law.ex_map]
  exact Law.ex_congr _ fun G => congrArg g (funext fun q => by simp)

theorem randomTable_real {E : Table → Prop} (h : DependsOn E s) :
    (randomTable mode).real {H | E H} = (tableOn mode s).pr E := by
  rw [← integral_indicator_one (measurable_of_dependsOn h).setOf]
  exact integral_randomTable (φ := fun H => if E H then 1 else 0) fun _ _ agree => by simp only [h agree]

/-- In almost every table, every entry is of the right kind and length. -/
theorem ae_possible (mode : Mode) : ∀ᵐ H ∂randomTable mode, ∀ q, H q ∈ (entry mode q).support := by
  refine ae_all_iff.2 fun q => ?_
  rw [ae_iff, ← measureReal_eq_zero_iff, randomTable_real (s := {q}) fun _ _ agree => by simp_all]
  exact Law.pr_eq_zero_iff.2 fun H mem => not_not.2 (by simpa using mem_support_tableOn.1 mem q)

/-! ## Protocols and eavesdroppers -/

variable {A B M K : Type} {F : Format} {P : OracleProtocol Query Answer A B M K} {E : Eavesdropper M K} {n c L : ℕ}

theorem execution_dependsOn (cost : ProtocolCost P Query.length n) (parties : n ≤ L) :
    DependsOn (fun H => execution P (oracle F H)) (queriesUpTo L) := by
  refine fun H' H same => Law.ext' fun φ => ?_
  simp only [execution, Law.ex_bind, Law.ex_map]
  refine P.secretA.ex_congr_support fun a ha => P.secretB.ex_congr_support fun b hb => ?_
  have agree (l : List Query) (short : ∑ q ∈ l.toFinset, q.length ≤ L) q (mem : q ∈ l) : oracle F H' q = oracle F H q :=
    oracle_local (fun q le => same q (mem_queriesUpTo.2 le))
      ((Finset.single_le_sum_of_canonicallyOrdered (List.mem_toFinset.2 mem)).trans short)
  have total := (cost (oracle F H) a ha b hb).trans parties
  have alice := agree _ (le_of_add_le_left total)
  have bob := agree _ (le_of_add_le_right total)
  have transcript := P.transcript_paste rfl alice bob
  exact congrArg φ (Prod.ext transcript (Prod.ext (P.viewA_congr transcript alice).2 (P.viewB_congr transcript bob).2))

theorem eavesdropping_dependsOn (cost : ProtocolCost P Query.length n) (cheap : EveCost E c) (parties : n ≤ L)
    (eve : c ≤ L) : DependsOn (eavesdropping F P E) (queriesUpTo L) := by
  intro H' H same
  simp only [eavesdropping, execution_dependsOn (F := F) cost parties same]
  refine Law.bind_congr _ fun o => Law.map_congr_support _ fun alg mem => ?_
  rw [QueryAlg.run_congr fun q hq => eveOracle_local (fun q le => same q (mem_queriesUpTo.2 le))
    ((cost_le_of_mem_asked (cheap _ _ mem) hq).trans eve)]

/-- Whether Eve breaks a protocol can be seen on any part of the table that covers what she and the parties can afford to
ask. -/
theorem breaksWithLoss_iff {δ : ℝ} (cost : ProtocolCost P Query.length n) (cheap : EveCost E c) (parties : n ≤ L)
    (eve : c ≤ L) :
    BreaksWithLoss mode F P E δ ↔ Close δ ((tableOn mode (queriesUpTo L)).bind fun H => execution P (oracle F H))
      ((tableOn mode (queriesUpTo L)).bind (eavesdropping F P E)) := by
  refine forall_congr' fun event => ?_
  rw [integral_randomTable fun _ _ same => congrArg (Law.pr · event) (execution_dependsOn (F := F) cost parties same),
    integral_randomTable fun _ _ same =>
      congrArg (Law.pr · event) (eavesdropping_dependsOn (F := F) cost cheap parties eve same)]
  rfl

end Garbling
