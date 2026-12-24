import CollisionMemory.Tests.Unitaries
import Shared.LinearAlgebra.Loewner
import Shared.Quantum.Mixed.Purification

/-!
# The model contains algorithms that measure, discard and print

A channel with Kraus operators `K e` is the isometry that writes `e` to the record. The density matrix of the memory is then a
sum over the records.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
variable {X Y L R Work Pair : Type} [Fintype X] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem sum_records {V : Type} [AddCommMonoid V] {n : ℕ} {Entry : Type} [Fintype Entry] (φ : (Fin (n + 1) → Entry) → V) :
    ∑ record, φ record = ∑ record, ∑ e, φ (Fin.snoc record e) := by
  rw [sum_comm, ← (Fin.snocEquiv fun _ => Entry).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The pairs in a record whose first entry is blank. -/
def printed [DecidableEq Pair] {Entry : Type} {t : ℕ} (label : Entry → Finset Pair) (record : Fin (t + 1) → Entry) :
    Finset Pair := univ.biUnion fun i => if i.val = 0 then ∅ else label (record i)

theorem printed_snoc [DecidableEq Pair] {Entry : Type} {t : ℕ} (label : Entry → Finset Pair) (record : Fin (t + 1) → Entry)
    (e : Entry) : printed label (Fin.snoc record e : Fin (t + 2) → Entry) = printed label record ∪ label e := by
  ext p
  simp only [printed, mem_biUnion, mem_univ, true_and, mem_union]
  rw [Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

namespace Computation
variable (A : Computation X Y) (f : X → Y)

/-- The part of the density matrix of the memory that comes with a given record. -/
def part (t : ℕ) (record : Fin (t + 1) → A.Entry) : Op A.Memory :=
  ketbra (fun m => A.state t f (m, record)) fun m => A.state t f (m, record)

/-- The operator that a step applies to the memory when it writes `e`. -/
def kraus (t : ℕ) (e : A.Entry) : Op A.Memory := of fun m => A.step t (m, e)

theorem part_succ (t : ℕ) (record : Fin (t + 1) → A.Entry) (e : A.Entry) : A.part f (t + 1) (Fin.snoc record e) =
    A.kraus t e * ((A.query t).op f * A.part f t record * ((A.query t).op f)ᴴ) * (A.kraus t e)ᴴ := by
  simp only [part, state_succ, mul_ketbra, ketbra_mul, conjTranspose_conjTranspose, mulVec_mulVec]
  rfl

theorem sum_part_zero : ∑ record, A.part f 0 record = traceRight (ketbra A.start A.start) := by
  ext m m'
  rw [Matrix.sum_apply]
  exact (Equiv.funUnique (Fin 1) A.Entry).sum_comp fun e => ketbra A.start A.start (m, e) (m', e)

theorem runChannels_eq {O : Op A.Memory} {Φ : ℕ → Op A.Memory → Op A.Memory} (oracle : ∀ t, (A.query t).op f = O)
    (channel : ∀ t ρ, Φ t ρ = ∑ e, A.kraus t e * ρ * (A.kraus t e)ᴴ) (t : ℕ) :
    runChannels (traceRight (ketbra A.start A.start)) Φ O t = ∑ record, A.part f t record := by
  induction t with
  | zero => exact (A.sum_part_zero f).symm
  | succ t ih =>
    rw [runChannels, ih, channel, sum_records (A.part f (t + 1)), sum_comm]
    simp only [part_succ, oracle, Finset.mul_sum, Finset.sum_mul]

theorem runPrinting_eq [Fintype Pair] [DecidableEq Pair] {O : Op A.Memory} {Φ : ℕ → Finset Pair → Op A.Memory → Op A.Memory}
    (label : A.Entry → Finset Pair) (oracle : ∀ t, (A.query t).op f = O)
    (instrument : ∀ t new ρ, Φ t new ρ = ∑ e ∈ univ.filter fun e => label e = new, A.kraus t e * ρ * (A.kraus t e)ᴴ) (t : ℕ)
    (o : Finset Pair) : runPrinting (traceRight (ketbra A.start A.start)) Φ O t o =
      ∑ record ∈ univ.filter fun record => printed label record = o, A.part f t record := by
  induction t generalizing o with
  | zero =>
    have nothing (record : Fin 1 → A.Entry) : printed label record = ∅ := by ext; simp [printed]
    rw [runPrinting, ← A.sum_part_zero f]
    simp only [nothing]
    split_ifs with h
    · rw [filter_true_of_mem fun _ _ => h.symm]
    · rw [filter_false_of_mem fun _ _ => Ne.symm h, sum_empty]
  | succ t ih =>
    rw [runPrinting, sum_filter, sum_records (n := t + 1), ← sum_fiberwise univ (printed (t := t) label)]
    refine sum_congr rfl fun old _ => ?_
    rw [sum_comm, ← sum_fiberwise univ label]
    refine sum_congr rfl fun new _ => ?_
    simp only [instrument, ih, Finset.mul_sum, Finset.sum_mul, printed_snoc, part_succ, oracle]
    split_ifs with h
    · exact sum_congr rfl fun e he => sum_congr rfl fun r hr => by rw [(mem_filter.1 he).2, (mem_filter.1 hr).2, ite_eq_left h]
    · exact (sum_eq_zero fun e he => sum_eq_zero fun r hr => by rw [(mem_filter.1 he).2, (mem_filter.1 hr).2, ite_eq_right h]).symm

end Computation

theorem exists_controlled_query [DecidableEq X] [Fintype Work] [DecidableEq Work] {U : X → Y → Op Work}
    (unitary : ∀ j y, IsUnitary (U j y)) : ∃ Q : Query X Y (X × Work), ∀ f, Q.op f = controlled fun j => U j (f j) :=
  exists_query Prod.fst _ (fun _ => isIsometry_controlled fun _ => unitary _ _) (fun _ _ _ ne => ite_eq_right ne)
    fun f a b => by by_cases h : a.1 = b.1 <;> simp [controlled, h]

/-- A mixed start is a pure state of the memory and the first entry. -/
theorem exists_start (blank : R) {ρ : Op L} (density : IsDensity ρ) :
    ∃ start : Ket (L × R × L), IsState start ∧ traceRight (ketbra start start) = ρ := by
  obtain ⟨ψ, unit, rfl⟩ := density.exists_purification
  refine ⟨fun z => if z.2.1 = blank then ψ (z.1, z.2.2) else 0, Eq.trans ?_ unit, ?_⟩
  · simp only [normSq, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_eq_single blank (fun _ _ ne => by simp [ne]) (by simp)]
    simp
  · ext m m'
    simp only [traceRight_apply, ketbra_apply, Fintype.sum_prod_type]
    rw [sum_eq_single blank (fun _ _ ne => by simp [ne]) (by simp)]
    simp

open scoped Kronecker ComplexOrder in
theorem covers_channels : CoversChannels := by
  intro X Y Work Out _ _ _ _ _ T S U ρ Φ effect space unitary density channel povm
  obtain ⟨Q, hQ⟩ := exists_controlled_query unitary
  obtain ⟨blank⟩ := density.nonempty
  obtain ⟨start, unit, rfl⟩ := exists_start blank density
  choose V isometry dilates using fun t => (channel t).exists_isometry
  let A : Computation X Y := ⟨X × Work, (X × Work) × X × Work, start, unit, fun _ => Q, V, isometry⟩
  let Record := Fin (T + 1) → (X × Work) × X × Work
  have ignoring : IsPOVM fun o => effect o ⊗ₖ (1 : Op Record) := by
    refine ⟨fun o => (povm.posSemidef o).kronecker PosSemidef.one, ?_⟩
    rw [← one_kronecker_one, ← povm.sum_eq_one]
    ext a b
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  let P : Program X Y Out := ⟨A, T, _, ignoring⟩
  refine ⟨P.toAlgorithm, P.toAlgorithm_within le_rfl space, fun f o => ?_⟩
  let ψ : Ket ((X × Work) × Record) := A.state T f
  have final : runChannels (traceRight (ketbra start start)) Φ (controlled fun j => U j (f j)) T = traceRight (ketbra ψ ψ) :=
    (A.runChannels_eq f (Φ := Φ) (fun _ => hQ f)
      (fun t σ => (dilates t σ).trans (traceRight_dilation (A.kraus t) σ)) T).trans
        (Matrix.ext fun _ _ => Matrix.sum_apply _ _ _ _)
  rw [final, expectation_traceRight, expectation_ketbra]
  exact (sum_eq_single o (fun _ _ ne => ite_eq_right ne) (by simp)).trans (ite_eq_left rfl)

/-- An instrument writes its outcome to the record, along with whatever it discards. -/
theorem exists_step_of_isInstrument {Φ : R → Op L → Op L} (instrument : IsInstrument Φ) :
    ∃ K : (R × R × L) × L → Op L, IsIsometry (dilation K) ∧
      ∀ a ρ, Φ a ρ = ∑ e ∈ univ.filter fun e : (R × R × L) × L => e.1.1 = a, K e * ρ * (K e)ᴴ := by
  obtain ⟨V, isometry, dilates⟩ := instrument.exists_isometry
  let order : L × (R × R × L) × L ≃ (R × L) × (R × L) × L :=
    ⟨fun z => ((z.2.1.1, z.1), z.2.1.2, z.2.2), fun z => (z.1.2, (z.1.1, z.2.1), z.2.2), fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun e => of fun m => V (order (m, e)),
    isIsometry_of_normSq fun ψ => (normSq_comp_equiv (V *ᵥ ψ) order).trans (isometry.normSq_mulVec ψ), fun a ρ => ?_⟩
  refine ((dilates a ρ).trans (traceRight_dilation (fun x => of fun m => V ((a, m), x)) ρ)).trans ?_
  refine sum_bij (fun x _ => ((a, x.1), x.2)) (fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩)
    (fun _ _ _ _ h => congrArg (fun e : (R × R × L) × L => (e.1.2, e.2)) h) (fun e he => ?_) fun _ _ => rfl
  exact ⟨(e.1.2, e.2), mem_univ _, by rw [← (mem_filter.1 he).2]⟩

/-- The program that reads its output from the record. -/
def Computation.reading {Out : Type} [Fintype Out] (A : Computation X Y) (T : ℕ) (out : (Fin (T + 1) → A.Entry) → Out) :
    Program X Y Out where
  toComputation := A
  queries := T
  measurement o := proj fun z : A.Memory × (Fin (T + 1) → A.Entry) => out z.2 = o
  isPOVM := isPOVM_proj _

theorem Computation.prob_reading {Out : Type} [Fintype Out] [DecidableEq Out] (A : Computation X Y) (T : ℕ)
    (out : (Fin (T + 1) → A.Entry) → Out) (f : X → Y) (o : Out) :
    (A.reading T out).prob f (· = o) = (∑ record ∈ univ.filter fun record => out record = o, A.part f T record).trace.re := by
  have born : (A.reading T out).prob f (· = o) = outcomeProb (A.state T f) fun z => out z.2 = o := by
    rw [outcomeProb_eq_normSq, normSq_projection_mulVec (isProjection_proj _)]
    exact (sum_eq_single o (fun _ _ ne => ite_eq_right ne) (by simp)).trans (ite_eq_left rfl)
  rw [born, outcomeProb_eq_sum_snd, trace_sum, Complex.re_sum, sum_filter]
  refine sum_congr rfl fun record _ => ?_
  split_ifs with eq
  · simp only [eq, outcomeProb_true, Computation.part, trace_ketbra, normSq_eq_re]
  · simp only [eq, outcomeProb_false]

theorem Computation.writeOnly_reading [DecidableEq X] (A : Computation X Y) (T : ℕ) (label : A.Entry → Finset (X × X)) :
    (A.reading T (printed label)).toAlgorithm.WriteOnly := fun P h => by
  rw [Program.eq_of_mem_support h]
  exact ⟨fun i e => if i.val = 0 then ∅ else label e, fun _ => rfl⟩

theorem covers_printing : CoversPrinting := by
  intro X Y Work _ _ _ _ T S U ρ Φ space unitary density instrument
  obtain ⟨Q, hQ⟩ := exists_controlled_query unitary
  obtain ⟨blank⟩ := density.nonempty
  obtain ⟨start, unit, rfl⟩ := exists_start ((∅ : Finset (X × X)), (∅ : Finset (X × X)), blank) density
  choose K isometry dilates using fun t => exists_step_of_isInstrument (instrument t)
  let A : Computation X Y := ⟨X × Work, (Finset (X × X) × Finset (X × X) × X × Work) × X × Work, start, unit, fun _ => Q,
    fun t => dilation (K t), isometry⟩
  let label (e : A.Entry) : Finset (X × X) := e.1.1
  refine ⟨_, (A.reading T (printed label)).toAlgorithm_within le_rfl space, A.writeOnly_reading T label, fun f o => ?_⟩
  exact (A.prob_reading T (printed label) f o).trans
    (congrArg (·.trace.re) (A.runPrinting_eq f (Φ := Φ) label (fun _ => hQ f) dilates T o).symm)

end CollisionMemory
