import EKEM.Machine.Attacker.Queries
import Shared.Probability.Bernoulli

/-! # Running the attacker

One run costs what the attacker costs when each of its queries is charged the host's steps. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum Machine
open Complexity (F2 Bits Idx bit len)

variable {A : Program Query} {X α σ κ : Type} [Bits α] [Bits σ] {c : Computer}

theorem Program.caughtFrom_bounds {W : World} {Z target : Marks} (le : ∀ s kind q, target s kind q → Z s kind q)
    (input t l m s φ) : 0 ≤ A.caughtFrom W Z target input t l m s φ ∧ A.caughtFrom W Z target input t l m s φ ≤
      normSq φ := by
  have nonneg := normSq_nonneg φ
  induction t generalizing l m s φ with
  | zero => cases l <;> exact ⟨le_rfl, nonneg⟩
  | succ t ih =>
    replace ih (l m s φ) := ih l m s φ (normSq_nonneg φ)
    obtain _ | l := l
    · exact ⟨le_rfl, nonneg⟩
    by_cases elementary : (A.instr l).operation = .elementary
    · rw [A.caughtFrom_elementary elementary default, ← (A.instr l).sum_normSq_act default φ]
      exact ⟨mul_nonneg (Instr.weight_nonneg _) (Finset.sum_nonneg fun _ _ => (ih ..).1),
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => (ih ..).2) (Instr.weight_nonneg _)⟩
    classical
    have query (kind q) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ normSq φ) :
        0 ≤ (if target s kind q then normSq φ else 0) + (if Z s kind q then 0 else r) ∧
          (if target s kind q then normSq φ else 0) + (if Z s kind q then 0 else r) ≤ normSq φ := by
      have := le s kind q
      split_ifs <;> first | contradiction | tauto | (constructor <;> linarith [hr.1, hr.2])
    rw [Program.caughtFrom]
    generalize A.instr l = o at elementary
    cases o with
    | hash => exact query _ _ (ih ..)
    | ask kind question _ =>
      refine query _ _ ?_
      cases W.answer s kind (question.read m)
      exacts [⟨le_rfl, nonneg⟩, ih ..]
    | superposedHash a b wires =>
      refine ⟨add_nonneg (normSq_nonneg _) (ih ..).1, (add_le_add le_rfl (ih ..).2).trans ?_⟩
      rw [onWires_xorOracle, (isIsometry_basisMap (involutive_answered _ _).injective).normSq_mulVec,
        ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq,
        ← outcomeProb_add_not φ fun z => Z s none (.ofFn fun i => z (wires (.inl i)))]
      exact add_le_add (outcomeProb_mono _ fun _ => le _ _ _) le_rfl
    | _ => exact (elementary rfl).elim

namespace Host
variable (h : Host X α σ κ) {cost T T' : ℕ}

/-- The probability that a run is interrupted in the target. -/
def caught (A : Program Query) (T : ℕ) (x : X) : ℝ :=
  A.caughtFrom (h.world x) (h.marks x) (h.target x) (h.table h.input x) T A.start (fun _ => false) [] zeros

variable {h}

theorem Answers.caught_bounds (answers : h.Answers cost) (x : X) : 0 ≤ h.caught A T x ∧ h.caught A T x ≤ 1 :=
  (A.caughtFrom_bounds (answers.target_le x) ..).imp_right (·.trans_eq (normSq_ket _))

theorem Answers.samples (answers : h.Answers cost) (runs : c.Runs A) (fits : A.QueriesFit maxQuery)
    (steps : A.CostsAtMost (fun _ => 1) T) {charge : Operation → ℕ} (costs : A.CostsAtMost charge T')
    (one : 1 ≤ charge .elementary) (each : ∀ s a b, 1 + cost ≤ charge (.query s a b)) :
    Samples c h.hash h.table h.arg (fun x => coin (h.caught A T x)) T' := by
  obtain ⟨time, le, halts⟩ := costs
  obtain ⟨length, le', finishes⟩ := steps
  refine ⟨Part A.Array (Idx σ), A.Qubit ⊕ A.Qubit × Fin cost, inferInstance, fun _ => (.hit, 0), _, time, le,
    fun eq => ⟨Sum.elim (runs eq).1 fun q => (runs eq).1 q.1⟩, fun Array Qubit _ _ layout => ?_⟩
  let L : Cage A α σ κ cost Array Qubit := ⟨layout⟩
  have line (l) : HasChart (charge (A.instr l).operation - 1) fun H input V' V =>
      Follows (L.head h (A.instr l)) H input (V (some l)) (fun b => bif b then V (A.instr l).target else V') →
        L.Simulates h l (charge (A.instr l).operation) H input (V (some l)) V := by
    cases eq : (A.instr l).operation with
    | elementary =>
      refine (HasChart.goto (A.next l)).mono (Nat.zero_le _) ?_
      rintro H input _ V rfl step
      exact (Cage.simulates_elementary eq step).mono one
    | query s a b =>
      have : L.head h (A.instr l) = .jump L.hit none ∧ (A.instr l).target = none := by
        generalize A.instr l = o at eq
        cases o <;> first | exact ⟨rfl, rfl⟩ | cases eq
      rw [this.1, this.2]
      exact (L.query answers fits (l := l) (by simp [eq])).mono (by have := each s a b; omega)
        fun _ _ _ _ sim step => (sim.jump step).mono (each s a b)
  have positive (o) : 1 ≤ charge o := by cases o; exacts [one, (Nat.le_add_right ..).trans (each ..)]
  refine (HasChart.flowchart (fun l => L.head h (A.instr l))
    (fun _ => fits_of_elementary (L.operation_head h _)) A.start
    (fun l => (A.instr l).target) line).mono (Finset.sum_le_sum fun l _ => ?_) ?_
  · rw [price, L.operation_head, solverSteps, Nat.add_sub_cancel' (positive _)]
  rintro H input _ out ⟨V, rfl, last, lines⟩
  have sim (l) : L.Simulates h l _ H input (V (some l)) V := let ⟨_, step, sim⟩ := lines l; sim step
  rw [← last]
  refine ⟨fun M₀ u blank exit => ?_, fun x M₀ hash_eq blank given Z g apart exit ψ clean => ?_⟩
  · have all {l m t} (halts : A.HaltsWithin charge (contents (L.place h.input) input M₀) l m t) :
        ∀ M, Changes (cells L.own) M₀ M → L.view M = m → (V l).halts M (t + u) := by
      induction halts with
      | halt => exact fun M ch _ => (V none).mono (exit M ch) (by omega)
      | @step l m t _ ih =>
        rintro M ch rfl
        rw [Nat.add_assoc]
        exact (sim l).halts M _ (fun M' ch' => (V none).mono (exit M' (ch.trans ch')) (by omega)) fun y M' ch' eq =>
          ih y M' (ch.trans ch') (by rw [eq, ch.contents (L.place_apart _)])
    exact all (halts _) M₀ .refl (funext fun _ => blank _ _)
  · obtain ⟨lift, rfl, op, lifted⟩ := exists_lift L.qubit (Z := Z ∪ L.blank) (ψ := ψ)
      (clean.mono (by
        rintro q ((hq | hq) | ⟨_, eq⟩)
        exacts [.inl hq, let ⟨_, _, eq⟩ := Finset.mem_map.1 hq; .inr ⟨_, eq⟩, .inr ⟨_, eq⟩]))
      (by simp [Cage.qubit, Cage.blank, L, apart])
    let trial : L.Trial h H input (V none) := ⟨x, M₀, lift, (g · * normSq (lift zeros)), hash_eq, given, op,
      fun φ => (lifted φ).1.mono Set.subset_union_right, fun M φ ch => by
        rw [mul_assoc, mul_comm _ (normSq φ), ← (lifted φ).2]
        exact exit _ M ch (fun _ => (toBool_bit () _).symm) _ ((lifted φ).1.mono Set.subset_union_left)⟩
    have all {l m t} (halts : A.HaltsWithin (fun _ => 1) (h.table h.input x) l m t) : trial.Right (V l) t l m := by
      induction halts with
      | @halt _ t =>
        exact fun s M φ ready _ => by simpa [Program.caughtFrom, ready.hit] using trial.exit M φ ready.changes
      | @step l m t _ ih => exact Nat.add_comm t 1 ▸ (sim l).right trial t m ih
    refine (congrArg ((V A.start).yields M₀ _) ?_).mp (all ((finishes _).mono (u := T) (by omega)) [] M₀ zeros
      ⟨.refl, fun j => (blank _ _).trans (congrArg F2.toBool (answers.start x j)).symm, blank _ _⟩
      (funext fun _ => blank _ _))
    rw [ex_coin (answers.caught_bounds x).1 (answers.caught_bounds x).2, show normSq zeros =
      1 from normSq_ket _, caught]
    dsimp only [trial]
    ring

end Host

/-- Repeat a subroutine `m` times, and accept if it ever accepts. -/
theorem Samples.atLeastOnce {hash : X → Hash} {table : κ → X → ℕ → Bool} {u : X → α} {η : X → ℝ} {t : ℕ}
    (h : Samples c hash table u (fun x => coin (η x)) t) (bounds : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    Samples c hash table u (fun x => coin (1 - (1 - η x) ^ m)) (m * (t + 26)) := by
  induction m, hm using Nat.le_induction with
  | base => exact (h.congr (by simp)).mono (by omega)
  | succ m _ ih =>
    have either := Samples.of_computes (c := c) (hash := fun p : (X × Bool) × Bool => hash p.1.1)
      (table := fun k p => table k p.1.1) (u := fun p => (p.1.2, p.2))
      (.gates le_rfl (Complexity.HasCirc.boolOp or (Complexity.IsProj.id.fst.hasCirc (s := 0))
        (Complexity.IsProj.id.snd.hasCirc (s := 0))))
    refine ((ih.bind ((h.call (Prod.fst : X × Bool → X) (u' := fun p => (u p.1, p.2)) (table' := fun k p => table k p.1)
      Sum.inl id (fun _ _ => rfl) fun _ _ => rfl).bind (either.call id (Sum.map Sum.inr id) id
        (by rintro _ (_ | _) <;> rfl) fun _ _ => rfl))).congr fun x => Law.ext' fun φ => ?_).mono ?_
    · have all (k : ℕ) (φ) := ex_coin (p := 1 - (1 - η x) ^ k)
        (sub_nonneg.2 (pow_le_one₀ (by linarith [(bounds x).2]) (by linarith [(bounds x).1])))
        (sub_le_self _ (pow_nonneg (by linarith [(bounds x).2]) _)) φ
      change (coin _).ex (fun a => (coin _).ex fun b => φ (a || b)) = _
      simp only [all, ex_coin (bounds x).1 (bounds x).2, Bool.true_or, Bool.false_or]
      ring
    · simp only [Complexity.len_prod, Complexity.len_bool, Nat.succ_mul m]
      omega

end EKEM
