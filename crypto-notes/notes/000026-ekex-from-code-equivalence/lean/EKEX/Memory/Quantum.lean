import EKEX.Memory.Access
import EKEX.Quantum.Models

/-! # A circuit simulates a quantum machine

The circuit copies the machine's steps and replaces each access by gates. It measures no address. Instead the outcomes stay in what
it has stored, so the branches of the machine lie side by side in its state and never interfere. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {n k : ℕ} {In W ι : Type} [Bits In]

/-- Counts a gate as `g`, a query as `q` and a request for a key as `r`. -/
def QuantumStep.weigh (g q r : ℕ) : QuantumStep G n W → ℕ
  | .gate _ => g
  | .hash _ => q
  | .key _ _ => r

@[inherit_doc QuantumStep.weigh] def QuantumOperation.weigh (g q r : ℕ) : QuantumOperation G n k W → ℕ
  | .step s => s.weigh g q r
  | .access _ => 0

namespace RAM
variable [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {addressing : Addressing} {gates bits : ℕ → ℕ}

theorem run_gates (C : QCircuit G.gates ι) (H : Hash) (out : ι) (rest : List (QuantumStep G n ι)) (keys : Keys n)
    (ψ : Ket (ι → Bool)) :
    QuantumStep.run H out (C.map .gate ++ rest) keys ψ = QuantumStep.run H out rest keys (C.op *ᵥ ψ) := by
  induction C generalizing ψ with
  | nil => rw [QCircuit.op, one_mulVec]; rfl
  | cons g C ih => rw [QCircuit.op, ← mulVec_mulVec, ← ih]; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem weigh_gates (C : QCircuit G.gates ι) (rest : List (QuantumStep G n ι)) (g q r : ℕ) :
    ((C.map QuantumStep.gate ++ rest).map (QuantumStep.weigh g q r)).sum = g * C.length + (rest.map (QuantumStep.weigh g q r)).sum := by
  induction C with
  | nil => simp
  | cons _ C ih => simp only [List.map_cons, List.cons_append, List.sum_cons, ih, List.length_cons, QuantumStep.weigh]; ring

/-- The simulation from access number `t` on, for all branches `b` at once. -/
theorem simulate (S : @Storage (shortModel G) addressing k gates bits) (out : W) (T : ℕ)
    (room : ∀ t < T, 4 * (gates (t + 1) - gates t : ℝ) + 2 * Fintype.card W + bits t + bits (t + 1) ≤ Fintype.card ι)
    (ops : List (QuantumOperation G n k W)) : letI := shortModel G
    ∀ t (u : W ⊕ Idx (S.Store t) ↪ ι), t + ops.countP (fun | .access _ => true | _ => false) = T →
    ∃ (steps : List (QuantumStep G n ι)) (out' : ι) (extra : ℕ), extra + gates t ≤ gates T ∧
      (∀ g q r, (steps.map (QuantumStep.weigh g q r)).sum = g * extra + (ops.map (QuantumOperation.weigh g q r)).sum) ∧
      ∀ H keys (B : Type) [Fintype B] (seen : B → Fin t → Address k) (ψ : B → Ket ((W → Bool) × Memory k)), Injective seen →
        (∀ b s, ψ b s ≠ 0 → S.Fits (seen b) s.2) →
        QuantumStep.run H out' steps keys (∑ b, basisMap (held u fun m => qubits (S.store (seen b) m)) *ᵥ ψ b) =
          ∑ b, QuantumOperation.run addressing H out ops keys (ψ b) := by
  letI := shortModel G
  induction ops with
  | nil =>
    rintro t u rfl
    refine ⟨[], u (.inl out), 0, by simp, by simp, fun H keys B _ seen ψ distinct fits => ?_⟩
    have := outcomeProb_renamed (fun p : B × _ => held u (fun m => qubits (S.store (seen p.1) m)) p.2) (fun p => ψ p.1 p.2)
      (fun p p' h h' e => by
        have e := pad_injective u e
        obtain ⟨e₁, e₂⟩ := S.faithful (fits _ _ h) (fits _ _ h') (qubits_injective (funext fun j => congrFun e (.inr j)))
        exact Prod.ext (distinct e₁) (Prod.ext (funext fun j => congrFun e (.inl j)) e₂)) fun z => z (u (.inl out))
    rw [Fintype.sum_prod_type, outcomeProb_eq_sum_fst] at this
    simpa only [QuantumStep.run, QuantumOperation.run, basisMap_mulVec_eq, held, pad_apply, Sum.elim_inl] using this
  | cons op ops ih =>
    intro t u count
    cases op with
    | step s =>
      obtain ⟨steps, out', extra, few, weights, same⟩ := ih t u (by simpa using count)
      have keeps {B : Type} {seen : B → Fin t → Address k} {ψ : B → Ket ((W → Bool) × Memory k)}
          (fits : ∀ b s, ψ b s ≠ 0 → S.Fits (seen b) s.2) (U b s) (h : onRegisters U (ψ b) s ≠ 0) : S.Fits (seen b) s.2 :=
        have ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        fits b (z, s.2) (right_ne_zero_of_mul hz)
      have weights' (s' : QuantumStep G n ι) (e : ∀ g q r, s'.weigh g q r = s.weigh g q r) (g q r) :
          ((s' :: steps).map (QuantumStep.weigh g q r)).sum =
            g * extra + ((QuantumOperation.step s :: ops).map (QuantumOperation.weigh g q r)).sum := by
        simp only [List.map_cons, List.sum_cons, weights, e]; exact add_left_comm ..
      cases s with
      | gate g =>
        refine ⟨_, out', extra, few, weights' (.gate ⟨g.gate, g.mem, g.wires.trans (Embedding.inl.trans u)⟩) fun _ _ _ => rfl,
          fun H keys B _ seen ψ distinct fits => ?_⟩
        simp only [QuantumStep.run, QuantumOperation.run, PlacedGate.op, ← onWires_onWires _ g.wires, mulVec_sum, onWires_held]
        exact same H keys B seen _ distinct (keeps fits _)
      | hash w =>
        refine ⟨_, out', extra, few, weights' (.hash (w.trans (Embedding.inl.trans u))) fun _ _ _ => rfl,
          fun H keys B _ seen ψ distinct fits => ?_⟩
        simp only [QuantumStep.run, QuantumOperation.run, ← onWires_onWires _ w, mulVec_sum, onWires_held]
        exact same H keys B seen _ distinct (keeps fits _)
      | key j w =>
        refine ⟨_, out', extra, few, weights' (.key j (w.trans (Embedding.inl.trans u))) fun _ _ _ => rfl,
          fun H keys B _ seen ψ distinct fits => ?_⟩
        have asks (request : Fin 2 → Bool) : proj (fun z : ι → Bool => ∀ i, z (w.trans (Embedding.inl.trans u) (.inl i)) = request i) =
            onWires (Embedding.inl.trans u) (proj fun z : W → Bool => ∀ i, z (w (.inl i)) = request i) := by
          rw [proj, proj, onWires_diagonal]; rfl
        simp only [QuantumStep.run, QuantumOperation.run, asks, mulVec_mulVec, ← onWires_onWires _ w, ← onWires_mul]
        simp only [mulVec_sum, onWires_held]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => same H _ B seen _ distinct (keeps fits _)
    | access w =>
      have count : t + 1 + ops.countP (fun | .access _ => true | _ => false) = T := by
        rw [← count, List.countP_cons_of_pos rfl]; exact Nat.add_right_comm t 1 _
      obtain ⟨v, C, length, does⟩ := exists_gates (S.access w
        (fun p : {p : (Fin t → Address k) × (W → Bool) × Memory k // S.Fits p.1 p.2.2} => p.1.1) (·.1.2) (·.2)) u
        (by rw [S.len_eq, S.len_eq]; exact room t (by omega))
      obtain ⟨steps, out', extra, few, weights, same⟩ := ih (t + 1) v count
      have length : C.length + gates t ≤ gates (t + 1) := by rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith
      refine ⟨C.map .gate ++ steps, out', C.length + extra, by omega, fun g q r => ?_, fun H keys B _ seen ψ distinct fits => ?_⟩
      · rw [weigh_gates, weights, List.map_cons, List.sum_cons, QuantumOperation.weigh]; ring
      -- Each branch splits into one for each outcome.
      have branches := same H keys (B × Address k) (fun b => Fin.cons b.2 (seen b.1))
        (fun b => basisMap (accessAt w) *ᵥ proj (fun s => addressing.outcome (fun i => s.1 (w (.inl i))) = b.2) *ᵥ ψ b.1)
        (fun b b' e => Prod.ext (distinct (funext fun i => congrFun e i.succ)) (congrFun e 0)) fun b s' h => by
          obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          obtain rfl : s' = accessAt w s := by_contra fun ne => left_ne_zero_of_mul hs (ite_eq_right ne)
          have hs := right_ne_zero_of_mul hs
          rw [proj_mulVec, Ne, ite_eq_right_iff, Classical.not_imp] at hs
          exact hs.1 ▸ S.fits_access (fits _ _ hs.2) w
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at branches
      rw [run_gates, mulVec_sum]
      refine (congrArg _ (Finset.sum_congr rfl fun b _ => ?_)).trans branches
      simp only [mulVec_mulVec _ (basisMap _) (basisMap _), basisMap_mul_basisMap]
      simp only [basisMap_mulVec_eq, mulVec_sum, mulVec_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [proj_mulVec, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases zero : ψ b s = 0
      · rw [zero, zero_smul, zero_smul]
      · exact congrArg _ (does ⟨(seen b, s), fits b s zero⟩)

/-- **The simulation,** from a table that counts as `t` earlier accesses. -/
theorem exists_circuit (S : @Storage (shortModel G) addressing k gates bits) (M : QuantumMachine G k In n) {t N : ℕ}
    {seen : Fin t → Address k} (fits : letI := shortModel G; S.Fits seen M.table) (first : 2 * M.wires + 5 * bits t ≤ N)
    (room : ∀ s < t + M.accesses, 4 * (gates (s + 1) - gates s : ℝ) + 2 * M.wires + bits s + bits (s + 1) ≤ N) :
    ∃ (E : QuantumEve G In n) (extra : ℕ), E.strategy = M.strategy addressing ∧ E.wires = N ∧
      extra ≤ bits t + gates (t + M.accesses) ∧
      ∀ g q r, (E.steps.map (QuantumStep.weigh g q r)).sum = g * extra + (M.steps.map (QuantumOperation.weigh g q r)).sum := by
  letI := shortModel G
  obtain ⟨u⟩ : Nonempty (Fin M.wires ⊕ Idx Unit ↪ Fin N) :=
    Embedding.nonempty_of_card_le (by simp only [Fintype.card_sum, Fintype.card_fin, card_idx, len_unit]; omega)
  have load : Rewrites (bits t) (fun x : In => (M.start x, ())) fun x => (M.start x, S.store seen M.table) :=
    ((Rewrites.append (s := 0) (IsProj.const (S.store seen M.table)).hasCirc fun _ : In => ()).within (fun x => M.start x) fun w => by
      have nothing : tally (fun _ : In => ()) w = 0 := Finset.sum_eq_zero fun j => Empty.elim j
      simp only [tally_pair]; omega).mono (by simp [S.len_eq])
  obtain ⟨v, C, length, does⟩ := exists_gates load u (by
    simp only [Fintype.card_fin, len_unit, S.len_eq]; exact_mod_cast (by omega : 4 * bits t + 2 * M.wires + 0 + bits t ≤ N))
  have length : C.length ≤ bits t := by exact_mod_cast length
  obtain ⟨steps, out, extra, few, weights, same⟩ :=
    simulate (ι := Fin N) S M.output (t + M.accesses) (by simpa only [Fintype.card_fin] using room) M.steps t v
      (congrArg (t + ·) (List.countP_congr fun op _ => by cases op <;> rfl))
  let E : QuantumEve G In n := ⟨N, extend u (Sum.elim M.input fun _ => none) fun _ => none, C.map .gate ++ steps, out⟩
  refine ⟨E, C.length + extra, ?_, rfl, by omega, fun g q r => by rw [weigh_gates, weights]; ring⟩
  ext H x keys
  have start : Shared.Quantum.pad u (Sum.elim (M.start x) (qubits ())) = E.start x :=
    pad_eq (fun | .inl j => congrArg (Option.elim · false (wiresOf x))
                    (u.injective.extend_apply (Sum.elim M.input fun _ => none) (fun _ => none) (.inl j))
                | .inr j => Empty.elim j)
      fun i hi => congrArg (Option.elim · false (wiresOf x))
        (extend_apply' (f := u) (Sum.elim M.input fun _ => none) (fun _ => none) i hi)
  have := same H keys Unit (fun _ => seen) (fun _ => ket (M.start x, M.table)) (fun _ _ _ => rfl) fun _ s h => by
    rwa [show s = (M.start x, M.table) from by_contra fun ne => h (ket_of_ne ne)]
  rw [Fintype.sum_unique, Fintype.sum_unique, basisMap_mulVec_ket, held, ← does, start, ← run_gates] at this
  exact this

end RAM
end EKEX
