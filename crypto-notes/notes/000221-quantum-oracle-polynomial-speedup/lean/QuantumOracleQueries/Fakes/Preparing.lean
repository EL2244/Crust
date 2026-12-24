import QuantumOracleQueries.Background.Approximating
import QuantumOracleQueries.Fakes.Fakeable
import QuantumOracleQueries.Fakes.GateByGate
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.EfficientIndependence
import Shared.Quantum.Circuits.Conditions

/-!
# Eve can prepare a fake efficiently

This is Step 1 in the proof of Theorem 6.1(b). One circuit with no oracle runs the attack on a fake. It draws the seed of a
function of limited independence with Hadamard gates, and replaces each query by a reversible circuit that evaluates the
function, reprogrammed by the answers so far.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {n m q t : α → ℕ}

/-! ## A short seed -/

/-- A `k`-wise independent oracle can be evaluated in polynomial time from a seed of polynomial length. -/
theorem exists_independent_oracle {k : α → ℕ} (hn : PTime e n) (hm : PTime e m) (hk : PTime e k) :
    ∃ (s : α → ℕ) (G : ∀ a, BitString (s a) → Oracle (n a) (m a)), PTime e s ∧
      PTime (ext e fun a => BitString (s a) × BitString (n a)) (fun p => G p.1 p.2.1 p.2.2) ∧
      ∀ a, (law (G a)).KWiseUniform (k a) := by
  obtain ⟨s, h, hs, hh, independent⟩ := Cryptography.exists_ptime_kWiseUniform (Q := fun a => BitString (n a)) (by ptime) hk hm
  refine ⟨s, fun a r i j => F2.toBool (h a (fun u => F2.ofBool (r u)) i j), hs, by ptime, fun a S few => ?_⟩
  let bits (ι : Type) : (ι → Bool) ≃ (ι → F2) := Equiv.piCongrRight fun _ => ⟨F2.ofBool, F2.toBool, by decide, by decide⟩
  calc _ = ((law (h a)).map fun G (i : S) => G i).map (Equiv.piCongrRight fun _ => (bits _).symm) :=
        law_equiv (bits _) fun r (i : S) => (bits _).symm (h a r i)
    _ = _ := by rw [independent a S few]; exact law_bijective (Equiv.bijective _)

/-- One value of a reprogrammed oracle needs only one value of the original. -/
theorem reprogram_apply {X Y : Type} [DecidableEq X] (ρ : List (X × Y)) (G : X → Y) (i : X) :
    reprogram ρ G i = ρ.foldr (fun p y => if i = p.1 then p.2 else y) (G i) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => rw [reprogram_cons, update_apply, ih, List.foldr_cons]

/-! ## A seed in superposition is a random seed -/

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `selectedBy U` applies `U r` when the qubits `κ` hold `r`. After Hadamard gates on those qubits, `r` is uniformly random. -/
theorem outcomeProb_seeded (U : (κ → Bool) → Op (ι → Bool)) (x : ι → Bool) (E : (κ ⊕ ι → Bool) → Prop) :
    outcomeProb ((selectedBy U * onWires .inl (hadamardTransform κ)) *ᵥ ket (Sum.elim (fun _ => false) x)) E =
      (unif (κ → Bool)).ex fun r => outcomeProb (U r *ᵥ ket x) fun z => E (Sum.elim r z) := by
  classical
  have amplitude (r : κ → Bool) (z : ι → Bool) : (selectedBy U *ᵥ sideBySide (uniformKet _) (ket x)) (Sum.elim r z) =
      uniformKet _ r * (U r *ᵥ ket x) z :=
    (selectedBy_mulVec ..).trans (congrFun (mulVec_smul (U r) (uniformKet _ r) (ket x)) z)
  rw [← mulVec_mulVec, ← sideBySide_ket, onWires_inl_sideBySide, ← zeros, hadamardTransform_mulVec_zeros, ex_unif, Finset.sum_div]
  simp only [outcomeProb_eq, sum_sumElim, amplitude, norm_mul, mul_pow, norm_uniformKet_sq, Finset.sum_div, inv_mul_eq_div,
    ite_div, zero_div]

theorem selectedBy_basisMap (f : (κ → Bool) → (ι → Bool) → ι → Bool) :
    (selectedBy fun r => basisMap (f r)) = basisMap fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  ext y z
  have split : y = Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inl) (z ∘ Sum.inr)) ↔
      y ∘ Sum.inl = z ∘ Sum.inl ∧ y ∘ Sum.inr = f (z ∘ Sum.inl) (z ∘ Sum.inr) := by simp [funext_iff]
  by_cases seed : y ∘ Sum.inl = z ∘ Sum.inl <;> simp [selectedBy, controlled_apply, basisMap_apply, split, seed]

theorem selectedBy_evolve (U : (κ → Bool) → ℕ → Op (ι → Bool)) (t : ℕ) :
    (selectedBy fun r => evolve (U r) t) = evolve (fun s => selectedBy fun r => U r s) t := by
  induction t with
  | zero => exact selectedBy_one
  | succ t ih => rw [evolve_succ, ← ih, selectedBy_mul]; rfl

end

/-! ## Running a circuit on a fake -/

/-- The steps of the circuit `C a` can be listed in polynomial time, and the standard gates can approximate its unitaries. -/
structure Steps.AreEfficient (e : α → Tree) (C : ∀ a, Steps (q a)) : Prop where
  qubits : PTime e q
  start : PTime e fun a => (C a).start
  length : PTime e fun a => (C a).length
  isQuery : PTime (ext e fun _ => ℕ) fun p => (C p.1).isQuery p.2
  source : PTime (ext e fun _ => ℕ) fun p => (C p.1).source p.2
  target : PTime (ext e fun _ => ℕ) fun p => (C p.1).target p.2
  gate : Approximable (ext e fun _ => ℕ) fun p => (C p.1).gate p.2

namespace Steps.AreEfficient
variable {C : ∀ a, Steps (q a)} {ρ : ∀ a, List (BitString (n a) × BitString (m a))}

protected theorem pull (h : AreEfficient e C) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    AreEfficient e' fun a => C (φ a) :=
  have step := hφ.ext_map fun _ => ℕ
  ⟨h.qubits.pull φ hφ, h.start.pull φ hφ, h.length.pull φ hφ, h.isQuery.pull _ step, h.source.pull _ step, h.target.pull _ step,
    h.gate.pull _ step⟩

/-- The circuit can be run with any oracle that is computed in polynomial time from a random seed. -/
theorem qApprox_seeded (hC : AreEfficient e C) {s : α → ℕ} {H : ∀ a, BitString (s a) → Oracle (n a) (m a)} (hn : PTime e n)
    (hm : PTime e m) (hs : PTime e s) (hH : PTime (ext e fun a => BitString (s a) × BitString (n a)) fun p => H p.1 p.2.1 p.2.2)
    (ht : PTime e t) : QApprox e fun a => (unif (BitString (s a))).bind fun r => (C a).measure (H a r) (t a) := by
  obtain ⟨hq, start, -, isQuery, source, target, gate⟩ := hC
  -- A query is a reversible computation on the seed and the other qubits. Any other step ignores the seed.
  have query : Compiles (ext e fun _ => ℕ) (fun p => selectedBy fun r =>
      basisMap (answer (q := q p.1) (H p.1 r) ((C p.1).source p.2) ((C p.1).target p.2))) Empty.elim := by
    refine (Compiles.basisMap (by ptime) ?_ fun p z => ?_).congr fun _ => selectedBy_basisMap _
    · unfold answer position pad Function.comp
      ptime
    · simp [answer_involutive _ _ _ _]
  have other : Approximable (ext e fun _ => ℕ) fun p => selectedBy fun _ : BitString (s p.1) => (C p.1).gate p.2 :=
    (gate.onWires (w := fun _ => .inr) (by ptime) (by simp only [Embedding.inr_apply]; ptime)).congr fun _ => selectedBy_const _
  have step : Approximable (ext e fun _ => ℕ) fun p => selectedBy fun r => (C p.1).step (H p.1 r) p.2 :=
    (Approximable.ite (c := fun p => (C p.1).isQuery p.2) (by ptime) query.approximable other).congr fun p => by
      unfold Steps.step; split_ifs <;> rfl
  -- Draw the seed, apply the steps, measure everything, and forget the seed.
  have seed : Compiles e (fun a => onWires (ι := Fin (s a) ⊕ Fin (q a)) .inl (hadamardTransform _)) Empty.elim :=
    (Compiles.hadamardTransform (by ptime)).onWires (by ptime) (by simp only [Embedding.inl_apply]; ptime)
  have whole : QApprox e fun a => (unif (BitString (s a))).bind fun r => ((C a).measure (H a r) (t a)).map (Sum.elim r) := by
    refine ((step.evolve (U := fun a u => selectedBy fun r => (C a).step (H a r) u) ht).mul seed.approximable).qApprox
      (x := fun a => Sum.elim (fun _ => false) (C a).start) (by ptime) fun a E => ?_
    simp only [← selectedBy_evolve, outcomeProb_seeded, Law.pr_bind, Law.pr_map, pr_measure, state]
  exact whole.map (f := fun _ z i => z (.inr i)) (by ptime)

/-- So its first `t` steps can be run on a fake, for which a reprogrammed `2 t`-wise independent oracle stands in. -/
theorem qApprox_fake (hC : AreEfficient e C) (hn : PTime e n) (hm : PTime e m) (hρ : PTime e ρ) (ht : PTime e t) :
    QApprox e fun a => (fake (ρ a)).bind fun H => (C a).measure H (t a) := by
  obtain ⟨s, G, hs, hG, independent⟩ := exists_independent_oracle (k := fun a => 2 * t a) hn hm (by ptime)
  exact (hC.qApprox_seeded (H := fun a r => reprogram (ρ a) (G a r)) hn hm hs (by simp only [reprogram_apply]; ptime) ht).congr
    fun a => ((C a).bind_measure_of_kWiseUniform (ρ a) (t a) (independent a)).symm

theorem queryTimes (hC : AreEfficient e C) : PTime e fun a => (C a).queryTimes := by
  have := hC.length
  have := hC.isQuery
  unfold Steps.queryTimes
  ptime

theorem queries (hC : AreEfficient e C) : PTime e fun a => (C a).queries := by
  have := hC.queryTimes
  unfold Steps.queries
  ptime

/-- Eve can run it to the end. -/
theorem qApprox_fakeRun (hC : AreEfficient e C) (hn : PTime e n) (hm : PTime e m) (hρ : PTime e ρ) :
    QApprox e fun a => ((C a).attack (n a) (m a)).fakeRun (ρ a) := by
  have := hC.qubits
  exact ((hC.qApprox_fake hn hm hρ hC.length).map (f := fun _ z => List.ofFn z) (by ptime)).congr fun _ => (Law.bind_map ..).symm

/-- Eve can stop it at a random query, and see where it is looking. -/
theorem qApprox_fakeLook (hC : AreEfficient e C) (hn : PTime e n) (hm : PTime e m) (hρ : PTime e ρ) :
    QApprox e fun a => ((C a).attack (n a) (m a)).fakeLook (ρ a) := by
  have := hC.qubits
  have := hC.source
  have := hC.queryTimes
  have stopped := (hC.pull (e' := ext e fun _ => ℕ) _ ptree_ext).qApprox_fake (t := fun p => (C p.1).queryTimes.getD p.2 0)
    hn.weaken hm.weaken hρ.weaken (by ptime)
  have looked : QApprox (ext e fun _ => ℕ) fun p => (fake (ρ p.1)).bind fun H => (C p.1).lookAt H p.2 := by
    simp only [lookAt, ← Law.bind_map]
    refine stopped.map ?_
    unfold position pad
    ptime
  exact (QApprox.mixture (μ := fun a j => (fake (ρ a)).bind fun H => (C a).lookAt H j) hC.queries looked).congr
    fun _ => Law.bind_comm ..

/-- **An efficient circuit is fakeable.** -/
theorem fakeable [Coded α] (hC : AreEfficient enc C) (hn : PTime enc n) (hm : PTime enc m) :
    Fakeable fun a => (C a).attack (n a) (m a) :=
  have withView := hC.pull (e' := ext enc fun a => List (BitString (n a) × BitString (m a))) _ ptree_ext
  ⟨hn, hm, hC.queries, withView.qApprox_fakeRun hn.weaken hm.weaken .var, withView.qApprox_fakeLook hn.weaken hm.weaken .var⟩

end Steps.AreEfficient
end QuantumOracleQueries
