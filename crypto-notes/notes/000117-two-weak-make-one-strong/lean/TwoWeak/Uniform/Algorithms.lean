import TwoWeak.Programs.Classical
import TwoWeak.Uniform.Outcomes

/-!
# What a uniform quantum algorithm can draw

`QSample e E μ` says that a quantum algorithm draws from `μ a` in polynomial time, if it is given the code `e a` and the oracles
of the environment `E a`. It is the quantum counterpart of the library's `PSample`, with the same rules. Those for post-processing
and for independent runs are here, and the rule for coin tosses is in `Coins`.
-/

noncomputable section
namespace TwoWeak.Uniform
open Complexity Function Matrix Programs Shared.Quantum
variable {α α' Name : Type} [Coded Name] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  {ι κ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]

/-- A machine writes a circuit on `n` qubits, and another computes a sample from its outcome. The law of the sample is `μ`, up to
`n` times the error that the environment tolerates. -/
def QSampleOn (e : α → Tree) (E : α → Env Name) (n : α → ℕ) (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (C : ∀ a, Code Name (Fin (n a))) (output : ∀ a, Block (n a) → Y a),
    PTime e C ∧ PTime (ext e fun a => Block (n a)) (fun z => output z.1 z.2) ∧
    ∀ a, Close (n a * (E a).error) ((outcome (run (E a).oracle (C a))).map (output a)) (μ a)

/-- Given the code `e a`, a quantum algorithm draws from `μ a` in polynomial time, in the environment `E a`. -/
def QSample (e : α → Tree) (E : α → Env Name) (μ : ∀ a, Law (Y a)) : Prop := ∃ n, PTime e n ∧ QSampleOn e E n μ

variable {e : α → Tree} {e' : α' → Tree} {E : α → Env Name} {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)} {n s : α → ℕ}

/-- The qubits may have any names, and there may be fewer of them. -/
theorem QSampleOn.of_code {C : ∀ a, Code Name (ι a)} (output : ∀ a, (ι a → Bool) → Y a) (written : PTime e C) (hι : Listed e ι)
    (computed : PTime (ext e fun a => ι a → Bool) fun z => output z.1 z.2) (hn : PTime e n) (few : ∀ a, Nat.card (ι a) ≤ n a)
    (le : ∀ a, s a ≤ n a) (close : ∀ a, Close (s a * (E a).error) ((outcome (run (E a).oracle (C a))).map (output a)) (ν a)) :
    QSampleOn e E n ν := by
  obtain ⟨w, hw⟩ := hι.exists_embedding (.fin hn) fun a => by simpa using few a
  refine ⟨fun a => relabel (w a) (C a), fun a z => output a fun i => z (w a i), by polytime, by ptime, fun a => ?_⟩
  have close := (close a).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le a)) (E a).error_nonneg)
  rwa [← outcome_onWires (isUnitary_run (E a).unitary _) (w a), ← run_relabel] at close

namespace QSample

/-- An algorithm may measure any unitary that runs in polynomial time. -/
theorem of_runs {U : ∀ a, Op (ι a → Bool)} (runs : Runs e E U) (output : ∀ a, (ι a → Bool) → Y a)
    (computed : PTime (ext e fun a => ι a → Bool) fun z => output z.1 z.2) (hs : PTime e s)
    (close : ∀ a, Close (s a * (E a).error) ((outcome (U a)).map (output a)) (ν a)) : QSample e E ν := by
  obtain ⟨hι, unitary, t, ht, C, written, approximates⟩ := runs
  have hn : PTime e fun a => Nat.card (ι a ⊕ Fin (t a)) + (t a + s a) := by ptime
  refine ⟨_, hn, .of_code (fun a z => output a fun i => z (.inl i)) written (by ptime) (by ptime) hn
    (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_left ..) fun a => ?_⟩
  rw [Nat.cast_add, add_mul]
  exact ((close_outcome (approximates a) (isUnitary_run (E a).unitary _) (unitary a)).map (output a)).trans (close a)

/-- One number of qubits serves for all values of a short parameter. -/
theorem common {Z : (Σ a, X a) → Type} [∀ x, Coded (Z x)] {E : (Σ a, X a) → Env Name} {ν : ∀ x, Law (Z x)}
    (h : QSample (ext e X) E ν) (short : Bounded e X) : ∃ n : α → ℕ, PTime e n ∧ QSampleOn (ext e X) E (fun x => n x.1) ν := by
  obtain ⟨m, hm, C, output, written, computed, close⟩ := h
  obtain ⟨n, hn, le⟩ := exists_ptime_bound hm short
  exact ⟨n, hn, .of_code output written (.fin hm) computed hn.weaken (fun x => by simpa using le x) le close⟩

protected theorem congr (h : QSample e E ν) (eq : ∀ a, ν' a = ν a) : QSample e E ν' := funext eq ▸ h

protected theorem pull (h : QSample e E ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    QSample e' (fun a => E (φ a)) fun a => ν (φ a) :=
  let ⟨_, hn, _, output, written, computed, close⟩ := h
  ⟨_, hn.pull φ hφ, _, fun a => output (φ a), written.pull φ hφ, computed.pull _ (hφ.ext_map _), fun a => close (φ a)⟩

/-- Classical post-processing. -/
protected theorem map (h : QSample e E μ) (f : ∀ a, X a → Y a) (hf : PTime (ext e X) fun x => f x.1 x.2) :
    QSample e E fun a => (μ a).map (f a) := by
  obtain ⟨n, hn, C, output, written, computed, close⟩ := h
  exact ⟨n, hn, C, fun a z => f a (output a z), written, by ptime, fun a => (close a).map (f a)⟩

/-- Two algorithms run side by side. -/
protected theorem prod (h : QSample e E μ) (h' : QSample e E ν) : QSample e E fun a => (μ a).prod (ν a) := by
  obtain ⟨n, hn, C, output, written, computed, close⟩ := h
  obtain ⟨n', hn', C', output', written', computed', close'⟩ := h'
  have runs : Runs e E fun a => beside (run (E a).oracle (C a)) (run (E a).oracle (C' a)) :=
    ((Runs.exactly written (.fin hn)).onWires (fun _ => .inl) PTime.var.inl (by ptime)).mul
      ((Runs.exactly written' (.fin hn')).onWires (fun _ => .inr) PTime.var.inr (by ptime))
  refine of_runs runs (fun a z => (output a fun i => z (.inl i), output' a fun i => z (.inr i))) (by ptime) (hn.addNat hn')
    fun a => ?_
  rw [outcome_beside (isUnitary_run (E a).unitary _) (isUnitary_run (E a).unitary _), Nat.cast_add, add_mul]
  exact (close a).prod (close' a)

theorem runs_blockwise {U : ∀ x : Σ a, κ a, Op (ι x.1 → Bool)} (h : Runs (ext e κ) (fun x => E x.1) U)
    (hκ : Listed e κ) (hι : Listed e ι) : Runs e E fun a => blockwise fun k => U ⟨a, k⟩ := by
  refine (Runs.listProd (U := fun a k => onWires (Embedding.sectR k (ι a)) (U ⟨a, k⟩))
    (h.onWires (fun x => .sectR x.2 _) (PTime.var.weaken.pair .var) (by ptime)) (.allOf hκ) (hκ.prod hι)).congr fun a => ?_
  suffices ∀ l : List (κ a), l.Nodup →
      (l.map fun k => onWires (Embedding.sectR k (ι a)) (U ⟨a, k⟩)).prod = blockwise fun k => if k ∈ l then U ⟨a, k⟩ else 1 by
    simp [this _ nodup_allOf, mem_allOf]
  intro l distinct
  induction distinct with
  | nil => simp [blockwise_one]
  | cons new _ ih =>
    rw [List.map_cons, List.prod_cons, ih, onWires_block, blockwise_mul]
    exact congrArg blockwise (funext fun k => by split_ifs <;> grind [Matrix.mul_one, Matrix.one_mul])

/-- Polynomially many algorithms run side by side. The oracles have no state, so the runs are independent. -/
protected theorem pi {ν : ∀ a, κ a → Law (Y a)} (h : QSample (ext e κ) (fun x => E x.1) fun x => ν x.1 x.2) (hκ : Listed e κ) :
    QSample e E fun a => Law.pi (ν a) := by
  obtain ⟨n, hn, C, output, written, computed, close⟩ := h.common hκ.bounded
  have runs := runs_blockwise (ι := fun a => Fin (n a))
    (Runs.exactly (E := fun x : Σ a, κ a => E x.1) written (.fin hn.weaken)) hκ (.fin hn)
  refine of_runs (s := fun a => Fintype.card (κ a) * n a) runs (fun a z k => output ⟨a, k⟩ fun i => z (k, i))
    (by ptime) (by ptime) fun a => ?_
  have all := Close.pi fun k => close ⟨a, k⟩
  rw [Law.pi_map] at all
  rw [outcome_blockwise (runs.unitary a) fun _ => isUnitary_run (E a).unitary _]
  exact all.mono (by simp [mul_assoc])

protected theorem iid (h : QSample e E ν) (hκ : Listed e κ) : QSample e E fun a => (ν a).iid (κ a) :=
  QSample.pi (h.pull Sigma.fst ptree_ext) hκ

/-- A classical query. -/
theorem value {f : ∀ a, (ι a → Bool) → κ a → Bool} {x : ∀ a, ι a → Bool} (hf : Computes e E f) (hx : PTime e x) :
    QSample e E fun a => .pure (f a (x a)) := by
  have runs : Computes e E fun a (_ : ι a → Bool) => f a (x a) := hf.comp (.of_ptime hx.weaken hx.listed hx.listed)
  have hκ : Listed e κ := runs.listed.of_sum_right
  refine of_runs runs (fun a z k => z (.inr k)) (by ptime) (.const 0) fun a => .of_eq ?_ (by simp)
  rw [xorOracle, outcome_basisMap (runs.unitary a)]
  simp

end QSample

end TwoWeak.Uniform
