import CollisionMemory.Tests.Channels

/-!
# Building algorithms with write-only output

We build a computation one query at a time. After each measurement it resets its memory to a state that depends only on the
input. So the memory is never entangled with the record, and we need only follow its state and the law of the pairs printed.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
variable {X Y L E : Type} [Fintype X] [DecidableEq X] [Fintype L]

/-- The state of the memory and the record after the operators `V 0, …, V (t - 1)`. -/
def recording (start : Ket (L × E)) (V : ℕ → Matrix (L × E) L ℂ) : (t : ℕ) → Ket (L × (Fin (t + 1) → E))
  | 0 => fun z => start (z.1, z.2 0)
  | t + 1 => fun z => (V t *ᵥ fun m => recording start V t (m, Fin.init z.2)) (z.1, z.2 (Fin.last _))

theorem recording_congr (start : Ket (L × E)) {V V' : ℕ → Matrix (L × E) L ℂ} {t : ℕ} (h : ∀ s < t, V s = V' s) :
    recording start V t = recording start V' t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [recording, recording, h t t.lt_succ_self, ih fun s lt => h s (by omega)]

/-- The law of the union of two independent random sets. -/
def unionLaw {α : Type} [DecidableEq α] (μ ν : Law (Finset α)) : Law (Finset α) := μ.bind fun a => ν.map (a ∪ ·)

theorem unionLaw_empty {α : Type} [DecidableEq α] (μ : Law (Finset α)) : unionLaw μ (.pure ∅) = μ := by
  simp [unionLaw, Law.map]

variable [DecidableEq L]

/-- After `q` queries to `f`, some computation has printed a set of pairs with the law `μ f`, and its memory is in the state
`ψ f`. An entry of its record consists of the new pairs and a copy of the memory. -/
def Prints (q : ℕ) (μ : (X → Y) → Law (Finset (X × X))) (ψ : (X → Y) → Ket L) : Prop :=
  ∃ (start : Ket (L × Finset (X × X) × L)) (query : ℕ → Query X Y L) (step : ℕ → Matrix (L × Finset (X × X) × L) L ℂ),
    IsState start ∧ (∀ t, IsIsometry (step t)) ∧
    ∀ f, ∃ amplitude, recording start (fun t => step t * (query t).op f) q = tensor (ψ f) amplitude ∧
      ∀ φ, (μ f).ex φ = ∑ record, ‖amplitude record‖ ^ 2 * φ (printed Prod.fst record)

theorem sum_ket {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (φ : ι → ℝ) : ∑ i, ‖ket a i‖ ^ 2 * φ i = φ a := by
  rw [sum_eq_single a (fun _ _ ne => by simp [ket_def, ne]) (by simp)]
  simp [ket_def]

namespace Prints
variable {q : ℕ} {μ ν : (X → Y) → Law (Finset (X × X))} {ψ ψ' : (X → Y) → Ket L}

theorem start (Q : Query X Y L) (a : L) : Prints 0 (fun _ : X → Y => .pure ∅) fun _ => ket a := by
  refine ⟨tensor (ket a) (ket (∅, a)), fun _ => Q, fun _ => basisMap fun m => (m, ∅, a), (isState_ket _).tensor (isState_ket _),
    fun _ => isIsometry_basisMap fun _ _ => congrArg Prod.fst, fun f => ⟨fun record => ket (∅, a) (record 0), rfl, fun φ => ?_⟩⟩
  have nothing (record : Fin 1 → Finset (X × X) × L) : printed Prod.fst record = ∅ := by ext; simp [printed]
  simp only [nothing]
  exact (((Equiv.funUnique (Fin 1) _).sum_comp _).trans (sum_ket ((∅ : Finset (X × X)), a) fun _ => φ ∅)).symm

/-- A query and a step, which writes an entry that is independent of the memory. -/
theorem step (h : Prints q μ ψ) (Q : Query X Y L) {V : Matrix (L × Finset (X × X) × L) L ℂ} (hV : IsIsometry V)
    (entry : (X → Y) → Ket (Finset (X × X) × L)) (state : ∀ f, V *ᵥ Q.op f *ᵥ ψ f = tensor (ψ' f) (entry f))
    (new : ∀ f φ, (ν f).ex φ = ∑ e, ‖entry f e‖ ^ 2 * φ e.1) : Prints (q + 1) (fun f => unionLaw (μ f) (ν f)) ψ' := by
  obtain ⟨start, query, step, unit, isometry, run⟩ := h
  refine ⟨start, fun t => if t < q then query t else Q, fun t => if t < q then step t else V, unit,
    fun t => by beta_reduce; split_ifs; exacts [isometry t, hV], fun f => ?_⟩
  obtain ⟨amplitude, before, old⟩ := run f
  refine ⟨fun record => amplitude (Fin.init record) * entry f (record (Fin.last _)), funext fun z => ?_, fun φ => ?_⟩
  · have slice : (fun m => tensor (ψ f) amplitude (m, Fin.init z.2)) = amplitude (Fin.init z.2) • ψ f :=
      funext fun _ => mul_comm _ _
    rw [recording, recording_congr start (V' := fun t => step t * (query t).op f) fun s lt => by simp only [ite_eq_left lt], before]
    simp only [slice, lt_irrefl, ite_false]
    rw [mulVec_smul, ← mulVec_mulVec, state]
    exact mul_left_comm _ _ _
  · simp only [unionLaw, Law.ex_bind]
    rw [old, sum_records (n := q + 1)]
    simp only [Law.ex_map, new, Finset.mul_sum, printed_snoc, Fin.init_snoc, Fin.snoc_last, norm_mul, mul_pow, mul_assoc]

/-- A query and a unitary print nothing. -/
theorem unitary [Nonempty L] (h : Prints q μ ψ) (Q : Query X Y L) {U : Op L} (hU : IsUnitary U) :
    Prints (q + 1) μ fun f => U *ᵥ Q.op f *ᵥ ψ f := by
  obtain ⟨a⟩ := ‹Nonempty L›
  have blank (χ : Ket L) : basisMap (fun m => (m, (∅ : Finset (X × X)), a)) *ᵥ χ = tensor χ (ket (∅, a)) := by
    ext ⟨m, e⟩
    by_cases eq : e = (∅, a) <;> simp [mulVec, dotProduct, basisMap, ket_def, eq]
  simpa only [unionLaw_empty] using h.step (ν := fun _ => .pure ∅) (ψ' := fun f => U *ᵥ Q.op f *ᵥ ψ f) Q
    ((isIsometry_basisMap (f := fun m => (m, (∅ : Finset (X × X)), a)) fun _ _ => congrArg Prod.fst).mul hU)
    (fun _ => ket (∅, a)) (fun f => by rw [← mulVec_mulVec, blank]) fun _ φ => (sum_ket (∅, a) fun e => φ e.1).symm

/-- After a dummy query, measure the memory. On the outcome `z`, print `label z` and reset the memory to `next z`. -/
theorem measure (h : Prints q μ ψ) {Q : Query X Y L} (dummy : ∀ f, Q.op f = 1) (label : L → Finset (X × X)) (next : L → L)
    {home : (X → Y) → L} (reset : ∀ f z, ψ f z ≠ 0 → next z = home f)
    (new : ∀ f φ, (ν f).ex φ = ∑ z, ‖ψ f z‖ ^ 2 * φ (label z)) :
    Prints (q + 1) (fun f => unionLaw (μ f) (ν f)) fun f => ket (home f) := by
  refine h.step Q (isIsometry_basisMap (f := fun z => (next z, label z, z)) fun _ _ => congrArg (Prod.snd ∘ Prod.snd))
    (fun f e => if e.1 = label e.2 then ψ f e.2 else 0) (fun f => ?_) fun f φ => ?_
  · ext ⟨m, o, z⟩
    rw [dummy, one_mulVec, mulVec, dotProduct, sum_eq_single z (fun _ _ ne => by simp [basisMap, ne.symm]) (by simp)]
    by_cases zero : ψ f z = 0
    · simp [zero]
    · by_cases eq : o = label z <;> simp [basisMap, ket_def, reset f z zero, eq]
  · rw [new, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single (label z) (fun _ _ ne => by simp [ne]) (by simp), ite_eq_left rfl]

theorem exists_algorithm {T S : ℕ} (h : Prints q μ ψ) (unit : ∀ f, IsState (ψ f)) (queries : q ≤ T)
    (space : Fintype.card L ≤ 2 ^ S) :
    ∃ A : Algorithm X Y (Finset (X × X)), A.Within T S ∧ A.WriteOnly ∧ ∀ f E, A.prob f E = (μ f).pr E := by
  obtain ⟨start, query, step, start_unit, isometry, run⟩ := h
  let A : Computation X Y := ⟨L, Finset (X × X) × L, start, start_unit, query, step, isometry⟩
  let P := A.reading q (printed fun e : Finset (X × X) × L => e.1)
  have same (f : X → Y) (t : ℕ) : A.state t f = recording start (fun t => step t * (query t).op f) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact funext fun z => congrArg (fun χ : Ket (L × (Fin (t + 1) → Finset (X × X) × L)) =>
        ((step t * (query t).op f) *ᵥ fun m => χ (m, Fin.init z.2)) (z.1, z.2 (Fin.last _))) ih
  refine ⟨P.toAlgorithm, P.toAlgorithm_within queries space, A.writeOnly_reading q _, fun f E => ?_⟩
  obtain ⟨amplitude, state, output⟩ := run f
  have born : P.prob f E = outcomeProb (tensor (ψ f) amplitude) fun z => E (printed Prod.fst z.2) := by
    refine (P.prob_eq (1 : Op (P.Memory × (Fin (P.queries + 1) → P.Entry)))
      (fun z => printed (fun e : Finset (X × X) × L => e.1) z.2) (fun o => ?_) f E).trans ?_
    · rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rfl
    · rw [one_mulVec]
      exact congrArg (outcomeProb · _) ((same f q).trans state)
  classical
  refine born.trans ?_
  rw [Law.pr_eq, output, outcomeProb_eq, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun record _ => ?_
  by_cases mem : E (printed Prod.fst record)
  · simp only [mem, ite_true, tensor, norm_mul, mul_pow, ← Finset.sum_mul]
    rw [mul_comm]
    exact congrArg _ (unit f)
  · simp [mem]

end Prints
end CollisionMemory
