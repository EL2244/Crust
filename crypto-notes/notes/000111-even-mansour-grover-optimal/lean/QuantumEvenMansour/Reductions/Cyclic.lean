import QuantumEvenMansour.Reductions.Transcripts
import QuantumEvenMansour.Reductions.ClassicalStep

/-! # An attacker in the Q1 model, with the cipher sampled lazily

We follow all possible answers to the classical queries at once. The branches that a given cipher allows are then those
whose transcript it contains. A repeated question is answered from the transcript. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Finset Shared.Quantum
variable {n r q t : ℕ} {ρ ι Key : Type} [Fintype ι]

/-- A question to the cipher is a point of round 0, which is the inverse of the cipher. -/
def turned (x : Bool × Block n) : Bool × Block n := (!x.1, x.2)

/-- The transcript after the answer `y`. -/
def answered (τ : Table (Block n)) (a : Question n) (y : Block n) : Table (Block n) :=
  a.elim τ fun x => insert (entry (turned x) y) τ

/-- The answer `y` agrees with the transcript. If there was no classical question, the answer is 0. -/
def Fits (τ : Table (Block n)) (a : Question n) (y : Block n) : Prop :=
  a.elim (y = 0) fun x => IsMatching (insert (entry (turned x) y) τ)

theorem extends_answered (E : Perm (Block n)) (τ : Table (Block n)) (a : Question n) (y : Block n) :
    Extends E⁻¹ (answered τ a y) ∧ Fits τ a y ↔ Extends E⁻¹ τ ∧ y = a.elim 0 (bothWays E) := by
  obtain _ | x := a
  · rfl
  have one : E⁻¹ (entry (turned x) y).1 = (entry (turned x) y).2 ↔ y = bothWays E x := by
    obtain ⟨_ | _, x⟩ := x
    exacts [Perm.inv_eq_iff_eq, eq_comm]
  refine (and_iff_left_of_imp fun h e he e' he' => ?_).trans ((forall_mem_insert _ _ _).trans (by rw [one, and_comm]; rfl))
  rw [← h e he, ← h e' he', E⁻¹.injective.eq_iff]

theorem eq_of_fits {τ : Table (Block n)} {x : Bool × Block n} {y y' : Block n} (known : entry x y' ∈ τ)
    (fits : IsMatching (insert (entry x y) τ)) : y = y' := by
  have := fits _ (mem_insert_self _ _) _ (mem_insert_of_mem known)
  obtain ⟨_ | _, x⟩ := x
  exacts [this.1 rfl, this.2 rfl]

open Classical in
/-- A classical query, which may be absent or repeated. -/
theorem PreparedQ1.ask {τ : ι → Table (Block n)} {ψ : (ρ → Perm (Block n)) → Ket ι} (h : PreparedQ1 t τ ψ)
    (a : ι → Question n) :
    PreparedQ1 (t + 1) (fun p : ι × Block n => answered (τ p.1) (a p.1) p.2)
      fun P p => if Fits (τ p.1) (a p.1) p.2 then ψ P p.1 else 0 := by
  obtain ⟨New, hNew⟩ : ∃ New : ι → Prop, ∀ i, New i ↔ ∃ x, a i = some x ∧ ¬Recorded (τ i) (turned x) := ⟨_, fun _ => Iff.rfl⟩
  -- Any other question has at most one answer that fits, and that answer leaves the transcript as it is.
  have old (i : ι) (hi : ¬New i) : ∃ y₀, ∀ y, Fits (τ i) (a i) y → y = y₀ ∧ answered (τ i) (a i) y = τ i := by
    rw [hNew] at hi
    cases question : a i with
    | none => exact ⟨0, fun y fits => ⟨fits, rfl⟩⟩
    | some x =>
      obtain ⟨y₀, known⟩ : Recorded (τ i) (turned x) := not_not.1 fun new => hi ⟨x, question, new⟩
      refine ⟨y₀, fun y fits => ?_⟩
      obtain rfl := eq_of_fits known fits
      exact ⟨rfl, insert_eq_of_mem known⟩
  have sorted := h.select (Sum.elim (¬New ·) New) (Sum.elim id id)
    (by rintro (i | i) (j | j) hi hj (rfl : i = j); exacts [rfl, (hi hj).elim, (hj hi).elim, rfl]) _ fun _ _ => rfl
  refine ((sorted.askNew fun i => (a i).elim (false, 0) turned).select (fun p : ι × Block n => Fits (τ p.1) (a p.1) p.2)
    (fun p => if New p.1 then .inr p else .inl p.1) ?_ _ ?_).congr ?_
  · rintro ⟨i, y⟩ ⟨j, y'⟩ fits fits' same
    by_cases hi : New i <;> by_cases hj : New j <;>
      simp only [hi, hj, ite_true, ite_false, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
    · exact same
    · obtain ⟨y₀, only⟩ := old i hi
      subst same
      rw [(only y fits).1, (only y' fits').1]
  · rintro ⟨i, y⟩ fits
    by_cases hi : New i
    · obtain ⟨x, question, -⟩ := (hNew i).1 hi
      simp [hi, question, answered]
    · obtain ⟨y₀, only⟩ := old i hi
      simpa [hi] using (only y fits).2
  · rintro P ⟨i, y⟩
    refine ite_congr rfl (fun fits => ?_) fun _ => rfl
    by_cases hi : New i
    · obtain ⟨x, question, new⟩ := (hNew i).1 hi
      have matching : IsMatching (insert (entry (turned x) y) (τ i)) := by simpa [Fits, question] using fits
      have absent : entry (turned x) y ∉ τ i := fun mem => new ⟨y, mem⟩
      simp [hi, question, matching, absent]
    · simp [hi]

variable (A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n))

/-- One state, which does not depend on the cipher, holds the attacker's mixed state for every cipher. -/
theorem preparedQ1_mixture (t : ℕ) :
    ∃ (γ : Type) (_ : Fintype γ) (τ : γ → Table (Block n))
      (ψ : (Fin r → Perm (Block n)) → Ket (γ × QueryRegister n r × A.Work)), PreparedQ1 (2 * t) (fun p => τ p.1) ψ ∧
      ∀ P E F, F 0 = 0 →
        mixture A (oracle P) (bothWays E) t F = ∑ g, if Extends E⁻¹ (τ g) then F fun b => ψ P (g, b) else 0 := by
  induction t with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => ∅, _, PreparedQ1.start ((isState_ket ()).tensor A.start_isState),
      fun P E F _ => by simp [mixture_zero, Extends]⟩
  | succ t ih =>
    classical
    obtain ⟨γ, _, τ, ψ, prepared, purifies⟩ := ih
    have measured := prepared.select (Copied A) unasked (Copied.once A) (fun z => τ z.1.1.1) fun _ _ => rfl
    have queried := (measured.shift (ι := Asked n r γ A.Work) (τ := fun i => τ i.1.1) (·.2.1)
      fun i y => if i.1.2 = none then y else 0).ask (·.1.1.2)
    have regrouped := queried.select (fun _ => True) regroup (fun _ _ _ _ e => regroup.injective e)
      (fun p => answered (τ p.1.1.1) p.1.1.2 p.1.2) fun _ _ => rfl
    refine ⟨(γ × Question n) × Block n, inferInstance, fun h => answered (τ h.1.1) h.1.2 h.2, _,
      regrouped.blocks (τ := fun h : (γ × Question n) × Block n => answered (τ h.1.1) h.1.2 h.2)
        fun h => contracts_unitary (A.step_isUnitary t (h.1.2.map fun _ => h.2)), fun P E F zero => ?_⟩
    rw [mixture_succ, purifies P E _ (by simp only [next_zero, zero, sum_const_zero])]
    refine Eq.trans ?_ (sum_congr rfl fun h _ =>
      congrArg (fun v => if Extends E⁻¹ (answered (τ h.1.1) h.1.2 h.2) then F v else 0)
        (deferred_step A P t (ψ P) h (Fits (τ h.1.1) h.1.2 h.2) fun b => ite_eq_left trivial).symm)
    simp only [Fintype.sum_prod_type, apply_ite F, zero, ← ite_and, extends_answered]
    refine sum_congr rfl fun g _ => ?_
    simp only [ite_and]
    split_ifs <;> simp only [sum_ite_eq', mem_univ, ite_true, sum_const_zero]

/-- The acceptance probability of an attacker in the Q1 model, in the form that `CycleSecure` speaks of. -/
theorem exists_computableQ1 (attacker : Attacker n r q Key Bool .Q1) :
    ∃ (ι : Type) (_ : Fintype ι) (ψ : Table (Block n) → (Fin r → Perm (Block n)) → ι → ℝ) (M : Key → Matrix ι ι ℝ),
      ComputableQ1 (2 * q) ψ ∧ (∀ K, IsContraction (M K)) ∧
      ∀ K P E, attacker.prob P E K true = sqLenGiven E fun τ => M K *ᵥ ψ τ P := by
  obtain ⟨A, few, final⟩ := attacker
  obtain ⟨γ, _, τ, ψ, prepared, purifies⟩ := preparedQ1_mixture A A.queries
  choose L contracts born using fun K => exists_contracts_of_isEffect ((final.isPOVM K).isEffect true)
  choose M contraction acts using fun K => (contracts_blocks fun _ : γ => contracts K).exists_matrix
  refine ⟨_, inferInstance, _, M, computableQ1_mono prepared (by omega), contraction, fun K P E => ?_⟩
  have sorted (σ : Table (Block n)) := (congrArg toReal (component_blocks (fun _ => contracts K) τ (ψ P) σ)).trans (acts K _)
  simp only [← sorted]
  rw [sqLenGiven_component, Fintype.sum_prod_type]
  refine (purifies P E (final.prob · K true) (measured_zero final K true)).trans (sum_congr rfl fun g _ => ?_)
  dsimp only
  split_ifs
  exacts [born K _, sum_const_zero.symm]

end QuantumEvenMansour.Reduction
