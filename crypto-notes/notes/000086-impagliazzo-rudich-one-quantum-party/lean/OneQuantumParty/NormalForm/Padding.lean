import OneQuantumParty.NormalForm.Parking

/-!
# Padding Alice's computations

A computation stops when its own measurements say so. Its padded form always makes the greatest number of queries: once
it has a result, it parks its memory, and the remaining queries are dummies.
-/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum
variable {X Y W R α B M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq R] [Fintype α]

/-- The computation has stopped, and after the result `a` the old memory is in the state `τ a`. -/
def parked (tag : α → R) (τ : α → Op (Memory X Y W)) : Op (Padded X Y W R) := ∑ a, store (some (tag a)) (τ a)

variable [Fintype R]

/-- Apply `Ψ` if the computation is still running, and otherwise do nothing. -/
def ifRunning (Ψ : Op (Memory X Y W) → Op (Padded X Y W R)) (σ : Op (Padded X Y W R)) : Op (Padded X Y W R) :=
  ∑ s, (if s = none then Ψ else store s) (load s σ)

open Classical in
/-- Measure the result, which `read` extracts from the status, and make ready for the next computation. -/
def announce (read : Option R → α) (a : α) (σ : Op (Padded X Y W R)) : Op (Padded X Y W R) :=
  ∑ s, (if read s = a then 1 else 0 : ℝ) • store none (load s σ)

variable [Nonempty X] [AddCommGroup Y] [Fintype W] [DecidableEq W] (tag : α → R)

theorem parked_add (τ τ' : α → Op (Memory X Y W)) :
    parked tag (fun a => τ a + τ' a) = parked tag τ + parked tag τ' := by
  simp only [parked, (isChannel_store _).hasKraus.map_add, Finset.sum_add_distrib]

theorem quantumQuery_parked (H : X → Y) (τ : α → Op (Memory X Y W)) : quantumQuery H (parked tag τ) = parked tag τ := by
  simp only [parked, (isChannel_quantumQuery H).hasKraus.map_sum, quantumQuery_store_some]

variable {Ψ : Op (Memory X Y W) → Op (Padded X Y W R)}

theorem isChannel_ifRunning (valid : IsChannel Ψ) : IsChannel (ifRunning Ψ) :=
  (isInstrument_load.channel_comp (Ψ := fun s => if s = none then Ψ else store s) fun s => by
    split_ifs
    exacts [valid, isChannel_store s]).isChannel_sum

theorem ifRunning_store (valid : IsChannel Ψ) (s : Option R) (ρ : Op (Memory X Y W)) :
    ifRunning Ψ (store s ρ) = (if s = none then Ψ else store s) ρ := by
  rw [ifRunning, Finset.sum_eq_single s _ (by simp), load_store, ite_eq_left rfl]
  intro s' _ other
  rw [load_store, ite_eq_right other]
  split_ifs
  exacts [valid.hasKraus.map_zero, (isChannel_store s').hasKraus.map_zero]

theorem ifRunning_add_parked (valid : IsChannel Ψ) (ρ : Op (Memory X Y W)) (τ : α → Op (Memory X Y W)) :
    ifRunning Ψ (store none ρ + parked tag τ) = Ψ ρ + parked tag τ := by
  have linear := (isChannel_ifRunning valid).hasKraus
  simp [parked, linear.map_add, linear.map_sum, ifRunning_store valid]

theorem isInstrument_announce (read : Option R → α) : IsInstrument (announce read : α → Op (Padded X Y W R) → _) := by
  classical
  refine isInstrument_iff.2 ⟨fun a => HasKraus.sum fun s => ?_, fun σ => ?_⟩
  · exact ((isChannel_store none).hasKraus.comp (isInstrument_load.hasKraus s)).smul (by split_ifs <;> norm_num)
  · simp only [announce, trace_sum, trace_smul, (isChannel_store _).trace_eq]
    rw [Finset.sum_comm, ← isInstrument_load.sum_trace σ]
    exact Finset.sum_congr rfl fun s _ => by simp

theorem announce_parked {read : Option R → α} (inverse : ∀ a, read (some (tag a)) = a) (a : α)
    (τ : α → Op (Memory X Y W)) : announce read a (parked tag τ) = store none (τ a) := by
  classical
  have one (s : Option R) (ρ : Op (Memory X Y W)) :
      announce read a (store s ρ) = if read s = a then store none ρ else 0 := by
    rw [announce, Finset.sum_eq_single s _ (by simp)]
    · by_cases h : read s = a <;> simp [load_store, h]
    · intro s' _ other
      rw [load_store, ite_eq_right other, (isChannel_store none).hasKraus.map_zero, smul_zero]
  simp [parked, ((isInstrument_announce read).hasKraus a).map_sum, one, inverse]

variable [Fintype M] [Fintype K] (A : Machine X Y M K)

theorem isChannel_step {Φ : Option α → Op (Memory X Y A.Work) → Op (Memory X Y A.Work)} (valid : IsInstrument Φ) :
    IsChannel fun ρ => store none (prepare A (Φ none ρ)) + parked tag fun a => Φ (some a) ρ := by
  refine (valid.channel_comp (Ψ := fun | none => fun ρ => store none (prepare A ρ) | some a => store (some (tag a)))
    ?_).isChannel_sum.congr fun ρ => Fintype.sum_option _
  rintro (_ | a)
  exacts [(isChannel_store none).comp (isChannel_prepare A), isChannel_store _]

theorem isChannel_last {Φ : α → Op (Memory X Y W) → Op (Memory X Y W)} (valid : IsInstrument Φ) :
    IsChannel fun ρ => parked tag fun a => Φ a ρ :=
  (valid.channel_comp fun a => isChannel_store (some (tag a))).isChannel_sum

/-- The padded computation, followed by the steps `next`. -/
def pad : Computation (Memory X Y A.Work) α → Steps X Y (Padded X Y A.Work R) B M K →
    Steps X Y (Padded X Y A.Work R) B M K
  | .step _ valid rest, next =>
    .aliceComputes _ (isChannel_ifRunning (isChannel_step tag A valid)) <| .aliceQueries <| pad rest next
  | .last _ valid, next => .aliceComputes _ (isChannel_ifRunning (isChannel_last tag valid)) next

variable {A} {next : Steps X Y (Padded X Y A.Work R) B M K} (c : Computation (Memory X Y A.Work) α)

theorem atMost_pad {n : ℕ} (few : next.AtMost n) : (pad tag A c next).AtMost (n + c.queries) := by
  induction c with
  | last => exact few
  | step _ _ _ ih => exact ⟨Nat.succ_pos _, ih⟩

/-- The padded computation ends with the same results and states as the original one. -/
theorem prob_pad (H : X → Y) (ρ : Op (Memory X Y A.Work)) (b : B) (E : Event M K) :
    (pad tag A c next).prob H (store none ρ) b E = next.prob H (parked tag fun a => c.run (A.query H) a ρ) b E := by
  suffices h : ∀ τ, (pad tag A c next).prob H (store none ρ + parked tag τ) b E =
      next.prob H (parked tag (fun a => c.run (A.query H) a ρ) + parked tag τ) b E by
    have nothing : parked tag (fun _ => (0 : Op (Memory X Y A.Work))) = 0 := by
      simp [parked, (isChannel_store _).hasKraus.map_zero]
    simpa only [nothing, add_zero] using h fun _ => 0
  induction c generalizing ρ with
  | last Φ valid =>
    intro τ
    rw [pad, Steps.prob, ifRunning_add_parked tag (isChannel_last tag valid)]
    rfl
  | step Φ valid rest ih =>
    intro τ
    rw [pad, Steps.prob, Steps.prob, ifRunning_add_parked tag (isChannel_step tag A valid), add_assoc, ← parked_add,
      (isChannel_quantumQuery H).hasKraus.map_add, quantumQuery_store_none, quantumQuery_prepare,
      quantumQuery_parked, ih]
    simp only [Computation.run, parked_add]
    rw [add_left_comm, add_assoc]

end OneQuantumParty.NormalForm
