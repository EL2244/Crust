import EitherKEM.Queries.Punctured
/-!
# A run rarely stops in a set that it knows nothing about (Lemma 11.3)

We compare the punctured run with the run that has only the further stops. The latter does not depend on the hidden set,
so each of its queries lies in that set with probability at most ξ.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bits)
variable {I : QuantumInterface} {W Q In Out Ω : Type}

namespace Punctured

/-- The union bound for one instruction, if a classical query is hidden with probability `ξ false` and a query in
superposition with probability `ξ true`. -/
def exposure (ξ : Bool → ℝ) (i : Instruction I W Q) : ℝ :=
  (Count.hashes i + Count.decapsulations i) * ξ false + Count.superpositions i * ξ true

theorem pr_asked_le (μ : Law Ω) {hidden : Ω → Stop I → Prop} {ξ : Bool → ℝ}
    (rare : ∀ q, μ.pr (hidden · q) ≤ ξ q.superposed) (s : State W) (z : Bits Q) (i : Instruction I W Q) :
    μ.pr (fun ω => ∃ q ∈ asked s z i, hidden ω q) ≤ exposure ξ i := by
  rcases i with (_ | _ | _ | ⟨k, query, _⟩) | _ | ⟨n, registers⟩ | _ | _ | _
  case classical.ask =>
    by_cases hash : k = I.hash <;>
      simpa [asked, exposure, Count.hashes, Count.decapsulations, Count.superpositions, hash] using
        rare ⟨false, k, s.wires ∘ query⟩
  case queries =>
    simpa [asked, exposure, Count.hashes, Count.decapsulations, Count.superpositions] using
      μ.pr_exists_le_card_mul_const (p := ξ true) fun j => rare ⟨true, I.hash, queryInput registers z j⟩
  all_goals simp [asked, exposure, Count.hashes, Count.decapsulations, Count.superpositions]

theorem sum_exposure (ξ : Bool → ℝ) (E : QuantumProgram I In Out) :
    (E.instructions.map (exposure ξ)).sum = ((usage E).N + (usage E).Nd) * ξ false + (usage E).Q * ξ true := by
  simp only [usage]
  induction E.instructions with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, exposure]
    ring

variable [Fintype Q] [DecidableEq Q] (O : I.Oracles)

/-- **One check.** What it removes from the punctured run `φ` is paid for by the distance from the other run `ψ`, and by
the chance that the other run asks a hidden query. -/
theorem caught_le {hidden further : Stop I → Prop} {w : Stop I → ℝ} (le_one : ∀ q, w q ≤ 1)
    (uncounted : ∀ q, further q → ¬ hidden q → w q = 0) (s : State W) (i : Instruction I W Q) (φ ψ : Ket (Bits Q)) :
    let Y q := hidden q ∨ further q
    caught Y w s i φ + 2 * normSq (passed Y s i φ - passed further s i ψ) ≤
      2 * normSq (φ - ψ) + 4 * ∑ z, ‖ψ z‖ ^ 2 * if ∃ q ∈ asked s z i, hidden q then 1 else 0 := by
  intro Y
  simp only [caught, normSq, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply, passed]
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with hit
  · obtain ⟨q, mem, inside⟩ := hit
    obtain ⟨-, outside⟩ | ⟨q', -, -, stop⟩ := check_cases Y s i z
    · exact (outside q mem (.inl inside)).elim
    have other : ‖(check further s i z).elim (ψ z) fun _ => 0‖ ^ 2 ≤ ‖ψ z‖ ^ 2 := by
      cases check further s i z <;> simp
    simp only [stop, Option.elim_some, zero_sub, norm_neg]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (φ z) (ψ z)) 2, sq_nonneg (‖φ z - ψ z‖ - ‖ψ z‖),
      mul_le_mul_of_nonneg_left (le_one q') (sq_nonneg ‖φ z‖)]
  · have miss (q) (mem : q ∈ asked s z i) : ¬ hidden q := fun inside => hit ⟨q, mem, inside⟩
    rw [check_congr (Y := Y) (Y' := further) fun q mem => or_iff_right (miss q mem)]
    obtain ⟨stop, -⟩ | ⟨q, mem, inside, stop⟩ := check_cases further s i z
    · simp [stop]
    · simp [stop, uncounted q inside (miss q mem)]

/-- **All checks.** -/
theorem ex_punctured_le (μ : Law Ω) {hidden : Ω → Stop I → Prop} {further : Stop I → Prop} {w : Ω → Stop I → ℝ}
    {ξ : Bool → ℝ} (rare : ∀ q, μ.pr (hidden · q) ≤ ξ q.superposed) (le_one : ∀ ω q, w ω q ≤ 1)
    (uncounted : ∀ ω q, further q → ¬ hidden ω q → w ω q = 0) (l : List (Instruction I W Q)) (s : State W)
    (φ : Ω → Ket (Bits Q)) (ψ : Ket (Bits Q)) :
    μ.ex (fun ω => punctured O (fun q => hidden ω q ∨ further q) (fun _ => 0) (w ω) l s (φ ω)) ≤
      2 * μ.ex (fun ω => normSq (φ ω - ψ)) + 4 * (l.map (exposure ξ)).sum * normSq ψ := by
  induction l generalizing s φ ψ with
  | nil => simpa [punctured] using μ.ex_nonneg _ fun ω => normSq_nonneg (φ ω - ψ)
  | cons i l ih =>
    let φ' ω := passed (fun q => hidden ω q ∨ further q) s i (φ ω)
    let ψ' := passed further s i ψ
    have now := μ.ex_mono fun ω => caught_le (le_one ω) (uncounted ω) s i (φ ω) ψ
    have later := Finset.sum_le_sum (s := .univ) fun x _ =>
      ih (nextState O s i x) (fun ω => nextKet O s (φ' ω) i x) (nextKet O s ψ' i x)
    have contracts := μ.ex_mono fun ω => sum_normSq_nextKet_sub_le O s (φ' ω) ψ' i
    have exposed : ∑ z, ‖ψ z‖ ^ 2 * μ.pr (fun ω => ∃ q ∈ asked s z i, hidden ω q) ≤ normSq ψ * exposure ξ i := by
      rw [normSq, Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pr_asked_le μ rare s z i) (sq_nonneg _)
    have shorter : normSq ψ' ≤ normSq ψ := normSq_le_of_norm_le fun z => by
      simp only [ψ', passed]
      cases check further s i z <;> simp
    have nonneg : 0 ≤ (l.map (exposure ξ)).sum := List.sum_nonneg <| List.forall_mem_map.2 fun i _ =>
      (μ.pr_nonneg _).trans (pr_asked_le μ rare s 0 i)
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_sum, ← Law.pr_eq] at now contracts
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_normSq_nextKet] at later
    simp only [punctured, Law.ex_add, Law.ex_sum, List.map_cons, List.sum_cons]
    linarith [mul_le_mul_of_nonneg_left shorter nonneg]

/-- Classical checks only remove transcripts, so they make a stop at a measurement no more likely. -/
theorem punctured_le_without_classical (Y : Stop I → Prop) {w : Stop I → ℝ} (nonneg : ∀ q, 0 ≤ w q)
    (uncounted : ∀ q : Stop I, ¬ q.superposed → w q = 0) (l : List (Instruction I W Q))
    (s : State W) (ψ : Ket (Bits Q)) :
    punctured O Y (fun _ => 0) w l s ψ ≤ punctured O (fun q => Y q ∧ q.superposed) (fun _ => 0) w l s ψ := by
  induction l generalizing s ψ with
  | nil => exact le_rfl
  | cons i l ih =>
    by_cases plain : Count.superpositions i = 0
    · have isClassical {z q} (mem : q ∈ asked s z i) : ¬ q.superposed := fun h => (superposed_iff mem).1 h plain
      have unchecked : passed (fun q => Y q ∧ q.superposed) s i ψ = ψ := funext fun z => by
        obtain ⟨stop, -⟩ | ⟨q, mem, inside, -⟩ := check_cases (fun q => Y q ∧ q.superposed) s i z
        exacts [by rw [passed, stop]; rfl, (isClassical mem inside.2).elim]
      refine add_le_add (le_trans (Finset.sum_nonpos fun z _ => ?_) (caught_nonneg _ s ψ nonneg i))
        (Finset.sum_le_sum fun x _ => ?_)
      · obtain ⟨stop, -⟩ | ⟨q, mem, -, stop⟩ := check_cases Y s i z
        exacts [by simp [stop], by simp [stop, uncounted q (isClassical mem)]]
      · rcases passed_all_or_none Y s ψ plain with all | none
        · rw [all, unchecked]
          exact ih _ _
        · rw [none, nextKet_zero, punctured_zero]
          exact punctured_nonneg _ _ _ _ _ (fun _ => le_rfl) nonneg
    · have same : check (fun q => Y q ∧ q.superposed) s i = check Y s i :=
        funext fun z => check_congr fun q mem => and_iff_left ((superposed_iff mem).2 plain)
      rw [punctured, punctured]
      unfold caught passed
      rw [same]
      exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ih _ _)

end Punctured

open Punctured

/-- The run is punctured at `Y ω`, and a stop counts if it has the property `F ω`. This set is the union of a fixed set
of further stops, which do not count, and a hidden set that contains each fixed query with probability at most ξ. -/
def IsHidden (μ : Law Ω) (Y : Ω → QuerySet I) (F : Ω → Stop I → Prop) (ξ : ℝ) : Prop :=
  ∃ (hidden : Ω → QuerySet I) (further : QuerySet I), (∀ ω k q, Y ω k q ↔ hidden ω k q ∨ further k q) ∧
    (∀ k q, μ.pr (hidden · k q) ≤ ξ) ∧ ∀ ω q, (Y ω).Has q → F ω q → (hidden ω).Has q

variable {μ : Law Ω} {Y : Ω → QuerySet I} {F : Ω → Stop I → Prop} {ξ : ℝ}

/-- **Lemma 11.3,** for all stops. -/
theorem IsHidden.rarely_stops (h : IsHidden μ Y F ξ) (E : QuantumProgram I In Out) (O : I.Oracles) (x : Bits In) :
    μ.ex (fun ω => stopsAt E O (Y ω) x (F ω)) ≤ 4 * ((usage E).N + (usage E).Nd + (usage E).Q) * ξ := by
  obtain ⟨hidden, further, union, rare, counted⟩ := h
  have bound := ex_punctured_le O μ (hidden := fun ω => (hidden ω).Has) (further := further.Has) (ξ := fun _ => ξ)
    (w := fun ω q => if F ω q then 1 else 0) (fun q => rare _ _) (fun _ _ => by split_ifs <;> norm_num)
    (fun ω q inside outside => ite_eq_right fun h => outside (counted ω q ((union ..).2 (.inr inside)) h))
    E.instructions (.start x) (fun _ => zeroState) zeroState
  have same (ω) : (Y ω).Has = fun q => (hidden ω).Has q ∨ further.Has q := funext fun _ => propext (union ..)
  simp only [sum_exposure, sub_self, normSq_zero, normSq_zeroState, Law.ex_const, ← same, ← stopsAt_eq] at bound
  linarith

/-- **Lemma 11.3,** for the stops at measurements. -/
theorem IsHidden.rarely_stops_superposed (h : IsHidden μ Y F ξ) (E : QuantumProgram I In Out) (O : I.Oracles)
    (x : Bits In) : μ.ex (fun ω => stopsAt E O (Y ω) x fun q => F ω q ∧ q.superposed) ≤ 4 * (usage E).Q * ξ := by
  obtain ⟨hidden, further, union, rare, counted⟩ := h
  have bound := ex_punctured_le O μ (hidden := fun ω q => (hidden ω).Has q ∧ q.superposed)
    (further := fun q => further.Has q ∧ q.superposed) (ξ := fun superposed => if superposed then ξ else 0)
    (w := fun ω q => if F ω q ∧ q.superposed then 1 else 0)
    (fun q => by cases q.superposed; exacts [by simp, by simpa using rare q.kind q.input])
    (fun _ _ => by split_ifs <;> norm_num)
    (fun ω q inside outside => ite_eq_right fun h => outside ⟨counted ω q ((union ..).2 (.inr inside.1)) h.1, h.2⟩)
    E.instructions (.start x) (fun _ => zeroState) zeroState
  refine le_trans (μ.ex_mono fun ω => ?_) (bound.trans_eq (by simp [sum_exposure, mul_assoc]))
  rw [stopsAt_eq]
  refine (punctured_le_without_classical O _ (fun _ => by split_ifs <;> norm_num)
    (fun _ plain => ite_eq_right fun h => plain h.2) _ _ _).trans_eq ?_
  simp only [QuerySet.Has, union, or_and_right]

end EitherKEM
