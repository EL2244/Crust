import CollisionMemory.Model.Cutting
import Shared.Probability.Basic

/-!
# The method of Borodin and Cook

This is Step 4 in the proof of Theorem 7.2(b). If `u` segments print `us` disjoint collisions, then one of them prints `s`.
Whatever that segment inherits, it does no better than the sum over all the basis states of the memory.
-/

noncomputable section
namespace CollisionMemory
open Matrix Finset Shared.Quantum
variable {X Y L O E : Type} [Fintype L] [Fintype O] [Fintype E]

/-- The pigeonhole principle for disjoint collisions. -/
theorem AreCollisions.of_union [DecidableEq X] {a b : ℕ} {f : X → Y} {old new : Finset (X × X)}
    (h : AreCollisions (a + b) f (old ∪ new)) : AreCollisions a f old ∨ AreCollisions b f new := by
  obtain ⟨all, position, inj, mem⟩ := h
  have select {n : ℕ} {pairs : Finset (X × X)} (sub : pairs ⊆ old ∪ new)
      (many : n ≤ (univ.filter fun i => (position (i, false), position (i, true)) ∈ pairs).card) :
      AreCollisions n f pairs := by
    refine ⟨fun p hp => all p (sub hp), fun x => position ((Finset.equivFin _).symm (x.1.castLE many), x.2),
      fun x x' eq => ?_, fun i => (mem_filter.1 ((Finset.equivFin _).symm (i.castLE many)).2).2⟩
    obtain ⟨first, second⟩ := Prod.mk.inj (inj eq)
    exact Prod.ext (Fin.castLE_injective many (Equiv.injective _ (Subtype.ext first))) second
  have count := card_union_le (univ.filter fun i => (position (i, false), position (i, true)) ∈ old)
    (univ.filter fun i => (position (i, false), position (i, true)) ∈ new)
  rw [← filter_or, filter_true_of_mem fun i _ => mem_union.1 (mem i), card_univ, Fintype.card_fin] at count
  exact Or.imp (select subset_union_left) (select subset_union_right) (by omega)

theorem outcomeProb_le_of_injective {φ : Ket E} {ψ : Ket O} {event : E → Prop} {event' : O → Prop} (σ : E → O)
    (inj : σ.Injective) (same : ∀ e, ψ (σ e) = φ e) (implies : ∀ e, event e → event' (σ e)) :
    outcomeProb φ event ≤ outcomeProb ψ event' := by
  refine (outcomeProb_mono φ implies).trans (le_trans (le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map ⟨σ, inj⟩)) fun _ _ _ => by split_ifs <;> positivity))
  simp only [Finset.sum_map, outcomeProb, Function.Embedding.coeFn_mk, same]

/-- A segment does not change the probability of an event in the earlier record. -/
theorem outcomeProb_extend_old {I : Type} [DecidableEq L] {U : I → Matrix O L ℂ} (G : I → Ket (L × E)) {f : I}
    (hU : IsIsometry (U f)) (event : E → Prop) :
    outcomeProb (extend U G f) (fun z => event z.2) = outcomeProb (G f) fun z => event z.2 := by
  rw [outcomeProb_eq_sum_snd, outcomeProb_eq_sum_snd]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : event e
  · simp only [h, outcomeProb_true]
    exact hU.normSq_mulVec fun a => G f (a, e)
  · simp only [h, outcomeProb_false]

/-- **Guessing the memory.** A density operator is at most the identity. -/
theorem outcomeProb_extend_new {I : Type} (U : I → Matrix O L ℂ) {G : I → Ket (L × E)} {f : I} (unit : IsState (G f))
    (event : O → Prop) :
    outcomeProb (extend U G f) (fun z => event z.1) ≤ ∑ a, outcomeProb (fun o => U f o a) event := by
  rw [outcomeProb_eq_sum_fst]
  refine le_trans (sum_le_sum fun o _ => ?_) (le_of_eq sum_comm)
  by_cases h : event o
  · simp only [h, outcomeProb_true, ite_true]
    calc _ ≤ ∑ e, (∑ a, ‖U f o a‖ ^ 2) * normSq fun a => G f (a, e) := sum_le_sum fun e _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun a _ => (norm_mul _ _).le) 2).trans
            (sum_mul_sq_le_sq_mul_sq _ _ _)
      _ = _ := by rw [← Finset.mul_sum, ← normSq_eq_sum_snd, unit.normSq_eq, mul_one]
  · simp [h]

namespace Computation
variable [Fintype X] [DecidableEq X] (A : Computation X Y) (pairs : ℕ → A.Entry → Finset (X × X))

/-- All the pairs in a record. -/
def printed (t : ℕ) (record : Fin (t + 1) → A.Entry) : Finset (X × X) := univ.biUnion fun i : Fin (t + 1) => pairs i (record i)

theorem printed_add (d : ℕ) (blank : A.Entry) (t : ℕ) : ∃ new : (Fin (t + 1) → A.Entry) → Finset (X × X), ∀ record,
    A.printed pairs (d + t) record = A.printed pairs d (A.split d blank t record).2 ∪ new (A.split d blank t record).1 := by
  induction t with
  | zero => exact ⟨fun _ => ∅, fun record => (union_empty _).symm⟩
  | succ t ih =>
    obtain ⟨new, eq⟩ := ih
    refine ⟨fun record => new (Fin.init record) ∪ pairs (d + t + 1) (record (Fin.last _)), fun record => ?_⟩
    simp only [split, Fin.init_snoc, Fin.snoc_last, ← union_assoc, ← eq]
    ext p
    simp only [printed, mem_union, mem_biUnion, mem_univ, true_and]
    exact Fin.exists_fin_succ' (n := d + t + 1)

omit [DecidableEq X] in
/-- The union bound for an event that implies an event of the past or an event of the segment. -/
theorem outcomeProb_add_le (d : ℕ) (blank : A.Entry) (t : ℕ) (f : X → Y) {event : (Fin (d + t + 1) → A.Entry) → Prop}
    {old : (Fin (d + 1) → A.Entry) → Prop} {new : (Fin (t + 1) → A.Entry) → Prop}
    (implies : ∀ record, event record → old (A.split d blank t record).2 ∨ new (A.split d blank t record).1) :
    outcomeProb (A.state (d + t) f) (fun z => event z.2) ≤ outcomeProb (A.state d f) (fun z => old z.2) +
      ∑ a, outcomeProb (fun o => A.segment d blank t f o a) fun o => new o.2 := by
  have inj : Function.Injective fun z : A.Memory × (Fin (d + t + 1) → A.Entry) =>
      ((z.1, (A.split d blank t z.2).1), (A.split d blank t z.2).2) := fun z z' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (A.split_injective d blank t (Prod.ext h.1.2 h.2))
  have cut := outcomeProb_le_of_injective (φ := A.state (d + t) f) (ψ := extend (A.segment d blank t) (A.state d) f)
    (event := fun z => event z.2) (event' := fun z => old z.2 ∨ new z.1.2) _ inj
    (fun z => by simpa only [extend, mulVec, dotProduct] using A.extend_split d blank t f z.1 z.2) fun z => implies z.2
  have union := outcomeProb_or_le (extend (A.segment d blank t) (A.state d) f) (fun z => old z.2) fun z => new z.1.2
  have past := outcomeProb_extend_old (U := A.segment d blank t) (A.state d) (A.isIsometry_segment d blank t f) old
  have segment := outcomeProb_extend_new (A.segment d blank t) (G := A.state d) (A.isState_state d f) fun o => new o.2
  exact cut.trans (union.trans (add_le_add past.le segment))

/-- Suppose that no algorithm with `t` queries and this much memory finds `s` collisions with probability above `q`. Then each
segment of `t` queries adds at most `q` times the dimension of the memory. -/
theorem printed_le [Fintype Y] [Nonempty Y] {s t : ℕ} {q : ℝ}
    (short : ∀ (E : Type) [Fintype E] (G : (X → Y) → Ket E) (out : E → Finset (X × X)),
      QueryState t (Fintype.card A.Memory) G →
        (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions s f (out e)) ≤ q)
    (u n : ℕ) (le : n ≤ (u + 1) * t) :
    (unif (X → Y)).ex (fun f => outcomeProb (A.state n f) fun z => AreCollisions ((u + 1) * s) f (A.printed pairs n z.2)) ≤
      q + u * (Fintype.card A.Memory * q) := by
  induction u generalizing n with
  | zero => simpa using short _ _ (fun z => A.printed pairs n z.2) (A.queryState (t := n) (by omega) le_rfl)
  | succ u ih =>
    rw [Nat.succ_mul] at le
    obtain ⟨d, r, rfl, past, present⟩ : ∃ d r, n = d + r ∧ d ≤ (u + 1) * t ∧ r ≤ t := ⟨n - t, min n t, by omega⟩
    obtain ⟨-, blank⟩ := A.start_isState.nonempty
    obtain ⟨new, eq⟩ := A.printed_add pairs d blank r
    have either (f : X → Y) := A.outcomeProb_add_le d blank r f
      (event := fun record => AreCollisions ((u + 1 + 1) * s) f (A.printed pairs (d + r) record))
      (old := fun record => AreCollisions ((u + 1) * s) f (A.printed pairs d record))
      (new := fun record => AreCollisions s f (new record)) fun record found => by
        rw [eq, Nat.succ_mul (u + 1)] at found
        exact found.of_union
    have restarted (a : A.Memory) : QueryState t (Fintype.card A.Memory) fun f o => A.segment d blank r f o a := by
      have state := (A.restart d blank a).queryState present le_rfl
      rwa [funext (A.state_restart d blank a r)] at state
    have total := Law.ex_mono (unif (X → Y)) either
    rw [Law.ex_add, Law.ex_sum] at total
    have segment := sum_le_sum (s := univ) fun a _ => short _ _ (fun z => new z.2) (restarted a)
    refine (total.trans (add_le_add (ih d past) segment)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast
    ring

end Computation
end CollisionMemory
