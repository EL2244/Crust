import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-! Shared tools: root count, adaptive provers and verifiers, one-time pads.
Probabilities are counts: Pr[E] ≤ k/q over m challenges is written #E * q ≤ k * q^m. -/
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep

theorem roots_le {F : Type*} [Field F] [Fintype F] (p : F[X]) (hp : p ≠ 0) :
    #{x | p.eval x = 0} ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  simp only [mem_val, mem_filter, mem_univ, true_and] at hx
  exact (mem_roots hp).2 hx

/-- An adaptive prover for n rounds: a message, then a continuation for every challenge. -/
def Strat (M C : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => M × (C → Strat M C n)

/-- Messages sent by the prover on a challenge vector (message i sees challenges before i). -/
def Strat.msgs {M C : Type} : {n : ℕ} → Strat M C n → (Fin n → C) → Fin n → M
  | 0, _, _ => Fin.elim0
  | _+1, P, r => Fin.cons P.1 ((P.2 (r 0)).msgs (Fin.tail r))

/-- An arbitrary (malicious) verifier: each challenge is any function of the messages so far. -/
def VStrat (M C : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => M → C × VStrat M C n

def VStrat.chal {M C : Type} : {n : ℕ} → VStrat M C n → (Fin n → M) → Fin n → C
  | 0, _, _ => Fin.elim0
  | _+1, V, e => Fin.cons (V (e 0)).1 ((V (e 0)).2.chal (Fin.tail e))

/-- Real interaction in which message i is sent as (true message) + pad i. -/
def padRun {M C : Type} [Add M] : {n : ℕ} → Strat M C n → VStrat M C n → (Fin n → M) → Fin n → M
  | 0, _, _, _ => Fin.elim0
  | _+1, P, V, p => Fin.cons (P.1 + p 0)
      (padRun (P.2 (V (P.1 + p 0)).1) (V (P.1 + p 0)).2 (Fin.tail p))

theorem padRun_iff {M C : Type} [Add M] : ∀ {n : ℕ} (P : Strat M C n) (V : VStrat M C n)
    (p e : Fin n → M), padRun P V p = e ↔ P.msgs (V.chal e) + p = e
  | 0, _, _, _, _ => by constructor <;> intro _ <;> exact Subsingleton.elim _ _
  | n+1, P, V, p, e => by
    rw [funext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [padRun, Strat.msgs, VStrat.chal, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
      Fin.tail_cons]
    refine and_congr_right fun h => ?_
    rw [h]
    have := padRun_iff (P.2 (V (e 0)).1) (V (e 0)).2 (Fin.tail p) (Fin.tail e)
    rw [funext_iff, funext_iff] at this
    exact this

/-- Perfect masking: for every prover and every adaptive verifier, each transcript comes from
exactly one pad vector. So uniform pads give a uniform transcript, whatever the witness. -/
theorem pad_unique {M C : Type} [AddCommGroup M] {n : ℕ} (P : Strat M C n) (V : VStrat M C n)
    (e : Fin n → M) : ∃! p, padRun P V p = e := by
  refine ⟨e - P.msgs (V.chal e), (padRun_iff ..).2 (by abel), fun p hp => ?_⟩
  exact eq_sub_of_add_eq' ((padRun_iff ..).1 hp)

theorem pad_bijective {M C : Type} [AddCommGroup M] {n : ℕ} (P : Strat M C n) (V : VStrat M C n) :
    Function.Bijective (padRun P V) :=
  (Function.bijective_iff_existsUnique _).2 (pad_unique P V)

/-- Messages under a verifier-dependent check: the masks that give transcript e against an
adaptive V are those that give e on the fixed challenges V.chal e (zero pad = plain run). -/
theorem adaptive_count {M C G : Type} [AddCommGroup M] [Fintype G] {n : ℕ} (P : G → Strat M C n)
    (V : VStrat M C n) (e : Fin n → M) :
    #{g | padRun (P g) V 0 = e} = #{g | (P g).msgs (V.chal e) = e} := by
  congr 1; ext g; simp only [mem_filter, padRun_iff, add_zero]

theorem card_cons {C : Type} [Fintype C] {n : ℕ} (A : (Fin (n+1) → C) → Prop) :
    #{r | A r} = ∑ t, #{r | A (Fin.cons t r)} := by
  simp only [card_filter]
  rw [← (Fin.consEquiv (fun _ => C)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- One round of round-by-round counting. -/
theorem count_step {C : Type} [Fintype C] {n k X : ℕ} (A : (Fin (n+1) → C) → Prop) (B : C → Prop)
    (hB : #{t | B t} ≤ k)
    (h : ∀ t, ¬ B t → #{r | A (Fin.cons t r)} * Fintype.card C ≤ X * Fintype.card C ^ n) :
    #{r | A r} * Fintype.card C ≤ (X + k) * Fintype.card C ^ (n+1) := by
  rw [card_cons, sum_mul]
  set q := Fintype.card C with hq
  calc _ ≤ ∑ t : C, (X * q ^ n + if B t then q ^ (n+1) else 0) := by
        refine sum_le_sum fun t _ => ?_
        by_cases hb : B t
        · rw [if_pos hb, pow_succ]
          refine le_add_left (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp [hq])))
        · simpa [hb] using h t hb
    _ = q * (X * q ^ n) + #{t | B t} * q ^ (n+1) := by
        rw [sum_add_distrib, ← sum_filter]; simp [hq]
    _ ≤ _ := by
        have := Nat.mul_le_mul_right (q ^ (n+1)) hB
        calc _ ≤ q * (X * q ^ n) + k * q ^ (n+1) := by omega
          _ = _ := by ring

/-- Two provers whose randomness is g. If every view has the same count for both on each good vector
of challenges fixed in advance, then against every adaptive verifier every test on views with good
challenges has the same count for both. -/
theorem adaptive_same {M C G : Type} [AddCommGroup M] [Fintype M] [Fintype G] {n : ℕ}
    (P P' : G → Strat M C n) (Good : (Fin n → C) → Prop)
    (h : ∀ r e, Good r → #{g | (P g).msgs r = e} = #{g | (P' g).msgs r = e})
    (V : VStrat M C n) (test : (Fin n → M) → Prop) :
    #{g | Good (V.chal (padRun (P g) V 0)) ∧ test (padRun (P g) V 0)}
      = #{g | Good (V.chal (padRun (P' g) V 0)) ∧ test (padRun (P' g) V 0)} := by
  have s : ∀ P : G → Strat M C n,
      #{g | Good (V.chal (padRun (P g) V 0)) ∧ test (padRun (P g) V 0)}
        = ∑ e with Good (V.chal e) ∧ test e, #{g | padRun (P g) V 0 = e} := fun P => by
    rw [sum_card_fiberwise_eq_card_filter]; congr 1; ext g; simp
  rw [s, s]
  exact sum_congr rfl fun e he => by
    rw [adaptive_count, adaptive_count, h _ _ (mem_filter.1 he).2.1]

/-- The prover that adds pad i to the message of round i. -/
def Strat.pad {M C : Type} [Add M] : {n : ℕ} → Strat M C n → (Fin n → M) → Strat M C n
  | 0, _, _ => ()
  | _+1, P, p => (P.1 + p 0, fun c => (P.2 c).pad (Fin.tail p))

theorem Strat.pad_msgs {M C : Type} [Add M] : ∀ {n : ℕ} (P : Strat M C n) (p : Fin n → M)
    (r : Fin n → C), (P.pad p).msgs r = P.msgs r + p
  | 0, _, _, _ => Subsingleton.elim _ _
  | n+1, P, p, r => by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (Strat.pad_msgs (P.2 (r 0)) (Fin.tail p) (Fin.tail r)) j

/-- Any two provers with fresh pads meet the hypothesis of adaptive_same. -/
theorem pad_same {M C : Type} [AddCommGroup M] [Fintype M] {n : ℕ} (P P' : Strat M C n)
    (r : Fin n → C) (e : Fin n → M) :
    #{p | (P.pad p).msgs r = e} = #{p | (P'.pad p).msgs r = e} := by
  simp only [Strat.pad_msgs, ← eq_sub_iff_add_eq', filter_eq', mem_univ, ite_true, card_singleton]

/-- One pad on two messages does not: the difference of the messages shows. -/
theorem pad_twice {M : Type} [AddCommGroup M] [Fintype M] (w : M) (hw : w ≠ 0) :
    let P : M → M → Strat M Unit 2 := fun w g => (g, fun _ => (w + g, fun _ => ()))
    #{g | (P 0 g).msgs default = 0} ≠ #{g | (P w g).msgs default = 0} := by
  intro P
  have : ∀ w g, (P w g).msgs default = 0 ↔ g = 0 ∧ w = 0 := fun w g => by
    rw [funext_iff, Fin.forall_fin_two]
    exact and_congr_right fun h => by
      show w + g = 0 ↔ _
      rw [show g = 0 from h, add_zero]
  simp [this, hw, filter_eq']

end WitnessUpkeep
