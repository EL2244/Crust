import Superlinear.Compaction.Error
import Superlinear.Selection.AtEachSite

/-! # One round of compaction, as an array sum (Construction 9.4 and Lemma B.3)

Every site has items at its left vertices `J`, and we want the product of a function `I` over all items. A round
evaluates a cheap approximation `R` at the left vertices and sends a few items on to the `n` right vertices of each
site. There the same problem is left, for half as many items. A right vertex that receives nothing holds an `idle` item,
at which `I` is 1. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G J β : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Bits β]
  [AddCommGroup β] [LinearBits β] {n : ℕ}

namespace Compaction
variable (target : J → Fin 8 → Fin n) (offset : J → Fin 8 → G)

/-! ## What the right vertices receive -/

/-- Given the items and the choices of all left vertices, the item that arrives at the right vertex `r` of site 0, or
`idle` if none does. In a matching at most one edge brings an item, so the vertex can add up what its edges bring. -/
def received (idle : β) (p : (G → J → β) × (G → J → Choice)) (r : Fin n) : β :=
  idle + ∑ e ∈ incoming target r,
    if (p.2 (-offset e.1 e.2) e.1).2 ∧ chosenEdge (p.2 (-offset e.1 e.2) e.1).1 = e.2
    then idle + p.1 (-offset e.1 e.2) e.1 else 0

/-- The left vertices that send their items to the right vertex `x`. -/
def senders (C : G → J → Choice) (x : Fin n × G) : Finset (J × G) :=
  (univ.filter fun v : J × G => (C v.2 v.1).2).filter fun v => lift target offset v (chosenEdge (C v.2 v.1).1) = x

theorem received_eq_sum (idle : β) (D : G → J → β) (C : G → J → Choice) (a : G) (r : Fin n) :
    received target offset idle (fun b => D (b + a), fun b => C (b + a)) r =
      idle + ∑ v ∈ senders target offset C (r, a), (idle + D v.2 v.1) := by
  rw [received, ← sum_filter]
  -- An edge that brings an item corresponds to its left vertex.
  refine congrArg _ (sum_nbij' (fun e => (e.1, -offset e.1 e.2 + a)) (fun v => (v.1, chosenEdge (C v.2 v.1).1))
    ?_ ?_ ?_ ?_ fun _ _ => rfl)
  all_goals simp only [senders, lift, incoming, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  · rintro e ⟨vertex, sends, chosen⟩
    rw [chosen]
    exact ⟨sends, vertex, by abel⟩
  · rintro v ⟨sends, vertex, rfl⟩
    rw [add_comm v.2, neg_add_cancel_left]
    exact ⟨vertex, sends, rfl⟩
  · rintro e ⟨-, -, chosen⟩
    rw [chosen]
  · rintro v ⟨-, -, rfl⟩
    rw [add_comm v.2, neg_add_cancel_left]

/-- In a matching, every item that is sent has a right vertex to itself. So the product of `I` over the right vertices
is its product over the items that are sent. -/
theorem prod_received {I : β → ℝ} {idle : β} (neutral : I idle = 1) (D : G → J → β) {C : G → J → Choice}
    (matching : IsMatching (lift target offset) fun v => (C v.2 v.1).1)
    (allowed : ∀ v : J × G, (C v.2 v.1).2 → (C v.2 v.1).1 ≠ 0) :
    ∏ a, ∏ r, I (received target offset idle (fun b => D (b + a), fun b => C (b + a)) r) =
      ∏ v : J × G, if (C v.2 v.1).2 then I (D v.2 v.1) else 1 := by
  rw [← prod_filter, ← prod_fiberwise _ fun v : J × G => lift target offset v (chosenEdge (C v.2 v.1).1),
    Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun r _ => prod_congr rfl fun a _ => ?_
  show _ = ∏ v ∈ senders target offset C (r, a), _
  rw [received_eq_sum]
  rcases (senders target offset C (r, a)).eq_empty_or_nonempty with none | ⟨v, hv⟩
  · simp [none, neutral]
  have alone : senders target offset C (r, a) = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
    simp only [senders, mem_filter, mem_univ, true_and] at hu hv
    exact matching.chosen_injective (allowed u hu.1) (allowed v hv.1) (hu.2.trans hv.2.symm)⟩
  rw [alone, sum_singleton, prod_singleton, LinearBits.add_add_cancel_left]

/-! ## The round -/

/-- One round on the items `D`. The left vertices use the approximation `R`, and `Ψ` is whatever is done with the items
at the right vertices. -/
def oneRound (idle : β) (R : β → ℝ) (Ψ : (G → Fin n → β) → ℝ) (D : G → J → β) : ℝ :=
  ∑ c : J × G → Choice, leftFactor (lift target offset) (fun v => R (D v.2 v.1)) c *
    Ψ fun a => received target offset idle (fun b => D (b + a), fun b j => c (j, b + a))

variable {target offset} {I R : β → ℝ} {Ψ : (G → Fin n → β) → ℝ} {idle : β} {m s t : ℕ} {η ε : ℝ}

/-- The error of a round is that of `Ψ`, magnified by 1024 for each left vertex, plus that of Lemma 9.3. -/
theorem oneRound_error (graph : Concentrates (lift target offset) (sparsity * m)) (neutral : I idle = 1)
    (bounded : ∀ x, |I x| ≤ 1) (close : ∀ x, |R x - I x| ≤ η) (η1 : η ≤ 1)
    (rest : ∀ D, |Ψ D - ∏ a, ∏ r, I (D a r)| ≤ ε) (D : G → J → β) :
    |oneRound target offset idle R Ψ D - ∏ a, ∏ j, I (D a j)| ≤ 1024 ^ Fintype.card (J × G) * (ε + 2 * η ^ m) := by
  have two (x : β) : |R x| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub (R x) (I x), bounded x, close x]
  let ideal := corrected (lift target offset) (fun v => I (D v.2 v.1)) fun v => R (D v.2 v.1)
  have sending : |oneRound target offset idle R Ψ D - ideal| ≤ 1024 ^ Fintype.card (J × G) * ε := by
    refine sending_error ((abs_nonneg _).trans (rest 0)) (fun _ => two _) _ fun c matching allowed => ?_
    rw [← prod_received target offset neutral D (C := fun a j => c (j, a)) matching allowed]
    exact rest _
  have correcting : |ideal - ∏ v : J × G, I (D v.2 v.1)| ≤ 2 * 1024 ^ Fintype.card (J × G) * η ^ m :=
    corrected_error graph ((abs_nonneg _).trans (close 0)) η1 (fun _ => two _)
      fun _ => (abs_sub_comm _ _).trans_le (close _)
  rw [Fintype.prod_prod_type, prod_comm] at correcting
  exact ((abs_sub_le _ ideal _).trans (add_le_add sending correcting)).trans (le_of_eq (by ring))

variable (offset) (degree : ∀ r, (incoming target r).card ≤ 64)
include degree

/-- Each of the 64 edges at a right vertex takes five gates for each bit of an item, and a table of 2560 gates that
tells whether it is the chosen edge. -/
theorem received_circ (idle : β) : HasCirc (received target offset idle) (n * (164000 + 321 * len β)) := by
  have choice (i : Fin 8) : HasCirc (fun x : Word 8 => chosenEdge x = i) 2560 := (HasCirc.table _).mono (by simp)
  refine (HasCirc.pi_const (s := 164000 + 321 * len β) fun r => ?_).mono (by simp)
  unfold received
  gates
  linarith [degree r, Nat.mul_le_mul_right (len β) (degree r)]

/-- A round costs at most this many times the size of the approximation, for each right vertex. Most of it is for
`received`. -/
def roundCost : ℕ := 200000

/-- A round is an array sum. Here `t` is the size of the approximation, and `s` that of the rest. -/
theorem isArraySum_oneRound [Fintype β] (idle : β) (approx : IsSignedSum R t) (rest : IsArraySum (arrays _ _) Ψ s)
    (short : len β < t) (hJ : Fintype.card J ≤ 2 * n) (n0 : 0 < n) :
    IsArraySum (arrays G (J → β)) (oneRound target offset idle R Ψ) (s + roundCost * (n * t)) := by
  let _ : Strings β := { bijective := ⟨Faithful.inj, LinearBits.surj⟩ }
  let A := (arrays G (J → β)).withArray (J → Choice)
  -- Given the choices, the three factors are the test for a matching, the left vertices and the right vertices.
  have matching :=
    IsArrayCount.test A ((matchingHere_circ offset degree).comp (f := fun x a j => (x.2 a j).1) (t := 0) (by gates))
  have vertex (j : J) : IsSignedSum (fun p : (G → J → β) × (G → J → Choice) =>
      vertexFactor (p.2 0 j).1 (p.2 0 j).2 (R (p.1 0 j))) (100 + 100 + 2 + (1 + 7 * (t + 0) + 6) + 2) :=
    ((IsSignedSum.test (by gates)).mul (.sign (by unfold selectionParity; gates))).mul
      (.switch (by gates) (approx.comp (by gates)))
  have left := IsArraySum.product A (.prod univ fun j _ => vertex j)
  have right := (rest.comp (B := A.withArray (Fin n → β)) (Circ.snd Circ.id) fun _ _ => rfl).subst
    (received_circ offset degree idle)
  refine (((matching.isArraySum.mul left).mul right).sum.congr fun D => ?value).mono ?size
  case value =>
    symm
    refine Fintype.sum_equiv ⟨fun C v => C v.2 v.1, fun c a j => c (j, a), fun _ => rfl, fun _ => rfl⟩ _ _ fun C => ?_
    simp only [leftFactor, A, prod_act, arrays_act, Equiv.coe_fn_mk, zero_add]
    rw [matching_iff target offset fun a j => (C a j).1, Fintype.prod_prod_type, prod_comm]
  case size =>
    lengths
    unfold roundCost
    linarith [Nat.mul_le_mul_left n short, Nat.mul_le_mul_right t hJ, Nat.zero_le (n * len β)]

end Compaction
end Superlinear
