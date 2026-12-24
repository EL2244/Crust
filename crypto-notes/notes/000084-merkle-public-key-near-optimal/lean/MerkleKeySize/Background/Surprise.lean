import MerkleKeySize.Background.Records
import Shared.Probability.Divergence.Pinsker
import Shared.Probability.Entropy.Shannon

/-!
# What an event says about the unrecorded part of an oracle

Suppose that the oracle is known to satisfy an event `E`, such as "Alice's coins `r` lead to the public key `pk`". The
*surprise* of `E` is the relative entropy of the conditioned oracle with respect to a fresh one. A run of an algorithm
*notices* a part of it, and uses that part up (`surprise_eq_noticed_add`). All quantities are in nats.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Real
open scoped Classical

section Bayes
variable {Ω β : Type} {μ : Law Ω} {E : Ω → Prop}

theorem mass_map_cond (pos : 0 < μ.pr E) (X : Ω → β) (b : β) :
    ((μ.cond E).map X).mass b = (μ.map X).mass b * (μ.cond (X · = b)).pr E / μ.pr E := by
  simp only [Law.mass_map, Law.pr_cond pos, Law.pr_mul_pr_cond, and_comm]

theorem pr_cond_fiber_pos (pos : 0 < μ.pr E) (X : Ω → β) {a : Ω} (ha : a ∈ (μ.cond E).support) :
    0 < (μ.cond (X · = X a)).pr E :=
  have ⟨mem, holds⟩ := (Law.mem_support_cond pos).1 ha
  Law.pr_pos_iff.2 ⟨a, (Law.mem_support_cond (Law.pr_fiber_pos X mem)).2 ⟨mem, rfl⟩, holds⟩

/-- The chain rule for the relative entropy of `μ.cond E` with respect to `μ`. -/
theorem neg_log_pr_eq_klDiv_add (pos : 0 < μ.pr E) (X : Ω → β) :
    -log (μ.pr E) = klDiv ((μ.cond E).map X) (μ.map X) + (μ.cond E).ex fun a => -log ((μ.cond (X · = X a)).pr E) := by
  rw [klDiv, Law.ex_map, ← Law.ex_add, ← (μ.cond E).ex_const (-log (μ.pr E))]
  refine Law.ex_congr_support _ fun a ha => ?_
  have seen : 0 < (μ.map X).mass (X a) := Law.pr_fiber_pos X (Law.support_cond_subset _ _ ha)
  rw [mass_map_cond pos, mul_div_assoc, mul_div_cancel_left₀ _ seen.ne', log_div (pr_cond_fiber_pos pos X ha).ne' pos.ne']
  ring

/-- A variable with `n` values has entropy at most `log n`. -/
theorem ex_neg_log_mass_le [Fintype β] (ν : Law β) : (ν.ex fun b => -log (ν.mass b)) ≤ log (Fintype.card β) := by
  have := ν.entropy_le_logb_card
  simp only [Law.entropy, logb, ← neg_div, Law.ex_div_const] at this
  exact (div_le_div_iff_of_pos_right log_two_pos).1 this

end Bayes

namespace Record
variable {Q R α : Type} [Finite Q] [Finite R] [Nonempty R] {L : Record Q R} {E : (Q → R) → Prop} {x : Q} {y : R}

/-- The information that `E` carries about the part of the oracle outside `L`. -/
def surprise (L : Record Q R) (E : (Q → R) → Prop) : ℝ := -log (L.oracles.pr E)

/-- The distribution `ν_x` of the value at `x`, given the record and `E`. -/
def answer (L : Record Q R) (E : (Q → R) → Prop) (x : Q) : Law R := (L.oracles.cond E).map (· x)

/-- The distribution of the record after a run of `A`, given the present record and `E`. -/
def view (L : Record Q R) (E : (Q → R) → Prop) (A : QueryAlg Q R α) : Law (Record Q R) := (L.oracles.cond E).map (L.add A)

/-- How much a run of `A` notices of `E`: the relative entropy of its view with respect to its view of a fresh oracle. -/
def noticed (L : Record Q R) (E : (Q → R) → Prop) (A : QueryAlg Q R α) : ℝ := klDiv (L.view E A) (L.oracles.map (L.add A))

theorem surprise_nonneg (L : Record Q R) (E : (Q → R) → Prop) : 0 ≤ L.surprise E :=
  neg_nonneg.2 (log_nonpos (Law.pr_nonneg _ _) (Law.pr_le_one _ _))

theorem klAtMost_noticed (L : Record Q R) (E : (Q → R) → Prop) (A : QueryAlg Q R α) :
    KLAtMost (L.view E A) (L.oracles.map (L.add A)) (L.noticed E A) :=
  ⟨Law.support_map_mono (Law.support_cond_subset _ _) _, le_rfl⟩

theorem noticed_nonneg (L : Record Q R) (E : (Q → R) → Prop) (A : QueryAlg Q R α) : 0 ≤ L.noticed E A :=
  (L.klAtMost_noticed E A).nonneg

/-- A run uses up what it notices. -/
theorem surprise_eq_noticed_add (pos : 0 < L.oracles.pr E) (A : QueryAlg Q R α) :
    L.surprise E = L.noticed E A + (L.view E A).ex (·.surprise E) :=
  (neg_log_pr_eq_klDiv_add pos (L.add A)).trans <| congrArg _ <| Law.ex_congr_support _ fun O hO => by
    rw [oracles_cond_add (fits_of_mem_support_cond hO)]
    rfl

/-- Pinsker's inequality: a run that notices little has nearly the output that it would have on a fresh oracle. -/
theorem close_run (L : Record Q R) (E : (Q → R) → Prop) (A : QueryAlg Q R α) :
    Close √(L.noticed E A / 2) ((L.oracles.cond E).map (A.run ·)) (L.oracles.map (A.run ·)) := by
  have output (O : Q → R) : A.run ((L.add A O).overlay (Classical.arbitrary _)) = A.run O := run_eq_of_fits_add fits_overlay
  simpa only [view, Law.map_map, output] using
    (L.klAtMost_noticed E A).close.map fun L' => A.run (L'.overlay (Classical.arbitrary _))

/-! ## One query at a time -/

theorem pr_set_pos (pos : 0 < L.oracles.pr E) (new : L x = none) (hy : y ∈ (L.answer E x).support) :
    0 < (L.set x y).oracles.pr E := by
  obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 hy
  exact oracles_cond_apply new ▸ pr_cond_fiber_pos pos (· x) hO

theorem cond_eq_answer_bind (pos : 0 < L.oracles.pr E) (new : L x = none) :
    L.oracles.cond E = (L.answer E x).bind fun y => (L.set x y).oracles.cond E := by
  refine (Law.map_bind_cond _ (· x)).symm.trans (Law.bind_congr_support _ fun y hy => ?_)
  obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 hy
  obtain ⟨mem, holds⟩ := (Law.mem_support_cond pos).1 hO
  rw [← oracles_cond_apply new, Law.cond_cond (F := fun O' : Q → R => O' x = O x) (Law.pr_pos_iff.2 ⟨O, mem, holds, rfl⟩),
    Law.cond_cond (E := fun O' : Q → R => O' x = O x) (Law.pr_pos_iff.2 ⟨O, mem, rfl, holds⟩)]
  simp only [and_comm]

theorem surprise_eq_klDiv_add (pos : 0 < L.oracles.pr E) (new : L x = none) :
    L.surprise E = klDiv (L.answer E x) (unif R) + (L.answer E x).ex fun y => (L.set x y).surprise E := by
  have := neg_log_pr_eq_klDiv_add pos (· x)
  simp only [oracles_map_apply new, oracles_cond_apply new] at this
  exact this

variable {k : R → QueryAlg Q R α}

theorem view_ret (a : α) : L.view E (.ret a) = Law.pure L :=
  (Law.map_congr_support _ fun _ hO => add_ret (fits_of_mem_support_cond hO) a).trans (Law.map_const _ _)

theorem view_ask_old (old : L x = some y) : L.view E (.ask x k) = L.view E (k y) :=
  Law.map_congr_support _ fun _ hO => add_ask_old (fits_of_mem_support_cond hO) old

theorem view_ask_new (pos : 0 < L.oracles.pr E) (new : L x = none) :
    L.view E (.ask x k) = (L.answer E x).bind fun y => (L.set x y).view E (k y) := by
  rw [view, cond_eq_answer_bind pos new, Law.bind_map]
  exact Law.bind_congr _ fun y => Law.map_congr_support _ fun _ hO =>
    add_ask_new ((fits_set new).1 (fits_of_mem_support_cond hO)).2

end Record
end MerkleKeySize
