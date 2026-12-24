import Garbling.Blind.Decoupling.Sparse

/-!
# The continuations of the watched views (Appendix A.5.2)

Each of the `d²` pairs of watched views runs the rest of the protocol. The count in the next files shows that the
queries of these runs stay nearly independent of a hidden view while the learner publishes. It uses very little about
the protocol, and this file says what.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

/-- What the count needs to know about the protocol, and its two parameters `τ` and `cap`. -/
structure Continuation (K : Crowd) where
  /-- A bound on the number of queries in a list or a run. -/
  n : ℕ
  /-- A bound on the weights before the step. -/
  ε : ℝ
  /-- The queries that a view holds, which are the paper's `X_S(w)`. -/
  X : K.View → Query → Prop
  sparse : K.Sparse X ε
  listed : ∀ w, ∀ q ∈ K.list w, X w q
  short : ∀ p, ∀ w ∈ (K.law p).support, (K.list w).keys.card ≤ n
  /-- Every query can be looked up. -/
  probes : ∀ q, ∃ r, ∀ a, K.finds r q a
  /-- The queries of the remaining rounds, given two views and a table. -/
  Q : K.View → K.View → Table → Finset Query
  small : ∀ a b H, (Q a b H).card ≤ n
  /-- Two runs are the same unless the tables differ on a query that both make and neither view lists. -/
  agree : ∀ a b H H', (∀ q ∈ Q a b H, q ∈ Q a b H' → q ∉ K.list a → q ∉ K.list b → H' q = H q) →
    Q a b H' = Q a b H
  /-- A query is frequent if `τ` continuations are expected to make it. -/
  τ : ℝ
  τ_large : 1 ≤ n * τ
  /-- If there are more frequent queries than this, every continuation is discarded. -/
  cap : ℕ

variable {K : Crowd}

/-- The seat is neither of the two in the pair `c`. We call its view a *third view*. -/
def Foreign (c : Fin K.d × Fin K.d) (k : K.Seat) : Prop := K.watched .alice c.1 ≠ k ∧ K.watched .bob c.2 ≠ k

theorem foreign_of_isRight {c : Fin K.d × Fin K.d} {k : K.Seat} (h : k.2.isRight) : Foreign c k := by
  constructor <;> rintro rfl <;> simp at h

namespace Continuation
variable (C : K.Continuation)

/-- The queries of the continuation of the pair `c` on the table `H`, which are the paper's `Q_ij(H)`. -/
def run (Y : Party × Fin K.d → K.View) (c : Fin K.d × Fin K.d) (H : Table) : Finset Query :=
  C.Q (Y (.alice, c.1)) (Y (.bob, c.2)) H

/-- The queries of the continuation on the true table. -/
def made (c : Fin K.d × Fin K.d) (ω : K.Sample) : Finset Query := C.run (K.watch ω) c ω.2

/-- On the true table, the continuation makes a query that a third view holds. -/
def Contact (c : Fin K.d × Fin K.d) (ω : K.Sample) : Prop := ∃ k, Foreign c k ∧ Meets (C.made c ω) (C.X (ω.1 k))

/-- A bound on the probability of this event. -/
def contact : ℝ := K.size * (C.n * C.ε)

theorem τ_pos : 0 < C.τ := pos_of_mul_pos_right (one_pos.trans_le C.τ_large) C.n.cast_nonneg

theorem contact_nonneg : 0 ≤ C.contact := by have := C.sparse.nonneg; unfold contact; positivity

variable {C} in
theorem run_update {c : Fin K.d × Fin K.d} {k : K.Seat} (h : Foreign c k) (v : K.Seat → K.View) (w : K.View)
    (H H' : Table) : C.run (K.watch (Function.update v k w, H)) c H' = C.run (K.watch (v, H)) c H' := by
  simp only [run, watch, Function.update_of_ne h.1, Function.update_of_ne h.2]

/-- On the true table a continuation does not depend on the third views, so it rarely meets one. -/
theorem pr_contact_le (c : Fin K.d × Fin K.d) : K.sample.pr (C.Contact c) ≤ C.contact := by
  rw [Law.pr_prod']
  exact Law.ex_le_const _ fun H => C.sparse.pr_meets_le (Foreign c) (A := fun v => C.made c (v, H))
    (fun _ => C.small _ _ _) fun _ h v w => run_update h v w H H

end Continuation

end Garbling.Blind.Crowd
