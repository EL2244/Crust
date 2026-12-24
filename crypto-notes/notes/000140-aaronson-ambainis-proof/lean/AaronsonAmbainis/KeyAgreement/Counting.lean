import AaronsonAmbainis.KeyAgreement.ProductStates

/-!
# Sorting the executions by their numbers of queries

The state of a party is the sum of the states in which it has made exactly `n` queries. If Alice's part for `n` and Bob's
part for `m` are both nonzero, then some execution of positive probability has these numbers of queries.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Matrix Shared.Quantum
open scoped Kronecker ComplexOrder

variable {Ω : ProductSpace} {O : QuantumAccess Ω}

/-! ## Sums of product states -/

section
variable {R S J : Type}

theorem sum_kronecker_left (s : Finset J) (ρ : J → Op R) (σ : Op S) : (∑ j ∈ s, ρ j) ⊗ₖ σ = ∑ j ∈ s, ρ j ⊗ₖ σ := by
  ext
  simp [Matrix.sum_apply, sum_mul]

theorem sum_kronecker_right (s : Finset J) (ρ : Op R) (σ : J → Op S) : ρ ⊗ₖ ∑ j ∈ s, σ j = ∑ j ∈ s, ρ ⊗ₖ σ j := by
  ext
  simp [Matrix.sum_apply, mul_sum]

/-- Terms that never occur together with a term of the other sum can be left out. -/
theorem sum_kronecker_sum_filter {ρ : ℕ → Op R} {σ : ℕ → Op S} {qA qB : ℕ} (s s' : Finset ℕ)
    (never : ∀ n m, ¬(n ≤ qA ∧ m ≤ qB) → ρ n ⊗ₖ σ m = 0) :
    (∑ n ∈ s, ρ n) ⊗ₖ ∑ m ∈ s', σ m = (∑ n ∈ s with n ≤ qA, ρ n) ⊗ₖ ∑ m ∈ s' with m ≤ qB, σ m := by
  simp only [sum_kronecker_left, sum_kronecker_right, sum_filter]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hn : n ≤ qA <;> by_cases hm : m ≤ qB <;> simp [hn, hm, never]

/-- If a sum of positive semidefinite matrices is zero, so is each term. -/
theorem eq_zero_of_sum_eq_zero [Fintype R] {s : Finset J} {ρ : J → Op R} (pos : ∀ j, (ρ j).PosSemidef)
    (zero : ∑ j ∈ s, ρ j = 0) {j : J} (hj : j ∈ s) : ρ j = 0 := by
  have total : ∑ j ∈ s, (ρ j).trace.re = 0 := by rw [← Complex.re_sum, ← trace_sum, zero, trace_zero, Complex.zero_re]
  exact eq_zero_of_re_trace (pos j) ((sum_eq_zero_iff_of_nonneg fun j _ => re_trace_nonneg (pos j)).1 total j hj)

end

/-! ## Procedures -/

namespace Procedure
variable {W Out : Type} [Fintype W] [DecidableEq W]

/-- The number of queries in the circuit: the largest number on any path, whether or not it can be taken. -/
def queries : Procedure O W Out → ℕ
  | result _ => 0
  | operate _ _ next => univ.sup fun e => (next e).queries
  | query next => 1 + next.queries
  | classicalQuery next => 1 + univ.sup fun i => (next i).queries

variable (p : Procedure O W Out) (H : Ω) (o : Out)

/-- The counter changes nothing: summed over its values, the states are those of the procedure without it. -/
theorem sum_run_counted {n N : ℕ} (h : n + p.queries < N) (ρ : Op (O.Query × W)) :
    ∑ m ∈ range N, (p.counted n).run H (o, m) ρ = p.run H o ρ := by
  induction p generalizing n ρ <;> simp only [counted, run, queries] at h ⊢
  case result o' => by_cases e : o' = o <;> simp [e]; omega
  case operate K _ next ih =>
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ih e ?_ _
    have := le_sup (f := fun e => (next e).queries) (mem_univ e)
    omega
  case query next ih => exact ih (by omega) _
  case classicalQuery next ih =>
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ih i ?_ _
    have := le_sup (f := fun i => (next i).queries) (mem_univ i)
    omega

theorem run_counted_eq_zero {n m : ℕ} (h : n + p.queries < m) (ρ : Op (O.Query × W)) :
    (p.counted n).run H (o, m) ρ = 0 := by
  induction p generalizing n ρ <;> simp only [counted, run, queries] at h ⊢
  case result o' => exact ite_eq_right (by simp; omega)
  case operate K _ next ih =>
    refine sum_eq_zero fun e _ => ih e ?_ _
    have := le_sup (f := fun e => (next e).queries) (mem_univ e)
    omega
  case query next ih => exact ih (by omega) _
  case classicalQuery next ih =>
    refine sum_eq_zero fun i _ => ih i ?_ _
    have := le_sup (f := fun i => (next i).queries) (mem_univ i)
    omega

/-- What an operation `Ψ` cannot get from the procedure, it cannot get from one value of the counter. -/
theorem map_run_counted_eq_zero {R : Type} [Fintype R] {Ψ : Op (O.Query × W) → Op R} (kraus : HasKraus Ψ)
    {ρ : Op (O.Query × W)} (pos : ρ.PosSemidef) (zero : Ψ (p.run H o ρ) = 0) (n m : ℕ) :
    Ψ ((p.counted n).run H (o, m) ρ) = 0 := by
  rw [← p.sum_run_counted H o (n := n) (N := n + p.queries + m + 1) (by omega), kraus.map_sum] at zero
  exact eq_zero_of_sum_eq_zero (fun j => kraus.posSemidef ((hasKraus_run _ H (o, j)).posSemidef pos)) zero
    (mem_range.2 (by omega))

end Procedure

/-! ## Conversations -/

namespace Conversation
variable {A B Message OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The number of queries in all the circuits that Alice runs for a given transcript. -/
def aliceQueries : Conversation O A B Message OutA OutB → List Message → ℕ
  | aliceSends p next, m :: t => p.queries + (next m).aliceQueries t
  | bobSends _ next, m :: t => (next m).aliceQueries t
  | finish alice _, [] => alice.queries
  | _, _ => 0

/-- The same for Bob. -/
def bobQueries : Conversation O A B Message OutA OutB → List Message → ℕ
  | aliceSends _ next, m :: t => (next m).bobQueries t
  | bobSends p next, m :: t => p.queries + (next m).bobQueries t
  | finish _ bob, [] => bob.queries
  | _, _ => 0

/-- The part of `aliceSide` in which her counter goes from `n` to `a.2`. -/
def aliceCounted (H : Ω) (a : OutA × ℕ) :
    Conversation O A B Message OutA OutB → ℕ → List Message → Op (O.Query × A) → Op (O.Query × A)
  | aliceSends p next, n, m :: t, ρ =>
      ∑ j ∈ range (n + p.queries + 1), (next m).aliceCounted H a j t ((p.counted n).run H (m, j) ρ)
  | bobSends _ next, n, m :: t, ρ => (next m).aliceCounted H a n t ρ
  | finish alice _, n, [], ρ => (alice.counted n).run H a ρ
  | _, _, _, _ => 0

/-- The part of `bobSide` in which his counter goes from `n` to `b.2`. -/
def bobCounted (H : Ω) (b : OutB × ℕ) :
    Conversation O A B Message OutA OutB → ℕ → List Message → Op (O.Query × B) → Op (O.Query × B)
  | aliceSends _ next, n, m :: t, σ => (next m).bobCounted H b n t σ
  | bobSends p next, n, m :: t, σ =>
      ∑ j ∈ range (n + p.queries + 1), (next m).bobCounted H b j t ((p.counted n).run H (m, j) σ)
  | finish _ bob, n, [], σ => (bob.counted n).run H b σ
  | _, _, _, _ => 0

variable (c : Conversation O A B Message OutA OutB) (H : Ω)

theorem hasKraus_aliceSide (a : OutA) (t : List Message) : HasKraus (c.aliceSide H a t) := by
  have zero : HasKraus fun _ : Op (O.Query × A) => (0 : Op (O.Query × A)) := (hasKraus_conj 0).congr (by simp)
  induction c generalizing t <;> rcases t with _ | ⟨m, t⟩
  case aliceSends.cons p _ ih => exact (ih m t).comp (p.hasKraus_run H m)
  case bobSends.cons ih => exact ih m t
  case finish.nil alice _ => exact alice.hasKraus_run H a
  all_goals exact zero

theorem hasKraus_bobSide (b : OutB) (t : List Message) : HasKraus (c.bobSide H b t) := by
  have zero : HasKraus fun _ : Op (O.Query × B) => (0 : Op (O.Query × B)) := (hasKraus_conj 0).congr (by simp)
  induction c generalizing t <;> rcases t with _ | ⟨m, t⟩
  case aliceSends.cons ih => exact ih m t
  case bobSends.cons p _ ih => exact (ih m t).comp (p.hasKraus_run H m)
  case finish.nil _ bob => exact bob.hasKraus_run H b
  all_goals exact zero

theorem sum_aliceCounted (a : OutA) {t : List Message} {n N : ℕ} (h : n + c.aliceQueries t < N) (ρ : Op (O.Query × A)) :
    ∑ k ∈ range N, c.aliceCounted H (a, k) n t ρ = c.aliceSide H a t ρ := by
  induction c generalizing t n ρ <;> rcases t with _ | ⟨m, t⟩ <;>
    simp only [aliceCounted, aliceSide, aliceQueries, sum_const_zero] at h ⊢
  case aliceSends p next ih =>
    rw [sum_comm, ← p.sum_run_counted H m (Nat.lt_succ_self _), ((next m).hasKraus_aliceSide H a t).map_sum]
    exact sum_congr rfl fun j hj => ih m (by have := mem_range.1 hj; omega) _
  case bobSends ih => exact ih m h ρ
  case finish alice _ => exact alice.sum_run_counted H a h ρ

theorem sum_bobCounted (b : OutB) {t : List Message} {n N : ℕ} (h : n + c.bobQueries t < N) (σ : Op (O.Query × B)) :
    ∑ k ∈ range N, c.bobCounted H (b, k) n t σ = c.bobSide H b t σ := by
  induction c generalizing t n σ <;> rcases t with _ | ⟨m, t⟩ <;>
    simp only [bobCounted, bobSide, bobQueries, sum_const_zero] at h ⊢
  case aliceSends ih => exact ih m h σ
  case bobSends p next ih =>
    rw [sum_comm, ← p.sum_run_counted H m (Nat.lt_succ_self _), ((next m).hasKraus_bobSide H b t).map_sum]
    exact sum_congr rfl fun j hj => ih m (by have := mem_range.1 hj; omega) _
  case finish _ bob => exact bob.sum_run_counted H b h σ

/-- The product of the two parts is a sum of final states of the conversation with counters. So an operation `Ψ` that
gives zero on all of those gives zero on the product. -/
theorem counted_kronecker_eq_zero {R : Type} {Ψ : Op ((O.Query × A) × (O.Query × B)) → Op R} (kraus : HasKraus Ψ)
    (a : OutA × ℕ) (b : OutB × ℕ) {t : List Message} {nA nB : ℕ} {ρ : Op (O.Query × A)} {σ : Op (O.Query × B)}
    (zero : ∀ t', t'.map Prod.fst = t → Ψ ((c.counted nA nB).run H a b t' (ρ ⊗ₖ σ)) = 0) :
    Ψ (c.aliceCounted H a nA t ρ ⊗ₖ c.bobCounted H b nB t σ) = 0 := by
  induction c generalizing t nA nB ρ σ <;> rcases t with _ | ⟨m, t⟩ <;>
    simp only [aliceCounted, bobCounted, zero_kronecker, kraus.map_zero, sum_kronecker_left, sum_kronecker_right,
      kraus.map_sum]
  case aliceSends p next ih =>
    refine sum_eq_zero fun j _ => ih m fun t' ht => ?_
    simpa only [counted, run, (Procedure.hasKraus_run _ _ _).onLeft_kronecker] using zero ((m, j) :: t') (by simp [ht])
  case bobSends p next ih =>
    refine sum_eq_zero fun j _ => ih m fun t' ht => ?_
    simpa only [counted, run, (Procedure.hasKraus_run _ _ _).onRight_kronecker] using zero ((m, j) :: t') (by simp [ht])
  case finish alice bob =>
    simpa only [counted, run, (Procedure.hasKraus_run _ _ _).onLeft_kronecker,
      (Procedure.hasKraus_run _ _ _).onRight_kronecker] using zero [] rfl

/-- No execution makes more queries than the circuits contain. -/
theorem run_counted_eq_zero (a : OutA × ℕ) (b : OutB × ℕ) {t : List (Message × ℕ)} {nA nB : ℕ}
    (h : nA + c.aliceQueries (t.map Prod.fst) < a.2 ∨ nB + c.bobQueries (t.map Prod.fst) < b.2)
    (ρ : Op (O.Query × A)) (σ : Op (O.Query × B)) : (c.counted nA nB).run H a b t (ρ ⊗ₖ σ) = 0 := by
  induction c generalizing t nA nB ρ σ <;> rcases t with _ | ⟨⟨m, j⟩, t⟩ <;>
    simp only [counted, run, aliceQueries, bobQueries, List.map_cons, List.map_nil,
      (Procedure.hasKraus_run _ _ _).onLeft_kronecker, (Procedure.hasKraus_run _ _ _).onRight_kronecker] at h ⊢
  case aliceSends p next ih =>
    by_cases hj : nA + p.queries < j
    · rw [p.run_counted_eq_zero H m hj, run_product, (hasKraus_aliceSide _ H a t).map_zero, zero_kronecker]
    · exact ih m (by omega) _ _
  case bobSends p next ih =>
    by_cases hj : nB + p.queries < j
    · rw [p.run_counted_eq_zero H m hj, run_product, (hasKraus_bobSide _ H b t).map_zero, kronecker_zero]
    · exact ih m (by omega) _ _
  case finish alice bob =>
    obtain h | h := h
    · rw [alice.run_counted_eq_zero H a.1 h, zero_kronecker]
    · rw [bob.run_counted_eq_zero H b.1 h, kronecker_zero]

theorem aliceSide_counted_eq_zero (a : OutA × ℕ) {t : List (Message × ℕ)} {nA nB : ℕ} {ρ : Op (O.Query × A)}
    (pos : ρ.PosSemidef) (zero : c.aliceSide H a.1 (t.map Prod.fst) ρ = 0) : (c.counted nA nB).aliceSide H a t ρ = 0 := by
  induction c generalizing t nA nB ρ <;> rcases t with _ | ⟨⟨m, j⟩, t⟩ <;>
    simp only [counted, aliceSide, List.map_cons, List.map_nil] at zero ⊢
  case aliceSends p next ih =>
    exact ih m ((Procedure.hasKraus_run _ H _).posSemidef pos)
      (p.map_run_counted_eq_zero H m ((next m).hasKraus_aliceSide H a.1 _) pos zero nA j)
  case bobSends ih => exact ih m pos zero
  case finish alice _ => exact alice.map_run_counted_eq_zero H a.1 (Ψ := id) isChannel_id.hasKraus pos zero nA a.2

theorem bobSide_counted_eq_zero (b : OutB × ℕ) {t : List (Message × ℕ)} {nA nB : ℕ} {σ : Op (O.Query × B)}
    (pos : σ.PosSemidef) (zero : c.bobSide H b.1 (t.map Prod.fst) σ = 0) : (c.counted nA nB).bobSide H b t σ = 0 := by
  induction c generalizing t nA nB σ <;> rcases t with _ | ⟨⟨m, j⟩, t⟩ <;>
    simp only [counted, bobSide, List.map_cons, List.map_nil] at zero ⊢
  case aliceSends ih => exact ih m pos zero
  case bobSends p next ih =>
    exact ih m ((Procedure.hasKraus_run _ H _).posSemidef pos)
      (p.map_run_counted_eq_zero H m ((next m).hasKraus_bobSide H b.1 _) pos zero nB j)
  case finish _ bob => exact bob.map_run_counted_eq_zero H b.1 (Ψ := id) isChannel_id.hasKraus pos zero nB b.2

end Conversation

/-! ## Protocols -/

namespace Protocol
variable {OutA OutB : Type} (P : Protocol O OutA OutB)

theorem posSemidef_countedState (H : Ω) (t : List (P.Message × ℕ)) (a : OutA × ℕ) (b : OutB × ℕ) :
    (P.countedState H t a b).PosSemidef := by
  rw [countedState, Conversation.run_product]
  exact (Conversation.posSemidef_aliceSide _ H a t P.startA_isDensity.posSemidef).kronecker
    (Conversation.posSemidef_bobSide _ H b t P.startB_isDensity.posSemidef)

/-- Every execution of positive probability is counted. -/
theorem exists_counted {H : Ω} {t : List P.Message} {a : OutA} {b : OutB} (possible : 0 < P.prob H t a b) :
    ∃ t' nA nB, t'.map Prod.fst = t ∧ 0 < (P.countedState H t' (a, nA) (b, nB)).trace.re := by
  by_contra! none
  refine possible.ne' ?_
  rw [prob, finalState, Conversation.run_product, ← P.conversation.sum_aliceCounted H a (n := 0) (Nat.lt_succ_self _),
    ← P.conversation.sum_bobCounted H b (n := 0) (Nat.lt_succ_self _)]
  simp only [sum_kronecker_left, sum_kronecker_right]
  rw [sum_eq_zero fun nB _ => sum_eq_zero fun nA _ => ?_, trace_zero, Complex.zero_re]
  exact P.conversation.counted_kronecker_eq_zero H isChannel_id.hasKraus (a, nA) (b, nB) fun t' ht =>
    eq_zero_of_re_trace (P.posSemidef_countedState H t' _ _)
      (le_antisymm (none t' nA nB ht) (re_trace_nonneg (P.posSemidef_countedState H t' _ _)))

/-- And only those are counted. -/
theorem prob_pos_of_counted {H : Ω} {t : List (P.Message × ℕ)} {a : OutA × ℕ} {b : OutB × ℕ}
    (possible : 0 < (P.countedState H t a b).trace.re) : 0 < P.prob H (t.map Prod.fst) a.1 b.1 := by
  have nonneg : 0 ≤ P.prob H (t.map Prod.fst) a.1 b.1 := by
    rw [prob_eq]
    exact mul_nonneg (re_trace_nonneg (P.posSemidef_aliceState ..)) (re_trace_nonneg (P.posSemidef_bobState ..))
  refine nonneg.lt_of_ne' fun zero => possible.ne' ?_
  rw [countedState, Conversation.run_product]
  obtain alice | bob := (P.prob_eq_zero_iff ..).1 zero
  · rw [P.conversation.aliceSide_counted_eq_zero H a P.startA_isDensity.posSemidef alice, zero_kronecker, trace_zero,
      Complex.zero_re]
  · rw [P.conversation.bobSide_counted_eq_zero H b P.startB_isDensity.posSemidef bob, kronecker_zero, trace_zero,
      Complex.zero_re]

/-- It is enough to count the queries in the circuits, for every sequence of messages. -/
theorem queriesAtMost_of_circuits {qA qB : ℕ}
    (circuits : ∀ t, P.conversation.aliceQueries t ≤ qA ∧ P.conversation.bobQueries t ≤ qB) : P.QueriesAtMost qA qB := by
  intro H t a b possible
  by_contra many
  have := circuits (t.map Prod.fst)
  rw [countedState, P.conversation.run_counted_eq_zero H a b (by omega)] at possible
  simp at possible

end Protocol

/-- The same with a quantum last message. -/
theorem LastMessage.queriesAtMost_of_circuits {P : Protocol O Unit Unit} {Key : Type} [Fintype Key] (M : LastMessage P Key)
    {qA qB : ℕ}
    (circuits : ∀ t, P.conversation.aliceQueries t ≤ qA ∧ P.conversation.bobQueries t + (M.bobKey t).queries ≤ qB) :
    M.QueriesAtMost qA qB := by
  intro H t a b k sent bobHasKey possible
  by_contra many
  have := circuits (t.map Prod.fst)
  refine possible.ne' ?_
  by_cases late : b.2 + (M.bobKey (t.map Prod.fst)).queries < k.2
  · have zero : ((M.bobKey (t.map Prod.fst)).counted b.2).run H k = fun _ => 0 :=
      funext (Procedure.run_counted_eq_zero _ H k.1 late)
    simp [bobHasKey, zero, onRight, trace]
  · simp only [bobHasKey, sent, Protocol.countedState]
    rw [P.conversation.run_counted_eq_zero H a b (by omega), (M.send_isChannel _).hasKraus.onRight.map_zero,
      (Procedure.hasKraus_run _ _ _).onRight.onRight.map_zero, trace_zero, Complex.zero_re]

end AaronsonAmbainis
