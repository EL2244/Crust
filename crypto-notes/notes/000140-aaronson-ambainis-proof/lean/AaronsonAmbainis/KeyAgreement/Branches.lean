import AaronsonAmbainis.Basics.QuantumQueries
import AaronsonAmbainis.KeyAgreement.Counting

/-!
# A party's state has low degree in the oracle

The state of a party is a sum of pure states, one branch for each sequence of outcomes of its private measurements. After `q`
queries every branch has degree at most `q`. If the queries are classical, the outcomes include the positions that were
queried, and every branch depends on at most `q` positions. The branches with too many queries never meet a branch of the
other party, so they can be left out.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder

variable {Ω : ProductSpace} {O : QuantumAccess Ω} {R R' W J : Type} {q q' : ℕ} {classically : Prop}

/-! ## Vectors and operators that depend on the oracle -/

/-- The vector or operator `f` depends on the oracle as the result of `q` queries does. The queries are classical if
`classically` holds. -/
structure UsesQueries {V : Type} [AddCommMonoid V] (q : ℕ) (classically : Prop) (f : Ω → V) : Prop where
  degree : DegreeAtMost q f
  junta : classically → ∃ S : Finset Ω.Coord, S.card ≤ q ∧ DependsOn f S

namespace UsesQueries
variable {U V : Type} [AddCommMonoid U] [AddCommMonoid V] {f : Ω → V}

theorem of_junta (S : Finset Ω.Coord) (h : DependsOn f S) : UsesQueries S.card classically f :=
  ⟨.reads S le_rfl h, fun _ => ⟨S, le_rfl, h⟩⟩

theorem const (v : V) : UsesQueries 0 classically fun _ : Ω => v := of_junta ∅ fun _ _ _ => rfl

theorem mono (h : UsesQueries q classically f) (le : q ≤ q') : UsesQueries q' classically f :=
  ⟨h.degree.mono le, fun hc => (h.junta hc).imp fun _ hS => ⟨hS.1.trans le, hS.2⟩⟩

theorem map (h : UsesQueries q classically f) (φ : V → U) (additive : ∀ v v', φ (v + v') = φ v + φ v') :
    UsesQueries q classically fun H => φ (f H) :=
  ⟨h.degree.map φ additive, fun hc => (h.junta hc).imp fun _ hS => ⟨hS.1, fun _ _ agree => congrArg φ (hS.2 agree)⟩⟩

theorem mulVec [Fintype R] {ψ : Ω → Ket R} {K : Ω → Matrix R' R ℂ} (hψ : UsesQueries q classically ψ)
    (hK : UsesQueries q' classically K) : UsesQueries (q + q') classically fun H => K H *ᵥ ψ H := by
  refine ⟨hψ.degree.map₂ hK.degree (fun ψ K => K *ᵥ ψ) (fun _ _ _ => mulVec_add ..) fun _ _ _ => add_mulVec .., fun hc => ?_⟩
  obtain ⟨S, small, hS⟩ := hψ.junta hc
  obtain ⟨T, small', hT⟩ := hK.junta hc
  exact ⟨S ∪ T, (S.card_union_le T).trans (by omega), fun _ _ agree =>
    congrArg₂ (· *ᵥ ·) (hT.mono (by simp) agree) (hS.mono (by simp) agree)⟩

variable (O W) [Fintype W] [DecidableEq W]

theorem query (quantum : ¬classically) : UsesQueries 1 classically fun H => O.oracle H ⊗ₖ (1 : Op W) :=
  ⟨O.degree_oracle.kronecker (.const (d := 0) 1), fun hc => absurd hc quantum⟩

/-- Once the position `i` has been measured, the query looks only at `H i`. -/
theorem classicalQuery (i : Ω.Coord) :
    UsesQueries 1 classically fun H => O.oracle H ⊗ₖ (1 : Op W) * proj fun r : O.Query × W => r.1.1 = i := by
  refine of_junta {i} fun x z agree => ?_
  ext ⟨⟨j, _⟩, _⟩ ⟨⟨j', _⟩, _⟩
  simp only [proj, mul_diagonal, kroneckerMap_apply, QuantumAccess.oracle, controlled_apply]
  split_ifs with same measured
  · rw [agree j (by simp [same, measured])]
  all_goals simp

end UsesQueries

/-! ## Sums of branches -/

/-- `ρ` is a sum of finitely many pure states, each of which uses `q` queries. -/
def HasBranches (q : ℕ) (classically : Prop) (ρ : Ω → Op R) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (ψ : E → Ω → Ket R),
    (∀ e, UsesQueries q classically (ψ e)) ∧ ∀ H, ρ H = ∑ e, ketbra (ψ e H) (ψ e H)

theorem sum_ketbra_eq_zero_iff [Fintype R] [Fintype J] {ψ : J → Ket R} :
    ∑ e, ketbra (ψ e) (ψ e) = 0 ↔ ∀ e, ψ e = 0 := by
  refine ⟨fun h e => normSq_eq_zero.1 ?_, fun h => Finset.sum_eq_zero fun e _ => by ext; simp [h e, ketbra_apply]⟩
  have total : ∑ e, normSq (ψ e) = 0 := by
    simpa only [trace_sum, trace_ketbra_self, Complex.re_sum, Complex.ofReal_re, trace_zero, Complex.zero_re] using
      congrArg (·.trace.re) h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => normSq_nonneg _).1 total e (Finset.mem_univ e)

theorem conjugate_sum_ketbra [Fintype R] [Fintype J] (K : Matrix R' R ℂ) (ψ : J → Ket R) :
    conjugate K (∑ e, ketbra (ψ e) (ψ e)) = ∑ e, ketbra (K *ᵥ ψ e) (K *ᵥ ψ e) := by
  simp only [conjugate, Matrix.mul_sum, Matrix.sum_mul, conj_ketbra]

namespace HasBranches
variable {ρ : Ω → Op R}

theorem zero : HasBranches q classically fun _ : Ω => (0 : Op R) := ⟨Fin 0, inferInstance, 0, (·.elim0), by simp⟩

theorem const [Fintype R] [DecidableEq R] {ρ : Op R} (h : ρ.PosSemidef) : HasBranches 0 classically fun _ : Ω => ρ := by
  obtain ⟨ψ, eq⟩ := exists_eq_sum_ketbra h
  exact ⟨R, inferInstance, fun e _ => ψ e, fun _ => .const _, fun _ => eq⟩

theorem mono (h : HasBranches q classically ρ) (le : q ≤ q') : HasBranches q' classically ρ := by
  obtain ⟨E, _, ψ, branch, eq⟩ := h
  exact ⟨E, inferInstance, ψ, fun e => (branch e).mono le, eq⟩

theorem sum [Fintype J] {ρ : J → Ω → Op R} (h : ∀ j, HasBranches q classically (ρ j)) :
    HasBranches q classically fun H => ∑ j, ρ j H := by
  choose E _ ψ branch eq using h
  exact ⟨Σ j, E j, inferInstance, fun e => ψ e.1 e.2, fun e => branch _ _, fun H => by simp only [eq, Fintype.sum_sigma]⟩

/-- The terms with at most `q` queries. -/
theorem sum_filter {ρ : ℕ → Ω → Op R} (h : ∀ n, HasBranches n classically (ρ n)) (s : Finset ℕ) :
    HasBranches q classically fun H => ∑ n ∈ s with n ≤ q, ρ n H := by
  simp only [← Finset.sum_coe_sort (s.filter (· ≤ q))]
  exact sum fun n => (h n).mono (Finset.mem_filter.1 n.2).2

theorem finsetSum (s : Finset J) {ρ : J → Ω → Op R} (h : ∀ j, HasBranches q classically (ρ j)) :
    HasBranches q classically fun H => ∑ j ∈ s, ρ j H := by
  simp only [← Finset.sum_coe_sort s]
  exact sum fun j => h j

theorem posSemidef [Fintype R] (h : HasBranches q classically ρ) (H : Ω) : (ρ H).PosSemidef := by
  obtain ⟨E, _, ψ, -, eq⟩ := h
  exact eq H ▸ posSemidef_sum _ fun e _ => posSemidef_ketbra _

/-- An operator acts branch by branch. -/
theorem conjugate [Fintype R] (h : HasBranches q classically ρ) {K : Ω → Matrix R' R ℂ}
    (hK : UsesQueries q' classically K) : HasBranches (q + q') classically fun H => conjugate (K H) (ρ H) := by
  obtain ⟨E, _, ψ, branch, eq⟩ := h
  exact ⟨E, inferInstance, _, fun e => (branch e).mulVec hK, fun H => by simp only [eq, conjugate_sum_ketbra]⟩

/-- An operation that does not use the oracle is free. -/
theorem map [Fintype R] (h : HasBranches q classically ρ) {Φ : Op R → Op R'} (kraus : HasKraus Φ) :
    HasBranches q classically fun H => Φ (ρ H) := by
  obtain ⟨_, _, K, eq⟩ := kraus
  simp only [eq]
  exact sum fun e => h.conjugate (.const (K e))

/-- The counter of a procedure bounds the queries of the branches, also if the procedure acts on only a part of the state. -/
theorem run_onRight {Out : Type} [Fintype R] [Fintype W] [DecidableEq W] {ρ : Ω → Op (R × (O.Query × W))}
    (h : HasBranches q classically ρ) (p : Procedure O W Out) (hp : classically → p.QueriesAreClassical) (o : Out × ℕ) :
    HasBranches o.2 classically fun H => onRight ((p.counted q).run H o) (ρ H) := by
  classical
  have step {q q'} {ρ : Ω → Op (R × (O.Query × W))} {K : Ω → Op (O.Query × W)} (h : HasBranches q classically ρ)
      (hK : UsesQueries q' classically K) :
      HasBranches (q + q') classically fun H => onRight (fun σ => K H * σ * (K H)ᴴ) (ρ H) := by
    simp only [onRight_conj]
    exact h.conjugate (hK.map ((1 : Op R) ⊗ₖ ·) (kronecker_add _))
  change HasBranches _ _ fun H => onRight (fun σ => (p.counted q).run H o σ) (ρ H)
  induction p generalizing q ρ <;> simp only [Procedure.counted, Procedure.run, onRight_sum]
  case result o' =>
    split_ifs with same
    exacts [same ▸ h, zero]
  case operate K _ next ih => exact sum fun e => ih e (step h (.const (K e))) (hp · e)
  case query next ih => exact ih (step h (.query O W hp)) fun hc => (hp hc).elim
  case classicalQuery next ih => exact sum fun i => ih i (step h (.classicalQuery O W i)) (hp · i)

theorem run {Out : Type} [Fintype W] [DecidableEq W] {ρ : Ω → Op (O.Query × W)} (h : HasBranches q classically ρ)
    (p : Procedure O W Out) (hp : classically → p.QueriesAreClassical) (o : Out × ℕ) :
    HasBranches o.2 classically fun H => (p.counted q).run H o (ρ H) :=
  ((h.map (hasKraus_submatrix (Prod.snd (α := Unit)))).run_onRight p hp o).map (hasKraus_branch ())

variable {A B Message OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem aliceCounted {ρ : Ω → Op (O.Query × A)} (h : HasBranches q classically ρ)
    (c : Conversation O A B Message OutA OutB) (hc : classically → c.AliceQueriesClassically) (a : OutA × ℕ)
    (t : List Message) : HasBranches a.2 classically fun H => c.aliceCounted H a q t (ρ H) := by
  induction c generalizing q ρ t <;> rcases t with _ | ⟨m, t⟩ <;> simp only [Conversation.aliceCounted, zero]
  case aliceSends p _ ih =>
    exact finsetSum _ fun j => ih m (h.run p (fun c => (hc c).1) (m, j)) (fun c => (hc c).2 m) t
  case bobSends ih => exact ih m h (hc · m) t
  case finish alice _ => exact h.run alice hc a

theorem bobCounted {σ : Ω → Op (O.Query × B)} (h : HasBranches q False σ) (c : Conversation O A B Message OutA OutB)
    (b : OutB × ℕ) (t : List Message) : HasBranches b.2 False fun H => c.bobCounted H b q t (σ H) := by
  induction c generalizing q σ t <;> rcases t with _ | ⟨m, t⟩ <;> simp only [Conversation.bobCounted, zero]
  case aliceSends ih => exact ih m h t
  case bobSends p _ ih => exact finsetSum _ fun j => ih m (h.run p False.elim (m, j)) t
  case finish _ bob => exact h.run bob False.elim b

/-- The branches together form a single vector of degree at most `q`, which vanishes where the state does. -/
theorem exists_purification [Fintype R] (h : HasBranches q classically ρ) :
    ∃ a : Ω → ℕ → Ket R, DegreeAtMost q a ∧ ∀ H, a H = 0 ↔ ρ H = 0 := by
  obtain ⟨E, _, ψ, branch, eq⟩ := h
  let number := Fintype.equivFin E
  refine ⟨fun H n => if hn : n < Fintype.card E then ψ (number.symm ⟨n, hn⟩) H else 0, .family fun n => ?_, fun H => ?_⟩
  · by_cases hn : n < Fintype.card E <;> simp [hn, (branch _).degree, DegreeIn.const]
  · rw [eq, sum_ketbra_eq_zero_iff]
    exact ⟨fun h e => by simpa using congrFun h (number e), fun h => funext fun n => by simp [h]⟩

/-- After `q` classical queries, the answers at `q` positions certify that the state is not zero. -/
theorem exists_certificate [Fintype R] (h : HasBranches q classically ρ) (hc : classically) (H : Ω) (nonzero : ρ H ≠ 0) :
    ∃ S : Finset Ω.Coord, S.card ≤ q ∧ ∀ H' : Ω, (∀ i ∈ S, H' i = H i) → ρ H' ≠ 0 := by
  obtain ⟨E, _, ψ, branch, eq⟩ := h
  simp only [eq, ne_eq, sum_ketbra_eq_zero_iff, not_forall] at nonzero ⊢
  obtain ⟨e, he⟩ := nonzero
  obtain ⟨S, small, depends⟩ := (branch e).junta hc
  exact ⟨S, small, fun H' agree => ⟨e, depends agree ▸ he⟩⟩

end HasBranches

/-! ## The final states -/

variable {qA qB : ℕ}

/-- Given the transcript, an execution is impossible exactly if one of two states vanishes. They use `qA` and `qB`
queries. -/
theorem Protocol.QueriesAtMost.exists_branches {OutA OutB : Type} {P : Protocol O OutA OutB} (h : P.QueriesAtMost qA qB)
    (t : List P.Message) :
    ∃ (ρ : OutA → Ω → Op (O.Query × P.WorkA)) (σ : OutB → Ω → Op (O.Query × P.WorkB)),
      (∀ a, HasBranches qA P.conversation.AliceQueriesClassically (ρ a)) ∧ (∀ b, HasBranches qB False (σ b)) ∧
      ∀ H a b, P.prob H t a b = 0 ↔ ρ a H = 0 ∨ σ b H = 0 := by
  have alice (a) := HasBranches.sum_filter (q := qA)
    (fun n => (HasBranches.const P.startA_isDensity.posSemidef).aliceCounted P.conversation id (a, n) t)
    (.range (0 + P.conversation.aliceQueries t + 1))
  have bob (b) := HasBranches.sum_filter (q := qB)
    (fun n => (HasBranches.const P.startB_isDensity.posSemidef).bobCounted P.conversation (b, n) t)
    (.range (0 + P.conversation.bobQueries t + 1))
  refine ⟨_, _, alice, bob, fun H a b => ?_⟩
  rw [prob, finalState, Conversation.run_product, ← P.conversation.sum_aliceCounted H a (n := 0) (Nat.lt_succ_self _),
    ← P.conversation.sum_bobCounted H b (n := 0) (Nat.lt_succ_self _),
    sum_kronecker_sum_filter (qA := qA) (qB := qB) _ _ fun n m many => ?_, trace_kronecker,
    ← ofReal_re_trace ((alice a).posSemidef H), Complex.re_ofReal_mul, mul_eq_zero]
  · exact or_congr ⟨eq_zero_of_re_trace ((alice a).posSemidef H), fun h => by rw [h]; simp⟩
      ⟨eq_zero_of_re_trace ((bob b).posSemidef H), fun h => by rw [h]; simp⟩
  · exact P.conversation.counted_kronecker_eq_zero H isChannel_id.hasKraus (a, n) (b, m) fun t' _ =>
      eq_zero_of_re_trace (P.posSemidef_countedState H t' _ _)
        (le_antisymm (not_lt.1 fun possible => many (h H t' _ _ possible))
          (re_trace_nonneg (P.posSemidef_countedState H t' _ _)))

/-- Given the transcript and Bob's key, Alice's register and the last message are a product of states that use `qA` and
`qB` queries. Those that Bob makes after he has sent the message are included. -/
theorem LastMessage.QueriesAtMost.exists_branches {P : Protocol O Unit Unit} {Key : Type} [Fintype Key]
    {M : LastMessage P Key} (h : M.QueriesAtMost qA qB) (t : List P.Message) :
    ∃ (ρ : Ω → Op (O.Query × P.WorkA)) (σ : Key → Ω → Op M.Register),
      HasBranches qA False ρ ∧ (∀ k, HasBranches qB False (σ k)) ∧
      ∀ H k, P.aliceState t () H ⊗ₖ M.message t k H = ρ H ⊗ₖ σ k H := by
  have send := (M.send_isChannel t).hasKraus
  have discard : HasKraus (traceRight : Op (M.Register × (O.Query × P.WorkB)) → Op M.Register) :=
    isChannel_traceRight.hasKraus
  have key (H j k) := (((M.bobKey t).counted j).hasKraus_run H k).onRight (R := M.Register)
  -- Alice makes `n` queries, and Bob makes `j` before he sends the message and `m` in all.
  let ρ (n : ℕ) (H : Ω) := P.conversation.aliceCounted H ((), n) 0 t P.startA
  let σ (j : ℕ) (H : Ω) := P.conversation.bobCounted H ((), j) 0 t P.startB
  let τ (k : Key) (m : ℕ) (H : Ω) : Op M.Register := ∑ j ∈ .range (0 + P.conversation.bobQueries t + 1),
    traceRight (onRight (((M.bobKey t).counted j).run H (k, m)) (M.send t (σ j H)))
  have branches_ρ (n) : HasBranches n False (ρ n) :=
    (HasBranches.const P.startA_isDensity.posSemidef).aliceCounted P.conversation False.elim ((), n) t
  have branches_σ (j) : HasBranches j False (σ j) :=
    (HasBranches.const P.startB_isDensity.posSemidef).bobCounted P.conversation ((), j) t
  have branches_τ (k m) : HasBranches m False (τ k m) := .finsetSum _ fun j =>
    (((branches_σ j).map send).run_onRight (M.bobKey t) False.elim (k, m)).map discard
  refine ⟨_, _, .sum_filter branches_ρ (.range (0 + P.conversation.aliceQueries t + 1)),
    fun k => .sum_filter (branches_τ k) (.range (P.conversation.bobQueries t + (M.bobKey t).queries + 1)), fun H k => ?_⟩
  have alice : P.aliceState t () H = ∑ n ∈ .range (0 + P.conversation.aliceQueries t + 1), ρ n H :=
    (P.conversation.sum_aliceCounted H () (Nat.lt_succ_self _) _).symm
  have bob : P.bobState t () H = ∑ j ∈ .range (0 + P.conversation.bobQueries t + 1), σ j H :=
    (P.conversation.sum_bobCounted H () (Nat.lt_succ_self _) _).symm
  have message : M.message t k H = ∑ m ∈ .range (P.conversation.bobQueries t + (M.bobKey t).queries + 1), τ k m H := by
    rw [Finset.sum_comm, LastMessage.message, bob, send.map_sum, ((M.bobKey t).hasKraus_run H k).onRight.map_sum,
      discard.map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have counter : (M.bobKey t).run H k = fun ρ => ∑ m ∈ .range (P.conversation.bobQueries t + (M.bobKey t).queries + 1),
        ((M.bobKey t).counted j).run H (k, m) ρ :=
      funext fun ρ => ((M.bobKey t).sum_run_counted H k (by have := Finset.mem_range.1 hj; omega) ρ).symm
    rw [counter, onRight_sum, discard.map_sum]
  rw [alice, message]
  refine sum_kronecker_sum_filter (ρ := (ρ · H)) (σ := (τ k · H)) _ _ fun n m many => ?_
  refine (sum_kronecker_right ..).trans (Finset.sum_eq_zero fun j _ => ?_)
  have kraus := (key H j (k, m)).onRight.comp (send.onRight (R := O.Query × P.WorkA))
  have zero := P.conversation.counted_kronecker_eq_zero H kraus ((), n) ((), j) (t := t) (nA := 0) (nB := 0)
    (ρ := P.startA) (σ := P.startB) fun t' ht => by
      subst ht
      have positive := kraus.posSemidef (P.posSemidef_countedState H t' ((), n) ((), j))
      exact eq_zero_of_re_trace positive
        (le_antisymm (not_lt.1 fun possible => many (h H t' ((), n) ((), j) (k, m) possible)) (re_trace_nonneg positive))
  rw [send.onRight_kronecker, (key H j (k, m)).onRight_kronecker] at zero
  rw [← discard.onRight_kronecker, zero, discard.onRight.map_zero]

end AaronsonAmbainis
