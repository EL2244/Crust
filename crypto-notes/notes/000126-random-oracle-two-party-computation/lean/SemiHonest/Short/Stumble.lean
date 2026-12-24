import SemiHonest.Short.Real

/-!
# Nobody stumbles on a deferred point

A group of points that neither party has touched so far will probably never be touched (Lemma 9.12). The group came out of
Eve's search, and the parties do not see her work. So each query that they make in the rest of the execution is, from her point
of view, a point fixed in advance, and such a point is unlikely to be the first that they touch in one of her groups.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Cryptography Finset

variable {Z V I S M α β : Type}

/-! ## A random family of sets that avoids each fixed point avoids an algorithm -/

section Avoids
variable [Fintype Z] [Finite V] [Nonempty V] {F : (Z → V) → Law α} {family : α → Finset Z → Prop} {η : ℝ}

/-- An outcome of `F H` determines a family of sets. Whatever is known of the oracle, each point is unlikely to lie in a set
about which nothing is known. -/
def Avoids (F : (Z → V) → Law α) (family : α → Finset Z → Prop) (η : ℝ) : Prop :=
  ∀ (D : Table Z V) z, (D.law.ex fun H => (F H).pr fun τ => ∃ K, family τ K ∧ (∀ z ∈ K, D z = none) ∧ z ∈ K) ≤ η

theorem Avoids.algorithm (h : Avoids F family η) (nonneg : 0 ≤ η) (T : QueryAlg Z V β) (D : Table Z V) (n : ℕ)
    (few : ∀ H, D.Agrees H → #((T.asked H).toFinset \ D.dom) ≤ n) :
    (D.law.ex fun H => (F H).pr fun τ => ∃ K, family τ K ∧ (∀ z ∈ K, D z = none) ∧ ∃ z ∈ K, z ∈ T.asked H) ≤ n * η := by
  induction T generalizing D n with
  | ret => simp; positivity
  | ask z next ih =>
    cases known : D z with
    | some v =>
      refine le_trans (Law.ex_mono_support _ fun H hH => Law.pr_mono _ ?_) (ih v D n fun H hH => ?_)
      · rintro τ ⟨K, mem, unknown, z', hz', asked⟩
        rw [QueryAlg.asked_ask, Table.mem_support_law.1 hH z v known] at asked
        exact ⟨K, mem, unknown, z', hz', by have := unknown z' hz'; grind⟩
      · exact (card_le_card fun z' => by simp [hH z v known]; tauto).trans (few H hH)
    | none =>
      have fewer (H) (hH : D.Agrees H) : #(((next (H z)).asked H).toFinset \ (D.set z (H z)).dom) < n := by
        refine lt_of_lt_of_le (card_lt_card ⟨fun z' => by simp; tauto, fun sub => ?_⟩) (few H hH)
        simpa using @sub z (by simp [Table.notMem_dom.2 known])
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 :=
        let ⟨H, hH⟩ := D.law.support_nonempty; ⟨n - 1, by have := fewer H (Table.mem_support_law.1 hH); omega⟩
      let later (v H) := (F H).pr fun τ =>
        ∃ K, family τ K ∧ (∀ z' ∈ K, D.set z v z' = none) ∧ ∃ z' ∈ K, z' ∈ (next v).asked H
      have rest : (D.law.ex fun H => later (H z) H) ≤ n * η := by
        rw [Table.ex_law_set known]
        refine Law.ex_le_const _ fun v => ih v _ n fun H hH => ?_
        obtain ⟨agrees, rfl⟩ := (Table.agrees_set known).1 hH
        exact Nat.le_of_lt_succ (fewer H agrees)
      grw [Nat.cast_succ, add_one_mul, add_comm, ← rest, ← h D z, ← Law.ex_add]
      refine Law.ex_mono _ fun H => Law.pr_le_add _ ?_
      rintro τ ⟨K, mem, unknown, z', hz', asked⟩
      by_cases first : z ∈ K
      · exact .inl ⟨K, mem, unknown, first⟩
      · have ne {y} (hy : y ∈ K) : y ≠ z := ne_of_mem_of_not_mem hy first
        exact .inr ⟨K, mem, fun y hy => by simp [Table.set, ne hy, unknown y hy], z', hz', List.mem_of_ne_of_mem (ne hz') asked⟩

/-- The same holds from the middle of a computation, which has so far asked the queries `before H`. -/
theorem Avoids.after (h : Avoids F family η) (nonneg : 0 ≤ η) (σ : Table Z V) {before : (Z → V) → Finset Z}
    {E : (Z → V) → Prop} [DecidablePred E] (hD : Local before before) (hE : Local before E) {T : QueryAlg Z V β} {n : ℕ}
    (few : ∀ H, #(T.asked H).toFinset ≤ n) :
    (σ.law.ex fun H => if E H then (F H).pr fun τ =>
      ∃ K, family τ K ∧ (∀ z ∈ K, σ z = none ∧ z ∉ before H) ∧ ∃ z ∈ K, z ∈ T.asked H else 0) ≤
      σ.law.ex fun H => if E H then n * η else 0 := by
  refine (σ.ex_resample hD _).ge.trans (Law.ex_mono _ fun H => ?_)
  have same (G) : ∀ z ∈ before H, (before H).piecewise H G z = H z := fun z => piecewise_eq_of_mem _ _ _
  simp only [fun G => hD H _ (same G), fun G => hE H _ (same G)]
  split_ifs
  · let D : Table Z V := (before H).piecewise (some ∘ H) σ
    have law : D.law = σ.law.map ((before H).piecewise H ·) := by
      refine Eq.trans (congrArg Law.pi (funext fun z => ?_)) (Law.pi_map σ.answer fun z v => if z ∈ before H then H z else v)
      by_cases hz : z ∈ before H <;> simp [Table.answer, D, hz]
    refine le_trans ?_ (h.algorithm nonneg T D n fun H _ => (card_le_card sdiff_subset).trans (few H))
    rw [law, Law.ex_map]
    exact Law.ex_mono _ fun G => Law.pr_mono _ fun τ ⟨K, mem, unknown, hit⟩ =>
      ⟨K, mem, fun z hz => by simp [D, unknown z hz], hit⟩
  · simp

end Avoids

/-! ## The two parties together are one algorithm -/

namespace Setting
variable (P : Setting Z I S M) (i : Bool) (a b : I × S)

/-- The queries of both parties in the first `n` rounds. -/
def bothAsk (n : ℕ) (H : Z → Bool) : Finset Z :=
  P.queries i a (P.history i a b H n) H ∪ P.queries (!i) b (P.history i a b H n) H

theorem bothAsk_swap : P.bothAsk (!i) b a = P.bothAsk i a b := by
  funext n H; simp [bothAsk, P.history_swap, union_comm]

theorem bothAsk_mono {m n : ℕ} (le : m ≤ n) (H : Z → Bool) : P.bothAsk i a b m H ⊆ P.bothAsk i a b n H :=
  monotone_nat_of_le_succ (f := (P.bothAsk i a b · H))
    (fun _ => union_subset_union (P.queries_subset_append _ _ _ _ _) (P.queries_subset_append _ _ _ _ _)) le

theorem exists_algorithm (n : ℕ) : ∃ T : QueryAlg Z Bool (List M),
    ∀ H, T.run H = P.history i a b H n ∧ ∀ z, z ∈ T.asked H ↔ z ∈ P.bothAsk i a b n H := by
  induction n with
  | zero => exact ⟨.ret [], by simp [bothAsk, Conversation.history]⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T.bind fun h => (P.next (if speaker n = i then a else b) h).map (h ++ [·]), fun H => ⟨?_, fun z => ?_⟩⟩
    · simp [(hT H).1, Conversation.history]
    · simp only [QueryAlg.asked_bind, QueryAlg.asked_map, List.mem_append, hT H, bothAsk, mem_union, Conversation.history,
        P.mem_queries_snoc, P.length_history]
      cases i <;> cases speaker n <;> simp <;> tauto

end Setting

/-! ## The risk of stumbling -/

/-- The queries `before` do not touch the group of some point, and the queries `after` do. -/
def Notes.Stumbles (τ : Notes Z) (before after : Finset Z) : Prop :=
  ∃ z, τ.group z ≠ none ∧ (∀ z' ∈ τ.reach z, z' ∉ before) ∧ ∃ z' ∈ τ.reach z, z' ∈ after

variable [Fintype Z] [Fintype I] [Nonempty I] {P : Setting Z I S M} {k : ℕ} {γ : ℝ}

namespace State
variable (st : State P) (N : ℕ)

/-- The real probability of this state and that, by round `N`, the parties stumble on a group that they have not yet
touched. -/
def risk (i : Bool := false) : ℝ := st.real i fun a b H =>
  if st.notes.Stumbles (P.bothAsk i a b st.history.length H) (P.bothAsk i a b N H) then 1 else 0

theorem risk_eq (i : Bool) : st.risk N i = st.risk N := by
  cases i
  · rfl
  · exact (st.real_swap false _).trans (by simp only [risk, ← P.bothAsk_swap false]; rfl)

variable [Fintype S] [Fintype M] {st}

/-- The groups of one phase add little to the risk. -/
theorem Sound.risk_advance (sound : st.Sound) (few : P.QueriesAtMost k) (suit : P.params.Suit k (Fintype.card I) γ) :
    (∑ m, (st.phase m).lazily.ex fun τ => (st.advance m τ).risk N) ≤
      st.risk N + st.real false fun _ _ _ => (2 * k : ℕ) * (k * P.params.q / P.params.p) := by
  have nonneg : 0 ≤ k * P.params.q / P.params.p := by have := suit.q_pos; have := this.trans_le suit.q_le; positivity
  have split (φ) : st.real false φ = ∑ m, (st.read m).real false φ := (st.sum_real_read false fun _ => φ).symm
  rw [risk, split, split, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  simp only [risk]
  rw [ex_real_advance]
  simp only [real, ← Law.ex_add]
  refine Law.ex_mono _ fun a => Law.ex_mono _ fun b => ?_
  have avoids : Avoids (st.phase m).against (fun τ K => ∃ z, τ.group z ≠ st.notes.group z ∧ τ.reach z = K)
      (k * P.params.q / P.params.p) := fun D z₀ => by
    refine le_trans (Law.ex_mono _ fun H => Law.pr_mono _ ?_) ((sound.ready few suit m).pr_group_le D z₀)
    rintro τ ⟨K, ⟨z, new, rfl⟩, unknown, mem⟩
    exact ⟨z, new, mem, unknown⟩
  obtain ⟨past, hpast⟩ := P.exists_algorithm false a b (st.read m).history.length
  obtain ⟨whole, hwhole⟩ := P.exists_algorithm false a b N
  have new := avoids.after nonneg st.notes.table (before := P.bothAsk false a b (st.read m).history.length) (T := whole)
    (E := fun H => P.history false a b H (st.read m).history.length = (st.read m).history) (n := 2 * k)
    (fun H H' e => by
      ext z; rw [← (hpast H).2, ← (hpast H').2, QueryAlg.asked_congr fun z hz => e z (((hpast H).2 z).1 hz)])
    (fun H H' e => by
      simp only [← (hpast _).1, QueryAlg.run_congr fun z hz => e z (((hpast H).2 z).1 hz)])
    fun H => by
      refine (card_le_card fun z hz => ((hwhole H).2 z).1 (by simpa using hz)).trans ?_
      grw [Setting.bothAsk, card_union_le, few _ a _ H, few _ b _ H, two_mul]
  rw [Law.ex_add]
  refine le_trans ?_ (add_le_add le_rfl new)
  refine le_trans (Law.ex_mono _ fun H => ?_) (Law.ex_add ..).le
  split_ifs with _ old
  · exact (Law.ex_le_const _ fun _ => by split_ifs <;> norm_num).trans (le_add_of_nonneg_right (Law.pr_nonneg _ _))
  · rw [zero_add, ← Law.pr_eq]
    refine Law.pr_mono_support _ fun τ hτ ⟨z, deferred, untouched, z', hz', hit⟩ => ?_
    have fresh : τ.group z ≠ st.notes.group z := fun e => by
      have same : τ.reach z = st.notes.reach z := by simp only [Notes.reach, e]
      exact old ⟨z, e ▸ deferred, fun y hy asked => untouched y (same ▸ hy : y ∈ τ.reach z)
        (P.bothAsk_mono _ _ _ (by simp [State.advance]) H asked), z', same ▸ (hz' : z' ∈ τ.reach z), hit⟩
    exact ⟨_, ⟨z, fresh, rfl⟩, fun y hy => ⟨(st.phase m).table_eq_none_of_new_group hτ fresh hy, untouched y hy⟩,
      z', hz', ((hwhole H).2 z').2 hit⟩
  · simp

end State

/-- **Lemma 9.12.** After `n` rounds, the probability that the parties will stumble is at most `2nk²q / p`. -/
theorem Setting.risk_le [Fintype S] [Fintype M] (few : P.QueriesAtMost k) (suit : P.params.Suit k (Fintype.card I) γ)
    (N n : ℕ) : (P.ν n fun t => (P.state t).risk N) ≤ n * (2 * k * (k * P.params.q / P.params.p)) := by
  induction n with
  | zero => simp [ν, State.risk, State.real, Notes.Stumbles, state, initial]
  | succ n ih =>
    rw [P.ν_succ_state (·.risk N)]
    refine (P.ν_mono fun t _ => (P.sound_state t suit.q_pos.le).risk_advance N few suit).trans ?_
    rw [ν_add, P.ex_real n fun _ _ _ _ => (2 * k : ℕ) * _]
    simp only [Law.ex_const]
    push_cast
    linarith

end SemiHonest.Short
