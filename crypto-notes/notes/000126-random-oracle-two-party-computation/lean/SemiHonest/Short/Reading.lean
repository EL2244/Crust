import SemiHonest.Short.Stumble

/-!
# The sender's new queries cause little interference

In its turn the sender asks new queries, and so may come to interfere with the receiver. No free point is heavy for the
receiver, so this hardly ever happens at a free point. If the sender comes to cover a deferred point, then against half of the
receiver's candidates it has stumbled on a group that neither party had touched. That is an event of the real execution, and we
know it to be rare. (This is the part of Lemmas 9.15 and 9.17 that concerns extensions.)
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S M : Type} [Fintype Z] [Fintype I] [Fintype S] {k L : ℕ} {γ : ℝ}

/-- The sender's queries grow from `d` to `d'`, against a receiver for whom no point is heavy. -/
theorem Side.Light.mass_interfere_le {B : Side Z I S} {c : Params} {τ : Notes Z} (light : B.Light c τ) (suit : c.Suit k L γ)
    (d : Finset Z) {d' : Finset Z} (few : #d' ≤ k) :
    B.mass τ.table (τ.Interfere d' ·.2.dom) ≤ B.mass τ.table (τ.Interfere d ·.2.dom) + k * c.q * B.total τ.table +
      2 * B.mass τ.table fun v => d' ∩ v.2.dom ⊆ τ.table.dom ∧ τ.Stumbles (d ∪ v.2.dom) d' := by
  have k_pos : (1 : ℝ) ≤ k := by exact_mod_cast suit.one_le
  have q_pos := suit.q_pos
  have r_eq : k * c.r = 1 / 4 := by rw [suit.r_eq]; field_simp
  have q_le : c.q ≤ c.r := by
    have : (k : ℝ) ^ 1 * c.q ≤ k ^ 4 * c.β := by gcongr <;> first | omega | linarith [suit.q_le, suit.p_le]
    exact le_of_mul_le_mul_left (by linarith [suit.β_small, suit.γ_le] : k * c.q ≤ k * c.r) (by linarith)
  have union (s : Finset Z) (sub : s ⊆ d') {x : ℝ} (nonneg : 0 ≤ x)
      (h : ∀ z ∈ s, B.mass τ.table (τ.Covers ·.2.dom z) ≤ x * B.total τ.table) :
      (B.mass τ.table fun v => ∃ z ∈ s, τ.Covers v.2.dom z) ≤ k * x * B.total τ.table := by
    grw [B.mass_exists_le _ s fun z v => τ.Covers v.2.dom z, sum_le_card_nsmul _ _ _ h, nsmul_eq_mul, sub, few, mul_assoc]
  set stumbles : View Z I S → Prop := fun v => d' ∩ v.2.dom ⊆ τ.table.dom ∧ τ.Stumbles (d ∪ v.2.dom) d'
  by_cases intrudes : ∃ z, τ.group z ≠ none ∧ τ.Covers d' z ∧ ¬τ.Covers d z
  · obtain ⟨z, deferred, now, before⟩ := intrudes
    have any (z) : B.mass τ.table (τ.Covers ·.2.dom z) ≤ c.r * B.total τ.table :=
      (light z).trans (by gcongr; split_ifs <;> linarith)
    have cases : B.total τ.table ≤
        B.mass τ.table fun v => (τ.Covers v.2.dom z ∨ ∃ y ∈ d', τ.Covers v.2.dom y) ∨ stumbles v := by
      refine (B.mass_true _).ge.trans (B.mass_mono _ fun v _ => or_iff_not_imp_left.2 fun h => ⟨fun y hy => ?_, ?_⟩)
      · rw [mem_inter] at hy
        exact Table.mem_dom.2 fun e => h (.inr ⟨y, hy.1, e, y, mem_insert_self _ _, hy.2⟩)
      · exact ⟨z, deferred, fun y hy asked => (mem_union.1 asked).elim
          (fun asked => before ⟨now.1, y, hy, asked⟩) fun asked => h (.inl ⟨now.1, y, hy, asked⟩), now.2⟩
    grw [B.mass_or_le, B.mass_or_le, any z, union d' subset_rfl (by linarith) fun z _ => any z, r_eq] at cases
    have small : c.r * B.total τ.table ≤ 1 / 4 * B.total τ.table := by gcongr; nlinarith
    linarith [B.mass_le_total τ.table (τ.Interfere d' ·.2.dom), B.mass_nonneg τ.table (τ.Interfere d ·.2.dom),
      (by positivity : 0 ≤ k * c.q * B.total τ.table)]
  · have free := union {z ∈ d' | τ.group z = none} (filter_subset _ _) q_pos.le fun z hz => by
      simpa only [ite_eq_left (mem_filter.1 hz).2] using light z
    grw [← B.mass_nonneg τ.table stumbles, mul_zero, add_zero, ← free, ← B.mass_or_le]
    refine B.mass_mono _ fun v ⟨z, now, other⟩ => ?_
    by_cases free : τ.group z = none
    · exact .inr ⟨z, mem_filter.2 ⟨by simpa [Notes.reach, free] using now.2, free⟩, other⟩
    · exact .inl ⟨z, not_not.1 fun before => intrudes ⟨z, free, now, before⟩, other⟩

theorem potential_comm (c : Params) (A B : Side Z I S) (τ : Notes Z) : potential c A B τ = potential c B A τ := by
  have (d : _) (d' : _) : τ.Interfere d d' = τ.Interfere d' d := by simp only [Notes.Interfere, and_comm]
  exact sum_comm.trans (sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [this, mul_comm (A.weight _ _)])

variable [Nonempty I] {P : Setting Z I S M}

namespace State
variable (st : State P)

/-- The total weight of the pairs of candidates. -/
def total : ℝ := (st.side false).total st.notes.table * (st.side true).total st.notes.table

protected def potential : ℝ := potential P.params (st.side false) (st.side true) st.notes

theorem total_eq (i : Bool) : st.total = (st.side i).total st.notes.table * (st.side (!i)).total st.notes.table := by
  cases i; exacts [rfl, mul_comm _ _]

theorem total_nonneg : 0 ≤ st.total := by unfold total; positivity

theorem potential_eq (i : Bool) : st.potential = potential P.params (st.side i) (st.side (!i)) st.notes := by
  cases i; exacts [rfl, potential_comm ..]

theorem potential_eq_pairs (i : Bool) : st.potential = st.pairs i fun w w' =>
    1 - if st.notes.Interfere (st.queries i w) (st.queries (!i) w') then 1 / P.params.r else 0 := by
  simp only [st.potential_eq i, potential, mul_assoc, ← mul_sum, sum_weight, dom_view, pairs]

theorem pairs_const (i : Bool) (c : ℝ) : (st.pairs i fun _ _ => c) = c * st.total := by
  simp only [pairs, st.total_eq i, total_side, ← sum_mul]
  ring

theorem pairs_const_mul (i : Bool) (c : ℝ) (φ : World Z I S → World Z I S → ℝ) :
    (st.pairs i fun w w' => c * φ w w') = c * st.pairs i φ := by
  simp only [pairs, mul_left_comm _ c, ← mul_sum]

variable [Fintype M] {N : ℕ}

/-- A stumble between two candidates with no private query in common is a stumble in the real execution. -/
theorem pairs_stumbles_le_risk (lt : st.history.length < N) :
    (st.pairs st.sender fun w w' => if st.extended st.sender w ∩ st.queries (!st.sender) w' ⊆ st.notes.table.dom ∧
      st.notes.Stumbles (st.queries st.sender w ∪ st.queries (!st.sender) w') (st.extended st.sender w) then 1 else 0) ≤
      st.risk N := by
  have old (i a) : Local (fun H => st.extended i (a, H)) fun H => st.queries i (a, H) :=
    (P.local_queries i a _).mono fun H => P.queries_subset_append _ _ _ _ _
  have real := st.extended_apart_le_real st.sender (u := fun w => (st.queries st.sender w, st.extended st.sender w))
    (v := st.queries (!st.sender)) (φ := fun u v => if st.notes.Stumbles (u.1 ∪ v) u.2 then 1 else 0)
    (fun a => (old _ a).map₂ (st.local_extended _ a) Prod.mk) (old _) fun _ _ => by split_ifs <;> norm_num
  rw [← st.risk_eq N st.sender]
  refine le_trans (st.pairs_mono _ fun w w' => ?_) (real.trans (st.real_mono _ fun a b H e => ?_))
  · rw [extended_receiver, ite_and]
  · split_ifs with stumbles missed <;> norm_num
    obtain ⟨z, deferred, untouched, z', hz', hit⟩ := stumbles
    refine missed ⟨z, deferred, by rwa [Setting.bothAsk, e], z', hz', P.bothAsk_mono _ _ _ lt H (mem_union_left _ ?_)⟩
    rw [Conversation.history, e]
    exact (st.queries_read _ (a, H) _).ge hit

/-- Reading the next message lowers the potential by little. -/
theorem Sound.potential_read {st : State P} (sound : st.Sound) (few : P.QueriesAtMost k) (suit : P.params.Suit k L γ)
    (lt : st.history.length < N) :
    st.potential ≤ ∑ m, (st.read m).potential + 4 * k * (k * P.params.q * st.total + 2 * st.risk N) := by
  have fine : 1 / P.params.r = 4 * k := by rw [suit.r_eq, one_div_one_div]
  have mass (E : Finset Z → Prop) [DecidablePred E] : (st.side (!st.sender)).mass st.notes.table (E ·.2.dom) =
      ∑ w', st.chance (!st.sender) st.notes.table w' * if E (st.queries (!st.sender) w') then 1 else 0 := by
    simp only [← dom_view]
    rw [← st.sum_weight _ _ fun v => if E v.2.dom then 1 else 0]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have value (d : Finset Z) : ∑ w', st.chance (!st.sender) st.notes.table w' *
      (1 - if st.notes.Interfere d (st.queries (!st.sender) w') then 1 / P.params.r else 0) =
      (st.side (!st.sender)).total st.notes.table -
        4 * k * (st.side (!st.sender)).mass st.notes.table (st.notes.Interfere d ·.2.dom) := by
    rw [mass (st.notes.Interfere d), total_side, mul_sum, ← sum_sub_distrib, fine]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  grw [← st.pairs_stumbles_le_risk lt]
  simp only [potential_eq_pairs _ st.sender, queries_read, notes_read, sum_pairs_read, extended_receiver]
  rw [st.total_eq st.sender, total_side st st.sender, sum_mul]
  simp only [pairs, value]
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have key := sound.light.mass_interfere_le suit (st.queries st.sender w) (d' := st.extended st.sender w) (few ..)
  rw [mass fun d => st.extended st.sender w ∩ d ⊆ st.notes.table.dom ∧
    st.notes.Stumbles (st.queries st.sender w ∪ d) (st.extended st.sender w)] at key
  linear_combination 4 * k * st.chance st.sender st.notes.table w * key

end State
end SemiHonest.Short
