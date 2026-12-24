import Majority.Circuits.NotGates

/-!
# Repeating the argument

Section 17.3. Each round applies Proposition 16.2 inside the subcube of the round before, and makes some more NOT gates
constant. The subcube shrinks while the circuit does not, so c is replaced by a number that is doubly exponential in c.
-/

namespace Majority.Circuits
open Complexity Finset

/-- The value of `c` in the next round. It is a little smaller than in (17.1). -/
def next (c : ℕ) : ℕ := 2 * c * η c

theorem two_pow_mul_le_next {c : ℕ} (hc : 0 < c) (t : ℕ) : 2 ^ t * c ≤ next^[t] c := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (Nat.le_mul_of_pos_right _ (η_pos (lt_of_lt_of_le (by positivity) ih)))

theorem next_pos {c : ℕ} (hc : 0 < c) (t : ℕ) : 0 < next^[t] c := lt_of_lt_of_le (by positivity) (two_pow_mul_le_next hc t)

variable {ι κ : Type} [LinearOrder ι] {C : Circuit ι κ} {μ t : ℕ}

/-- The subcube straddles the layer `k`, and the size `s` is at most `c` times its height above that layer. -/
def Room (k s c : ℕ) (lo hi : Finset ι) : Prop := ∃ a, Straddles k a lo hi ∧ s ≤ c * a

variable (C) in
/-- The nodes `Z` can be made constant in `t` rounds, each of which fixes `μ` nodes, whenever there is room for that. -/
def InRounds (μ t : ℕ) (Z : Set (Node C)) : Prop :=
  ∀ k s c (lo hi : Finset ι), 0 < c → C.size ≤ s → next^[t] c * μ ≤ s → Room k s c lo hi →
    ∃ lo' hi', Room k s (next^[t] c) lo' hi' ∧ ∀ w ∈ Z, ConstantOn C w lo' hi'

theorem InRounds.zero {Z : Set (Node C)} (h : ∀ w, w ∉ Z) : InRounds C μ 0 Z :=
  fun _ _ _ lo hi _ _ _ room => ⟨lo, hi, room, fun w hw => (h w hw).elim⟩

theorem InRounds.mono {Z Z' : Set (Node C)} (h : InRounds C μ t Z) (sub : Z' ⊆ Z) : InRounds C μ t Z' :=
  fun k s c lo hi hc size big room =>
    let ⟨lo', hi', room', constant⟩ := h k s c lo hi hc size big room
    ⟨lo', hi', room', fun w hw => constant w (sub hw)⟩

/-- **Lemma 17.4.** One more round fixes `μ` nodes of a subcircuit that has few stages once `Z` is constant. -/
theorem InRounds.succ {Z Z' : Set (Node C)} (h : InRounds C μ t Z) (basis : C.Over andOrNot) (hμ : 0 < μ)
    {G : Finset (Fin C.size)} (closed : IsSubcircuit C G) {W : Finset (Node C)} (within : ∀ w ∈ W, Within G w) (hW : #W ≤ μ)
    (stages : ∀ lo hi, (∀ w ∈ Z, ConstantOn C w lo hi) → FewStages C G lo hi μ)
    (enough : ∀ lo hi, (∀ w ∈ Z, ConstantOn C w lo hi) → (∀ w ∈ W, ConstantOn C w lo hi) → ∀ w ∈ Z', ConstantOn C w lo hi) :
    InRounds C μ (t + 1) Z' := by
  intro k s c lo hi hc size big room
  replace h := fun big => h k s c lo hi hc size big room
  replace hc := next_pos hc t
  rw [Function.iterate_succ_apply'] at big ⊢
  generalize next^[t] c = c at h hc big ⊢
  have η0 := η_pos hc
  rw [next] at big ⊢
  obtain ⟨lo, hi, ⟨a, ⟨sub, bottom, top⟩, height⟩, constant⟩ :=
    h ((Nat.mul_le_mul_right μ (le_trans (by omega) (Nat.le_mul_of_pos_right (2 * c) η0))).trans big)
  have wide : μ ≤ a / η c := (Nat.le_div_iff_mul_le η0).2 (Nat.le_of_mul_le_mul_left (by linarith [(c * (μ * η c)).zero_le]) hc)
  obtain ⟨lo', hi', lower, upper, straddles, fixed⟩ := ((stages lo hi constant).mono wide).exists_constant_subcube basis closed
    within hc (by omega) (by omega) (size.trans height) sub top (by have := Nat.mul_div_le a (η c); omega) (by omega)
  refine ⟨lo', hi', ⟨_, straddles, height.trans ?_⟩, enough lo' hi' (fun w hw => (constant w hw).mono lower upper) fixed⟩
  calc c * a ≤ c * (η c * (2 * (a / η c))) :=
        Nat.mul_le_mul_left c ((Nat.lt_mul_div_succ a η0).le.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

variable (C) in
/-- The NOT gates with the property `P`, as a set of nodes. -/
def notNodes (P : Fin C.size → Prop) : Set (Node C) := {w | ∃ j, w = .gate j ∧ C.gate j = notGate ∧ P j}

/-- **The rounds of Lemma 17.5.** Each round takes the next `l` NOT gates in the order of the circuit, which have at
most 2^l stages. -/
theorem inRounds_of_few (basis : C.Over andOrNot) {l : ℕ} (few : negations C ≤ t * l) :
    InRounds C (2 ^ l) t (notNodes C fun _ => True) := by
  classical
  let rank (j : Fin C.size) := #{i ∈ notGates C | i ≤ j}
  have later {i j} (h : i ≤ j) : {k ∈ notGates C | k ≤ i} ⊆ {k ∈ notGates C | k ≤ j} :=
    monotone_filter_right _ fun _ _ hk => hk.trans h
  have self {j} (h : C.gate j = notGate) : j ∈ {i ∈ notGates C | i ≤ j} := mem_filter.2 ⟨mem_notGates.2 h, le_rfl⟩
  have strict {i j} (h : i < j) (neg : C.gate j = notGate) : rank i < rank j :=
    card_lt_card ⟨later h.le, fun sub => (mem_filter.1 (sub (self neg))).2.not_gt h⟩
  refine InRounds.mono (Z := notNodes C (rank · ≤ t * l)) ?_
    fun w ⟨j, e, neg, _⟩ => ⟨j, e, neg, (card_filter_le _ _).trans (card_notGates.trans_le few)⟩
  clear few
  induction t with
  | zero => exact .zero fun w ⟨j, _, neg, h⟩ => (card_pos.2 ⟨j, self neg⟩).not_ge (h.trans_eq (zero_mul l))
  | succ t ih =>
    let group : Finset (Fin C.size) := {j | C.gate j = notGate ∧ rank j ∈ Ioc (t * l) ((t + 1) * l)}
    have mem {j} : j ∈ group ↔ C.gate j = notGate ∧ t * l < rank j ∧ rank j ≤ (t + 1) * l := by simp [group]
    have small : #group ≤ l := by
      refine (card_le_card_of_injOn (t := Ioc (t * l) ((t + 1) * l)) rank (fun j hj => mem_Ioc.2 (mem.1 hj).2)
        fun i hi j hj e => ?_).trans (by simp [Nat.succ_mul])
      exact le_antisymm (not_lt.1 fun h => (strict h (mem.1 hi).1).ne' e) (not_lt.1 fun h => (strict h (mem.1 hj).1).ne e)
    have closed : IsSubcircuit C {j | rank j ≤ (t + 1) * l} := fun j hj a i e =>
      mem_filter.2 ⟨mem_univ i, (card_le_card (later (C.acyclic j a i e).le)).trans (mem_filter.1 hj).2⟩
    refine ih.succ (W := group.image .gate) basis (by positivity) closed ?_
      (card_image_le.trans (small.trans Nat.lt_two_pow_self.le)) (fun lo hi old => ?_) ?_
    · rintro _ hw j rfl
      exact mem_filter.2 ⟨mem_univ j, (mem.1 (by simpa using hw)).2.2⟩
    · refine fewStages_of_few (Z := group) basis closed (fun j hj => ⟨mem_filter.2 ⟨mem_univ j, (mem.1 hj).2.2⟩, (mem.1 hj).1⟩)
        (fun j hj neg h => old _ ⟨j, rfl, neg, not_lt.1 fun new => ?_⟩) (Nat.pow_le_pow_right two_pos small)
      exact h (mem.2 ⟨neg, new, (mem_filter.1 hj).2⟩)
    · rintro lo hi old new _ ⟨j, rfl, neg, h⟩
      rcases le_or_gt (rank j) (t * l) with le | lt
      exacts [old _ ⟨j, rfl, neg, le⟩, new _ (mem_image_of_mem _ (mem.2 ⟨neg, lt, h⟩))]

/-- Majority, parity and inverters have an output that changes on every subcube around the middle. -/
theorem exists_changing_output {n : ℕ} {C : Circuit (Fin n) κ} (basis : C.Over andOrNot) (h : MajorityParityOrInverter C) :
    ∃ out, ∀ a lo hi, 0 < a → Straddles (n / 2) a lo hi → (∀ w ∈ notNodes C fun _ => True, ConstantOn C w lo hi) →
      ¬ConstantOn C out lo hi := by
  have free {a lo hi} (ha : 0 < a) (h : Straddles (ι := Fin n) (n / 2) a lo hi) : ∃ y ∈ hi, y ∉ lo :=
    exists_mem_notMem_of_card_lt_card (by have := h.2; omega)
  obtain h | h | h := h
  · refine (exists_node_of_computes C h).imp fun out output a lo hi ha ⟨sub, bottom, top⟩ _ constant => ?_
    have same := constant.eq subset_rfl sub subset_rfl
    simp only [output, majority, ones_point, decide_eq_decide] at same
    omega
  · refine (exists_node_of_computes C h).imp fun out output a lo hi ha straddles _ constant => ?_
    obtain ⟨y, hy, new⟩ := free ha straddles
    have same := constant.eq subset_rfl (subset_insert y lo) (insert_subset hy straddles.1)
    simp only [output, parity_eq_decide, ← ones_eq_card, ones_point, card_insert_of_notMem new, decide_eq_decide] at same
    omega
  · -- With its NOT gates constant, the circuit cannot negate a free variable.
    refine ⟨.const false, fun a lo hi ha straddles frozen _ => ?_⟩
    obtain ⟨y, hy, new⟩ := free ha straddles
    obtain ⟨w, output⟩ := exists_node_of_computes C (h y)
    have le := val_le_of_frozen (G := univ) (w := w) basis (fun _ _ _ i _ => mem_univ i) straddles.1
      (fun j _ neg => (frozen _ ⟨j, rfl, neg, trivial⟩).eq subset_rfl straddles.1 subset_rfl) fun j _ => mem_univ j
    simp [output, point, hy, new, Bool.le_iff_imp] at le

/-- So there is no room to make all their NOT gates constant and then, in one more round, the output. -/
theorem InRounds.no_room {n c : ℕ} {C : Circuit (Fin n) κ} (rounds : InRounds C μ t (notNodes C fun _ => True))
    (basis : C.Over andOrNot) (h : MajorityParityOrInverter C) (hμ : 0 < μ) (hn : 2 ≤ n) (hc : 0 < c) (size : C.size ≤ c * n) :
    n < next^[t + 1] (3 * c) * μ := by
  obtain ⟨out, changes⟩ := exists_changing_output basis h
  have all : InRounds C μ (t + 1) (insert out (notNodes C fun _ => True)) :=
    rounds.succ (G := univ) (W := {out}) basis hμ (fun _ _ _ i _ => mem_univ i) (fun _ _ j _ => mem_univ j) hμ
      (fun lo hi frozen => ⟨fun _ => 0, fun _ => Nat.zero_le _, fun S T lower sub upper =>
        ⟨le_rfl, fun _ j _ neg => (frozen _ ⟨j, rfl, neg, trivial⟩).eq lower sub upper⟩⟩)
      fun lo hi old new w hw => hw.elim (fun e => new w (mem_singleton.2 e)) (old w)
  by_contra! big
  obtain ⟨lo, hi, -, -, middle⟩ := exists_straddles (k := n / 2) (a := n / 2) (empty_subset (univ : Finset (Fin n)))
    (by simp) (by simp; omega)
  obtain ⟨lo, hi, ⟨a, straddles, height⟩, constant⟩ := all (n / 2) (c * n) (3 * c) lo hi (by omega) size
    (big.trans (Nat.le_mul_of_pos_left n hc)) ⟨_, middle, by rw [mul_comm 3, mul_assoc]; exact Nat.mul_le_mul_left c (by omega)⟩
  exact changes a lo hi (Nat.pos_of_mul_pos_left ((Nat.mul_pos hc (by omega)).trans_le height)) straddles
    (fun w hw => constant w (.inr hw)) (constant out (.inl rfl))

end Majority.Circuits
