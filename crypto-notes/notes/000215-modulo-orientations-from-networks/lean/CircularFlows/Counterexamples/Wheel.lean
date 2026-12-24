import CircularFlows.Graphs.Orientations

/-! # A wheel of gadgets

A gadget is a graph with two terminals, the entry and the exit. Take a wheel with an odd number of spokes, and replace each
edge of its rim by a copy of the gadget. In a modulo `m`-orientation, the current along the rim changes by ±1 at each spoke,
and by an odd multiple of `m` in a full turn. So it takes every value modulo `m`. If the gadget cannot carry one of these
values, there is no such orientation. -/

namespace CircularFlows.Counterexample
open CircularFlows Finset

variable {C F : Type}

/-! ## Sums of signs -/

theorem sum_signs_parity {σ : F → ℤ} (unit : ∀ e, σ e = 1 ∨ σ e = -1) (s : Finset F) : 2 ∣ ∑ e ∈ s, σ e - #s := by
  have : 2 ∣ ∑ e ∈ s, (σ e - 1) := dvd_sum fun e _ => by have := unit e; omega
  simpa [sum_sub_distrib] using this

/-- A walk with steps ±1 visits every integer between its two ends. -/
theorem walk_visits {step : ℕ → ℤ} (unit : ∀ j, step j = 1 ∨ step j = -1) (n : ℕ) {z : ℤ}
    (between : 0 ≤ z ∧ z ≤ ∑ i ∈ range n, step i ∨ ∑ i ∈ range n, step i ≤ z ∧ z ≤ 0) :
    ∃ j, ∑ i ∈ range j, step i = z := by
  induction n with
  | zero => exact ⟨0, by rw [sum_range_zero] at between ⊢; omega⟩
  | succ n ih =>
    by_cases last : ∑ i ∈ range (n + 1), step i = z
    · exact ⟨_, last⟩
    · rw [sum_range_succ] at between last
      exact ih (by have := unit n; omega)

/-- If it reaches a multiple of `m` in an odd number of steps, it visits every residue. -/
theorem walk_visits_residue {step : ℕ → ℤ} (unit : ∀ j, step j = 1 ∨ step j = -1) {n : ℕ} (odd : Odd n) {m : ℤ}
    (pos : 0 < m) (returns : m ∣ ∑ i ∈ range n, step i) (t : ℤ) : ∃ j, m ∣ ∑ i ∈ range j, step i - t := by
  have parity := sum_signs_parity unit (range n)
  rw [card_range] at parity
  rw [Nat.odd_iff] at odd
  have := Int.emod_nonneg t pos.ne'
  have := Int.emod_lt_of_pos t pos
  obtain up | down : 0 < ∑ i ∈ range n, step i ∨ 0 < -∑ i ∈ range n, step i := by omega
  · have := Int.le_of_dvd up returns
    obtain ⟨j, hj⟩ := walk_visits unit n (z := t % m) (by omega)
    exact ⟨j, -(t / m), by rw [hj, Int.emod_def]; ring⟩
  · have := Int.le_of_dvd down (Int.dvd_neg.2 returns)
    obtain ⟨j, hj⟩ := walk_visits unit n (z := t % m - m) (by omega)
    exact ⟨j, -(t / m) - 1, by rw [hj, Int.emod_def]; ring⟩

/-! ## The wheel -/

/-- The first terminal of a gadget whose inner vertices are `C`. -/
abbrev entry : Bool ⊕ C := .inl false

/-- The second terminal. -/
abbrev exit : Bool ⊕ C := .inl true

/-- The vertices of the wheel: the hub `none`, the `n` vertices of the rim, and the inner vertices of `n` gadgets. -/
abbrev WheelVertex (n : ℕ) (C : Type) := Option (ZMod n ⊕ ZMod n × C)

variable {n : ℕ}

/-- A vertex of the rim. -/
abbrev rim (x : ZMod n) : WheelVertex n C := some (.inl x)

/-- The copy `x` of the gadget leads from `rim x` to `rim (x + 1)`. -/
def place (x : ZMod n) : Bool ⊕ C → WheelVertex n C
  | .inl false => rim x
  | .inl true => rim (x + 1)
  | .inr c => some (.inr (x, c))

/-- The wheel with `n` spokes and a copy of `H` in place of each edge of the rim. -/
def wheel (n : ℕ) (H : Multigraph (Bool ⊕ C) F) : Multigraph (WheelVertex n C) (ZMod n ⊕ ZMod n × F) where
  tail := Sum.elim (fun _ => none) fun p => place p.1 (H.tail p.2)
  head := Sum.elim rim fun p => place p.1 (H.head p.2)

variable {H : Multigraph (Bool ⊕ C) F}

theorem wheel_isLoopless (two : 1 < n) (loopless : H.IsLoopless) : (wheel n H).IsLoopless := by
  have : Fact (1 < n) := ⟨two⟩
  have injective (x : ZMod n) : (place (C := C) x).Injective := by
    rintro ((_ | _) | c) ((_ | _) | c') <;> simp [place]
  rintro (x | ⟨x, e⟩)
  · simp [wheel]
  · exact (injective x).ne (loopless e)

variable [Fintype C] [DecidableEq C] [Fintype F]

/-! ## It has no modulo orientation -/

/-- If the gadget is oriented so that its inner vertices are balanced modulo `m`, then the current through it is not
congruent to `t`. -/
def CannotCarry (H : Multigraph (Bool ⊕ C) F) (m : ℕ) (t : ℤ) : Prop :=
  ∀ σ : F → ℤ, (∀ e, σ e = 1 ∨ σ e = -1) → (∀ c, (m : ℤ) ∣ H.boundary σ (.inr c)) → ¬(m : ℤ) ∣ H.boundary σ entry - t

/-- What goes in at the entry comes out at the exit. -/
theorem dvd_entry_add_exit {m : ℤ} {σ : F → ℤ} (balanced : ∀ c, m ∣ H.boundary σ (.inr c)) :
    m ∣ H.boundary σ entry + H.boundary σ exit := by
  have total := H.sum_boundary_univ σ
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at total
  obtain ⟨z, hz⟩ := dvd_sum (s := univ) fun c _ => balanced c
  exact ⟨-z, by linear_combination total - hz⟩

theorem boundary_wheel [NeZero n] (σ : ZMod n ⊕ ZMod n × F → ℤ) (w : WheelVertex n C) :
    (wheel n H).boundary σ w = ∑ x, ((if none = w then σ (.inl x) else 0) - if rim x = w then σ (.inl x) else 0) +
      ∑ x, ∑ v, if place x v = w then H.boundary (fun e => σ (.inr (x, e))) v else 0 := by
  rw [Multigraph.boundary_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  rw [← sum_filter, ← H.boundary_identify, Multigraph.boundary_eq]
  rfl

theorem wheel_not_hasModuloOrientation [NeZero n] (odd : Odd n) {m : ℕ} (pos : 0 < m) {t : ℤ} (blocks : CannotCarry H m t) :
    ¬(wheel n H).HasModuloOrientation m := by
  rw [Multigraph.hasModuloOrientation_iff]
  rintro ⟨σ, unit, balanced⟩
  -- `out x` lists the net outflows within the copy `x` of the gadget.
  obtain ⟨out, hout⟩ : ∃ out : ZMod n → Bool ⊕ C → ℤ, ∀ x, H.boundary (fun e => σ (.inr (x, e))) = out x :=
    ⟨_, fun _ => rfl⟩
  simp only [boundary_wheel, hout, Fintype.sum_sum_type, Fintype.sum_bool] at balanced
  have at_hub : (m : ℤ) ∣ ∑ x, σ (.inl x) := by simpa [place] using balanced none
  have at_rim (x) : (m : ℤ) ∣ -σ (.inl (x + 1)) + (out x exit + out (x + 1) entry) := by
    simpa [place, sum_add_distrib] using balanced (rim (x + 1))
  have inside (x c) : (m : ℤ) ∣ H.boundary (fun e => σ (.inr (x, e))) (.inr c) := by
    simpa [place, hout, ite_and] using balanced (some (.inr (x, c)))
  -- The current along the rim follows the partial sums of the spokes.
  have current (j : ℕ) : (m : ℤ) ∣ out j entry - out 0 entry - ∑ i ∈ range j, σ (.inl (i + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨z, hz⟩ := dvd_sub (dvd_add ih (at_rim j)) (dvd_entry_add_exit (inside j))
      rw [hout] at hz
      exact ⟨z, by rw [sum_range_succ, Nat.cast_succ]; linear_combination hz⟩
  have turn : ∑ x, σ (.inl x) = ∑ i ∈ range n, σ (.inl (i + 1)) :=
    sum_nbij' (fun x => (x - 1).val) (fun i => i + 1) (by simp [ZMod.val_lt]) (by simp) (by simp)
      (by simp +contextual [Nat.mod_eq_of_lt]) (by simp)
  -- So some copy of the gadget carries `t`.
  obtain ⟨j, hj⟩ := walk_visits_residue (fun _ => unit _) odd (by omega) (turn ▸ at_hub) (t - out 0 entry)
  obtain ⟨z, hz⟩ := dvd_add (current j) hj
  exact blocks _ (fun _ => unit _) (inside j) ⟨z, by rw [hout]; linear_combination hz⟩

/-! ## Its edge-connectivity -/

theorem card_cut_wheel [NeZero n] {S : Finset (WheelVertex n C)} (hub : none ∉ S) :
    #((wheel n H).cut S) = #{x | rim x ∈ S} + ∑ x, #(H.cut {v | place x v ∈ S}) := by
  simp only [Multigraph.card_cut, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, mem_filter, mem_univ, true_and]
  exact congrArg₂ _ (by simp [wheel, hub]) rfl

/-- A walk around the rim leaves every nonempty proper subset. -/
theorem exists_leaves [NeZero n] (p : ZMod n → Prop) {a b : ZMod n} (ha : p a) (hb : ¬p b) : ∃ x, p x ∧ ¬p (x + 1) := by
  by_contra! closed
  have all (j : ℕ) : p (a + j) := by
    induction j with
    | zero => simpa
    | succ j ih => simpa [add_assoc] using closed _ ih
  exact hb (by simpa using all (b - a).val)

/-- Suppose that it takes `d` edges to separate the terminals of the gadget from each other, and `l` edges to separate inner
vertices from both. A cut of the wheel contains all the spokes, or crosses a spoke and two gadgets, or splits off inner
vertices. -/
theorem wheel_isEdgeConnected [NeZero n] {d l : ℕ} (spokes : l ≤ n) (arcs : l ≤ 2 * d + 1)
    (across : ∀ S, (entry ∈ S ↔ exit ∉ S) → d ≤ #(H.cut S))
    (inner : ∀ S c, entry ∉ S → exit ∉ S → .inr c ∈ S → l ≤ #(H.cut S)) : (wheel n H).IsEdgeConnected l := by
  suffices without_hub : ∀ S, ∀ u ∈ S, none ∉ S → l ≤ #((wheel n H).cut S) by
    intro S u hu v hv
    by_cases hub : none ∈ S
    · simpa using without_hub Sᶜ v (by simpa) (by simpa)
    · exact without_hub S u hu hub
  intro S u hu hub
  rw [card_cut_wheel hub]
  by_cases all : ∀ x, rim x ∈ S
  · exact le_add_right (by simpa [all])
  obtain ⟨b, hb⟩ := not_forall.1 all
  by_cases any : ∃ x, rim x ∈ S
  · obtain ⟨a, ha⟩ := any
    obtain ⟨x, hx, hx'⟩ := exists_leaves (rim · ∈ S) ha hb
    obtain ⟨y, hy, hy'⟩ := exists_leaves (rim · ∉ S) hb (not_not.2 ha)
    have spoke : 0 < #{x | rim x ∈ S} := card_pos.2 ⟨a, by simpa⟩
    have first := across {v | place x v ∈ S} (by simp only [mem_filter, mem_univ, true_and]; exact iff_of_true hx hx')
    have second := across {v | place y v ∈ S} (by simp only [mem_filter, mem_univ, true_and]; exact iff_of_false hy hy')
    have both := sum_le_sum_of_subset (f := fun x => #(H.cut {v | place x v ∈ S})) (subset_univ {x, y})
    rw [sum_pair fun eq : x = y => hy (eq ▸ hx)] at both
    omega
  · obtain _ | x | ⟨x, c⟩ := u
    · exact absurd hu hub
    · exact absurd ⟨x, hu⟩ any
    · refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)))
      exact inner _ c (fun h => any ⟨_, (mem_filter.1 h).2⟩) (fun h => any ⟨_, (mem_filter.1 h).2⟩)
        (mem_filter.2 ⟨mem_univ _, hu⟩)

end CircularFlows.Counterexample
