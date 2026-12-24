import QuantumEvenMansour.Ties.Indicator

/-! # Following a database from round to round

A *line* is a sequence of rounds 0, 1, 2, … with tables `J i`, where the key `k i` is added before round `i`. A walk `s`
along the line is at the block `s i` before that key is added. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open Fintype (card)
variable {X : Type} [AddCommGroup X] {J : ℕ → Table X} {k s s' : ℕ → X} {a b c : ℕ} {u u' v v' : X}

/-- The entry that the walk `s` uses in round `i`. -/
def link (k s : ℕ → X) (i : ℕ) : X × X := (s i + k i, s (i + 1))

/-- From position `a` to position `b` the walk uses only entries of the database. -/
def Follows (J : ℕ → Table X) (k : ℕ → X) (a b : ℕ) (s : ℕ → X) : Prop := ∀ i, a ≤ i → i < b → link k s i ∈ J i

/-- A chain of entries leads from `u` at position `a` to `v` at position `b`. -/
def Chain (J : ℕ → Table X) (k : ℕ → X) (a b : ℕ) (u v : X) : Prop := ∃ s, s a = u ∧ s b = v ∧ Follows J k a b s

theorem Follows.unique (hJ : ∀ i, IsMatching (J i)) (le : a ≤ b) (h : Follows J k a b s) (h' : Follows J k a b s') :
    s a = s' a ↔ s b = s' b := by
  induction b, le using Nat.le_induction with
  | base => rfl
  | succ b le ih =>
    rw [ih (fun i lo hi => h i lo (by omega)) fun i lo hi => h' i lo (by omega)]
    simpa [link] using hJ b _ (h b le b.lt_succ_self) _ (h' b le b.lt_succ_self)

/-- Either end of a chain determines the other. -/
theorem Chain.unique (hJ : ∀ i, IsMatching (J i)) (le : a ≤ b) (h : Chain J k a b u v) (h' : Chain J k a b u' v') :
    u = u' ↔ v = v' := by
  obtain ⟨s, rfl, rfl, h⟩ := h
  obtain ⟨s', rfl, rfl, h'⟩ := h'
  exact h.unique hJ le h'

theorem Follows.extend (h : Follows J k a b s) (next : (s b + k b, v) ∈ J b) :
    Follows J k a (b + 1) (update s (b + 1) v) := by
  intro i lo hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
  · simpa [link, hi.ne, lt.ne] using h i lo lt
  · simpa [link] using next

theorem Chain.step (le : a ≤ b) (h : Chain J k a b u v) (next : (v + k b, v') ∈ J b) : Chain J k a (b + 1) u v' := by
  obtain ⟨s, rfl, rfl, h⟩ := h
  exact ⟨_, update_of_ne (by omega) _ _, update_self _ _ _, h.extend next⟩

theorem Chain.glue (hab : a ≤ b) (hbc : b ≤ c) (h : Chain J k a b u v) (h' : Chain J k b c v v') :
    ∃ s, s a = u ∧ s b = v ∧ s c = v' ∧ Follows J k a c s := by
  obtain ⟨s, rfl, rfl, h⟩ := h
  obtain ⟨s', meet, rfl, h'⟩ := h'
  obtain ⟨z, left, right⟩ : ∃ z : ℕ → X, (∀ i ≤ b, z i = s i) ∧ ∀ i, b ≤ i → z i = s' i := by
    refine ⟨fun i => if i ≤ b then s i else s' i, fun i hi => ite_eq_left hi, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | lt
    · simp [meet]
    · exact ite_eq_right (by omega)
  refine ⟨z, left a hab, left b le_rfl, right c hbc, fun i lo hi => ?_⟩
  by_cases lt : i < b
  · rw [link, left i lt.le, left (i + 1) lt]; exact h i lo lt
  · rw [link, right i (by omega), right (i + 1) (by omega)]; exact h' i (by omega) hi

variable [Fintype X]

/-- Up to a constant, the weight of getting from `u` to `v`: along a chain, or by a lucky jump. -/
def hop (J : ℕ → Table X) (k : ℕ → X) (a b : ℕ) (u v : X) : ℝ := ind (Chain J k a b u v) + 1 / card X

theorem hop_nonneg : 0 ≤ hop J k a b u v := by unfold hop; positivity

positivity_lemma hop_nonneg

theorem sum_ind_add_le_two {E : X → Prop} (unique : ∀ u v, E u → E v → u = v) :
    ∑ u, (ind (E u) + 1 / (card X : ℝ)) ≤ 2 := by
  have total : ∑ _u : X, 1 / (card X : ℝ) = 1 := by simp
  rw [sum_add_distrib, total, sum_ind_eq fun u _ v _ => unique u v]
  linarith [ind_le_one (∃ u ∈ univ, E u)]

theorem sum_hop_right (hJ : ∀ i, IsMatching (J i)) (le : a ≤ b) : ∑ v, hop J k a b u v ≤ 2 :=
  sum_ind_add_le_two fun _ _ h h' => (h.unique hJ le h').1 rfl

theorem sum_hop_left (hJ : ∀ i, IsMatching (J i)) (le : a ≤ b) : ∑ u, hop J k a b u v ≤ 2 :=
  sum_ind_add_le_two fun _ _ h h' => (h.unique hJ le h').2 rfl

/-- One more round costs a factor 3. -/
theorem sum_hop_step (hJ : ∀ i, IsMatching (J i)) (le : a ≤ b) :
    ∑ v, hop J k a b u v * (1 / card X + ind ((v + k b, v') ∈ J b)) ≤ 3 * hop J k a (b + 1) u v' := by
  have unique (v₁ v₂ : X) (h₁ : (v₁ + k b, v') ∈ J b) (h₂ : (v₂ + k b, v') ∈ J b) : v₁ = v₂ := by
    simpa using hJ b _ h₁ _ h₂
  have entries : ∑ v, ind ((v + k b, v') ∈ J b) ≤ 1 := by
    rw [sum_ind_eq fun v₁ _ v₂ _ => unique v₁ v₂]; exact ind_le_one _
  have chains : ∑ v, ind (Chain J k a b u v ∧ (v + k b, v') ∈ J b) ≤ ind (Chain J k a (b + 1) u v') := by
    rw [sum_ind_eq fun v₁ _ v₂ _ h₁ h₂ => unique v₁ v₂ h₁.2 h₂.2]
    exact ind_mono fun ⟨_, _, h, next⟩ => h.step le next
  calc _ = ∑ v, ind (Chain J k a b u v ∧ (v + k b, v') ∈ J b) +
        1 / card X * (∑ v, hop J k a b u v + ∑ v, ind ((v + k b, v') ∈ J b)) := by
        rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by rw [ind_and, hop]; ring
    _ ≤ ind (Chain J k a (b + 1) u v') + 1 / card X * (2 + 1) :=
        add_le_add chains (mul_le_mul_of_nonneg_left (add_le_add (sum_hop_right hJ le) entries) (by positivity))
    _ ≤ _ := by rw [hop]; linarith [ind_nonneg (Chain J k a (b + 1) u v')]

end QuantumEvenMansour.Ties
