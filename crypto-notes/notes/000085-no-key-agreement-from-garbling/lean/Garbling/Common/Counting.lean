import Garbling.Common.Queries

/-! # How many short queries there are -/

noncomputable section
namespace Garbling
open Classical

theorem pow_le_mul_two_pow (k U : ℕ) : U ^ k ≤ k ^ k * 2 ^ U := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · simpa using Nat.one_le_two_pow
  have : U ≤ k * 2 ^ (U / k) := (Nat.lt_mul_div_succ U pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  calc U ^ k ≤ (k * 2 ^ (U / k)) ^ k := Nat.pow_le_pow_left this k
    _ = k ^ k * 2 ^ (U / k * k) := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ k ^ k * 2 ^ U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self U k))

/-! ## Shapes, circuits and garbled pairs -/

/-- The shapes with `u ≤ U`. Their four parameters are below `U`. -/
def shapesUpTo (U : ℕ) : Finset Shape :=
  (Finset.univ.image fun p : {p : Fin U × Fin U × Fin U × Fin U //
      0 < p.1.1 ∧ 0 < p.2.2.1.1 ∧ 0 < p.2.2.2.1 ∧ p.2.2.1.1 < p.2.1.1 ∧ p.2.2.2.1 < p.2.1.1} =>
    Shape.mk _ _ _ _ p.2).filter (·.u ≤ U)

@[simp] theorem mem_shapesUpTo {U : ℕ} {τ : Shape} : τ ∈ shapesUpTo U ↔ τ.u ≤ U := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_image.2 ?_, h⟩⟩
  have := τ.proper
  have := Nat.le_mul_of_pos_left τ.κ this.2.1
  unfold Shape.u at h
  exact ⟨⟨(⟨τ.κ, by omega⟩, ⟨τ.size, by omega⟩, ⟨τ.inputs, by omega⟩, ⟨τ.outputs, by omega⟩), τ.proper⟩,
    Finset.mem_univ _, rfl⟩

theorem card_shapesUpTo_le (U : ℕ) : (shapesUpTo U).card ≤ U ^ 4 := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans_eq ?_))
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- The labeled circuits of one shape. -/
def circuitsOf (τ : Shape) : Finset LabeledCircuit :=
  Finset.univ.image fun p : {p : Word τ.size × (Fin τ.inputs → Bool → Word τ.κ) // ∀ i, p.2 i false ≠ p.2 i true} =>
    ⟨τ, p.1.1, p.1.2, p.2⟩

@[simp] theorem mem_circuitsOf {τ : Shape} {z : LabeledCircuit} : z ∈ circuitsOf τ ↔ z.shape = τ := by
  refine Finset.mem_image.trans ⟨?_, ?_⟩
  · rintro ⟨p, -, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨(z.code, z.label), z.distinct⟩, Finset.mem_univ _, rfl⟩

theorem card_circuitsOf_le (τ : Shape) : (circuitsOf τ).card ≤ 2 ^ τ.u := by
  refine Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← Nat.pow_mul,
    ← Nat.pow_add, Shape.u]
  congr 1; ring

theorem card_circuitsUpTo_le (U : ℕ) : ((shapesUpTo U).biUnion circuitsOf).card ≤ U ^ 4 * 2 ^ U :=
  calc _ ≤ ∑ _τ ∈ shapesUpTo U, 2 ^ U := Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun τ h =>
        (card_circuitsOf_le τ).trans (Nat.pow_le_pow_right (by decide) (mem_shapesUpTo.1 h))
    _ ≤ _ := by simpa using card_shapesUpTo_le U

theorem exists_short_pairs (L : ℕ) :
    ∃ s : Finset GarbledPair, s.card ≤ L ^ 4 * 2 ^ (2 * L) ∧ ∀ e, (Query.eval e).length ≤ L → e ∈ s := by
  refine ⟨(shapesUpTo (L / 4)).biUnion fun τ =>
    Finset.univ.image fun p : Word (4 * τ.u) × (Fin τ.inputs → Word τ.κ) => ⟨τ, p.1, p.2⟩,
    ?_, fun e (h : 4 * _ ≤ L) => ?_⟩
  · calc _ ≤ ∑ _τ ∈ shapesUpTo (L / 4), 2 ^ (2 * L) := Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun τ h => ?_
      _ ≤ _ := by simpa using (card_shapesUpTo_le _).trans (Nat.pow_le_pow_left (Nat.div_le_self L 4) 4)
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← Nat.pow_mul, ← Nat.pow_add]
    have := mem_shapesUpTo.1 h
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm τ.κ]; unfold Shape.u at *; omega)
  · exact Finset.mem_biUnion.2 ⟨e.shape, mem_shapesUpTo.2 (by omega),
      Finset.mem_image.2 ⟨(e.circuit, e.input), Finset.mem_univ _, rfl⟩⟩

/-! ## Queries and answers -/

theorem exists_short_strings (L : ℕ) : ∃ s : Finset (List Bool), s.card < 2 ^ (L + 1) ∧ ∀ v, v.length ≤ L → v ∈ s := by
  induction L with
  | zero => exact ⟨{[]}, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨s, card, h⟩ := ih
    refine ⟨insert [] ((Finset.univ ×ˢ s).image fun p : Bool × _ => p.1 :: p.2), ?_, ?_⟩
    · refine (Finset.card_insert_le _ _).trans_lt ((Nat.succ_le_succ Finset.card_image_le).trans_lt ?_)
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]; omega
    · rintro (_ | ⟨b, v⟩) hv
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(b, v), by simpa using h v (by simpa using hv), rfl⟩)

theorem exists_short_queries (L : ℕ) : ∃ s : Finset Query, s.card ≤ 2 ^ (8 * L) ∧ ∀ q, q.length ≤ L → q ∈ s := by
  rcases Nat.eq_zero_or_pos L with rfl | pos
  · exact ⟨∅, by simp, fun q h => absurd q.four_le_length (by omega)⟩
  obtain ⟨strings, few, hs⟩ := exists_short_strings L
  obtain ⟨pairs, few', hp⟩ := exists_short_pairs L
  refine ⟨strings.image .hash ∪ (((shapesUpTo L).biUnion circuitsOf).image .garble ∪ pairs.image .eval), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans <| (Nat.add_le_add (Finset.card_image_le.trans few.le) <|
      (Finset.card_union_le _ _).trans <| Nat.add_le_add (Finset.card_image_le.trans (card_circuitsUpTo_le L))
        (Finset.card_image_le.trans few')).trans ?_
    have h₀ : L ^ 4 * 2 ^ L ≤ L ^ 4 * 2 ^ (2 * L) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h₁ : L ^ 4 * 2 ^ (2 * L) ≤ 2 ^ (L * 4 + 2 * L) := by
      rw [Nat.pow_add 2, Nat.pow_mul 2 L]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4)
    have h₂ : 2 ^ (L + 1) ≤ 2 ^ (L * 4 + 2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₃ : 2 ^ (L * 4 + 2 * L + 2) ≤ 2 ^ (8 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add 2 _ 2] at h₃
    omega
  · rintro (v | z | e) h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hs v ((le_max_right _ _).trans h)))
    · have : z.shape.u ≤ L := le_trans (Nat.le_mul_of_pos_left _ (by decide)) h
      simpa using this
    · simpa using hp e h

theorem finite_short (L : ℕ) : {q : Query | q.length ≤ L}.Finite := by
  obtain ⟨s, -, h⟩ := exists_short_queries L
  exact s.finite_toSet.subset h

/-- The queries of length at most `L`. -/
def queriesUpTo (L : ℕ) : Finset Query := (finite_short L).toFinset

@[simp] theorem mem_queriesUpTo {L : ℕ} {q : Query} : q ∈ queriesUpTo L ↔ q.length ≤ L := by simp [queriesUpTo]

theorem card_queriesUpTo_le (L : ℕ) : (queriesUpTo L).card ≤ 2 ^ (8 * L) := by
  obtain ⟨s, card, h⟩ := exists_short_queries L
  exact (Finset.card_le_card fun q hq => h q (mem_queriesUpTo.1 hq)).trans card

/-- An error, or a string of at most `L` bits. -/
def Answer.Short (L : ℕ) (r : Answer) : Prop := r = .error ∨ ∃ v, r = .bits v ∧ v.length ≤ L

theorem exists_short_answers (L : ℕ) : ∃ s : Finset Answer, s.card ≤ 2 ^ (L + 1) ∧ ∀ r, r.Short L → r ∈ s := by
  obtain ⟨s, card, h⟩ := exists_short_strings L
  refine ⟨insert .error (s.image .bits), ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ Finset.card_image_le).trans card)
  · rintro r (rfl | ⟨v, rfl, hv⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (h v hv))

/-- A shape is large if its garbled circuits are too long to collide or be guessed. The paper's threshold `N` is
`x ^ 6`. -/
def Shape.Large (x : ℕ) (τ : Shape) : Prop := x ^ 6 < 2 ^ τ.u

theorem finite_small (x : ℕ) : {q : Query | ∃ z, q = .garble z ∧ ¬z.shape.Large x}.Finite := by
  refine (finite_short (4 * x ^ 6)).subset ?_
  rintro _ ⟨z, rfl, small⟩
  have : z.shape.u < 2 ^ z.shape.u := Nat.lt_two_pow_self
  unfold Shape.Large at small
  show 4 * z.shape.u ≤ _
  omega

/-- The garblings of the circuits of small shape, which Eve asks at the start. -/
def smallQueries (x : ℕ) : Finset Query := (finite_small x).toFinset

theorem mem_smallQueries {x : ℕ} {q : Query} : q ∈ smallQueries x ↔ ∃ z, q = .garble z ∧ ¬z.shape.Large x := by
  simp [smallQueries]

/-- Asking all the garblings of small shape costs `O(x⁷)`. -/
theorem cost_smallQueries : ∃ c : ℕ, ∀ x, ∑ q ∈ smallQueries x, q.length ≤ c * x ^ 7 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ U : ℕ, U ^ 30 ≤ c * 2 ^ U := ⟨_, pow_le_mul_two_pow 30⟩
  refine ⟨4 * c, fun x => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | pos
  · refine (Finset.sum_eq_zero fun q hq => ?_).le.trans (Nat.zero_le _)
    obtain ⟨z, -, small⟩ := mem_smallQueries.1 hq
    exact absurd (Nat.two_pow_pos _) small
  have ne : x ^ 6 ≠ 0 := (Nat.pow_pos pos).ne'
  obtain ⟨U, below, small⟩ : ∃ U, 2 ^ U ≤ x ^ 6 ∧ ∀ τ : Shape, ¬τ.Large x → τ.u ≤ U :=
    ⟨(x ^ 6).log2, Nat.log2_self_le ne, fun τ h => (Nat.le_log2 ne).2 (not_lt.1 h)⟩
  have card : (smallQueries x).card ≤ U ^ 4 * 2 ^ U := by
    refine le_trans ?_ (card_circuitsUpTo_le U)
    refine le_trans (Finset.card_le_card fun q hq => ?_) (Finset.card_image_le (f := Query.garble))
    obtain ⟨z, rfl, h⟩ := mem_smallQueries.1 hq
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, mem_shapesUpTo.2 (small _ h), mem_circuitsOf.2 rfl⟩)
  have each : ∀ q ∈ smallQueries x, q.length ≤ 4 * U := fun q hq => by
    obtain ⟨z, rfl, h⟩ := mem_smallQueries.1 hq
    exact Nat.mul_le_mul_left 4 (small _ h)
  have slow : U ^ 5 ≤ c * x := (Nat.pow_le_pow_iff_left (n := 6) (by decide)).1 <|
    calc (U ^ 5) ^ 6 = U ^ 30 := by ring
      _ ≤ c * 2 ^ U := hc U
      _ ≤ c ^ 6 * x ^ 6 := Nat.mul_le_mul (Nat.le_self_pow (by decide) c) below
      _ = (c * x) ^ 6 := by ring
  calc ∑ q ∈ smallQueries x, q.length ≤ ∑ _q ∈ smallQueries x, 4 * U := Finset.sum_le_sum each
    _ = (smallQueries x).card * (4 * U) := by simp
    _ ≤ U ^ 4 * x ^ 6 * (4 * U) := Nat.mul_le_mul_right _ (card.trans (Nat.mul_le_mul_left _ below))
    _ = 4 * x ^ 6 * U ^ 5 := by ring
    _ ≤ 4 * x ^ 6 * (c * x) := Nat.mul_le_mul_left _ slow
    _ = 4 * c * x ^ 7 := by ring

end Garbling
