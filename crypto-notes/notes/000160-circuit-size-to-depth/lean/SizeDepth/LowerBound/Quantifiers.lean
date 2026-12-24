import SizeDepth.Definitions

/-! Lists of quantifiers over any alphabet, and how a quantifier over a letter is replaced by quantifiers over its bits. -/

namespace SizeDepth.Reduction

open Function

variable {α β V W I A : Type} {q : Bool} {p : α → Prop} {p' : β → Prop}

/-- `∀ x, p x` if `q` is true, and `∃ x, p x` otherwise. -/
def Quant : (q : Bool) → (p : α → Prop) → Prop
  | true, p => ∀ x, p x
  | false, p => ∃ x, p x

/-- Only the set of truth values matters. -/
theorem quant_congr_values (h : ∀ x, ∃ y, (p x ↔ p' y)) (h' : ∀ y, ∃ x, (p x ↔ p' y)) : Quant q p ↔ Quant q p' := by
  cases q
  · exact ⟨fun ⟨x, hx⟩ => (h x).imp fun _ e => e.1 hx, fun ⟨y, hy⟩ => (h' y).imp fun _ e => e.2 hy⟩
  · exact ⟨fun all y => (h' y).elim fun x e => e.1 (all x), fun all x => (h x).elim fun y e => e.2 (all y)⟩

theorem quant_quant (p : α → β → Prop) : (Quant q fun x => Quant q (p x)) ↔ Quant q fun z : α × β => p z.1 z.2 := by
  cases q <;> simp [Quant]

theorem quant_const (x₀ : α) {c : Prop} (h : ∀ x, p x ↔ c) : Quant q p ↔ c := by
  cases q
  · exact ⟨fun ⟨x, hx⟩ => (h x).1 hx, fun hc => ⟨x₀, (h x₀).2 hc⟩⟩
  · exact ⟨fun all => (h x₀).1 (all x₀), fun hc x => (h x).2 hc⟩

variable [DecidableEq V] [DecidableEq W]

/-- `P` with a list of quantifiers in front. The free variables have the values `a`. -/
def Quantified (P : (V → A) → Prop) : List (Bool × V) → (a : V → A) → Prop
  | [], a => P a
  | (q, v) :: rest, a => Quant q fun x => Quantified P rest (update a v x)

/-- `∃ a₀ ∀ a₁ ∃ a₂ …`, with `N` quantifiers. -/
def inTurns (N : ℕ) : List (Bool × ℕ) := (List.range N).map fun j => (decide (j % 2 = 1), j)

theorem holds_iff_quantified (matrix qs a) :
    QuantifiedFormula.Holds matrix qs a ↔ Quantified matrix.Holds qs a := by
  induction qs generalizing a with
  | nil => rfl
  | cons qv qs ih => obtain ⟨_ | _, v⟩ := qv <;> simp only [QuantifiedFormula.Holds, Quantified, Quant, ih]

variable {P : (V → A) → Prop}

theorem quantified_append (qs qs' : List (Bool × V)) : Quantified P (qs ++ qs') = Quantified (Quantified P qs') qs := by
  induction qs with
  | nil => rfl
  | cons qv qs ih => funext a; simp only [List.cons_append, Quantified, ih]

/-- Quantifiers of one kind make a single quantifier. -/
theorem quantified_block (vs : List V) (a : V → A) :
    Quantified P (vs.map (q, ·)) a ↔ Quant q fun b : V → A => P fun v => if v ∈ vs then b v else a v := by
  induction vs generalizing a with
  | nil => exact (quant_const a fun _ => by simp [Quantified]).symm
  | cons v vs ih =>
    simp only [List.map_cons, Quantified, ih]
    rw [quant_quant]
    refine quant_congr_values (fun z => ⟨fun w => if w ∈ vs then z.2 w else z.1, ?_⟩) fun b => ⟨(b v, b), ?_⟩ <;>
      refine iff_of_eq (congrArg P (funext fun w => ?_)) <;> simp only [update_apply, List.mem_cons] <;> grind

/-- The same for a table of which only the first `N` entries matter. -/
theorem quantified_range {P : (ℕ → A) → Prop} {N : ℕ} {a : ℕ → A} (h : ∀ b b', (∀ j < N, b j = b' j) → (P b ↔ P b')) :
    Quantified P ((List.range N).map (q, ·)) a ↔ Quant q P :=
  (quantified_block ..).trans <| iff_of_eq <| congrArg _ <| funext fun _ => propext <| h _ _ fun j hj => by simp [hj]

/-- Quantifiers on variables that do not matter can be dropped. -/
theorem quantified_idle {qs : List (Bool × V)} (h : ∀ qv ∈ qs, ∀ a x, P (update a qv.2 x) ↔ P a) (a : V → A) :
    Quantified P qs a ↔ P a := by
  induction qs generalizing a with
  | nil => rfl
  | cons qv qs ih =>
    rw [List.forall_mem_cons] at h
    exact quant_const (a qv.2) fun x => (ih h.2 _).trans (h.1 a x)

/-- Each quantifier on a variable `v` is replaced by quantifiers on the Boolean variables `name v i`. -/
def spellOut (name : V → I → W) (bits : List I) (qs : List (Bool × V)) : List (Bool × W) :=
  qs.flatMap fun qv => (bits.map (name qv.2)).map (qv.1, ·)

/-- Quantifying over the bits of a letter is the same as quantifying over the letter. -/
theorem quantified_spellOut {name : V → I → W} {bits : List I} {letter : (I → Bool) → A} {Φ : (W → Bool) → Prop}
    (distinct : ∀ v i v' i', name v i = name v' i' ↔ v = v' ∧ i = i') (all : ∀ i, i ∈ bits) (onto : Surjective letter)
    (qs : List (Bool × V)) (a : W → Bool)
    (h : ∀ b : W → Bool, (∀ w, (∀ v i, name v i ≠ w) → b w = a w) → (Φ b ↔ P fun v => letter fun i => b (name v i))) :
    Quantified Φ (spellOut name bits qs) a ↔ Quantified P qs fun v => letter fun i => a (name v i) := by
  classical
  induction qs generalizing a with
  | nil => exact h a fun _ _ => rfl
  | cons qv qs ih =>
    obtain ⟨q, v⟩ := qv
    have chosen (b : W → Bool) :
        (Quantified Φ (spellOut name bits qs) fun w => if w ∈ bits.map (name v) then b w else a w) ↔
          Quantified P qs (update (fun v => letter fun i => a (name v i)) v (letter fun i => b (name v i))) := by
      refine (ih _ fun c hc => h c fun w hw => by simp [hc w hw, hw]).trans (iff_of_eq (congrArg _ (funext fun v' => ?_)))
      by_cases same : v = v'
      · simp [same, distinct, all]
      · simp [update_apply, same, Ne.symm same, distinct]
    rw [spellOut, List.flatMap_cons, quantified_append, quantified_block]
    refine quant_congr_values (fun b => ⟨_, chosen b⟩) fun x => ?_
    obtain ⟨y, rfl⟩ := onto x
    exact ⟨fun w => decide (∃ i, name v i = w ∧ y i = true), (chosen _).trans (by simp [distinct])⟩

end SizeDepth.Reduction
