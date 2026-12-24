import WordEquations.ThreeBorders.Half

/-!
# Three borders run a Euclidean algorithm (Section 3)

Take a word of length x + y + z − m with borders of lengths x − m, y − m and z − m that are followed by three distinct
letters. If x is the largest entry, then x − y − z > −m. If moreover x − y − z ≥ m, then the longest border is a word of
the same kind for the triple S(x, y, z) = (y, z, x − y − z). As in the paper, both facts are proved for a weaker
condition, the solvability of a regular system of six equations. Conversely, such words can be built by running the
algorithm backwards.

The paper's indices 1, 2, 3 are 0, 1, 2 here, and are read modulo 3.
-/

namespace WordEquations

open Function

/-- A triple of integers, written `![x, y, z]`. -/
abbrev Triple := Fin 3 → ℤ

/-- One step of the Euclidean algorithm. -/
def S : Triple ≃+ Triple where
  toFun P := ![P 1, P 2, P 0 - P 1 - P 2]
  invFun P := ![P 0 + P 1 + P 2, P 0, P 1]
  left_inv P := by ext i; fin_cases i <;> simp <;> omega
  right_inv P := by ext i; fin_cases i <;> simp <;> omega
  map_add' P Q := by ext i; fin_cases i <;> simp <;> omega

theorem S_apply (P : Triple) : S P = ![P 1, P 2, P 0 - P 1 - P 2] := rfl

theorem S_symm_apply (P : Triple) : S.symm P = ![P 0 + P 1 + P 2, P 0, P 1] := rfl

variable {α : Type} {a : Fin 3 → α} {m x y z : ℤ} {P : Triple}

/-! ## A regular system -/

/-- A solution of the system (3.2) with the lengths attached to `P`, in which Rᵢ = aᵢVᵢ. The lengths of the Rᵢ follow
from the equations. -/
structure BorderSystem (a : Fin 3 → α) (m : ℤ) (P : Triple) where
  (A B L V : Fin 3 → List α)
  eq_A : ∀ i, A i ++ a i :: V i = L (i + 1) ++ A (i + 1)
  eq_B : ∀ i, L i ++ B i = B (i + 1) ++ a (i + 1) :: V (i + 1)
  length_A : ∀ i, (A i).length = P i - m
  length_B : ∀ i, (B i).length = P i - m
  length_L : ∀ i, (L i).length = P (i + 1) + P (i + 2)

/-- **Definition 3.2.** The system has a solution, over some alphabet, with three distinct letters. The paper's standing
assumption m ≥ 1 is part of the definition. -/
def Admissible (m : ℤ) (P : Triple) : Prop :=
  1 ≤ m ∧ ∃ (α : Type) (a : Fin 3 → α), Injective a ∧ Nonempty (BorderSystem a m P)

/-- The nine lengths, written out. -/
theorem BorderSystem.lengths (s : BorderSystem a m ![x, y, z]) :
    (s.A 0).length = x - m ∧ (s.A 1).length = y - m ∧ (s.A 2).length = z - m ∧
    (s.B 0).length = x - m ∧ (s.B 1).length = y - m ∧ (s.B 2).length = z - m ∧
    (s.L 0).length = y + z ∧ (s.L 1).length = z + x ∧ (s.L 2).length = x + y :=
  ⟨s.length_A 0, s.length_A 1, s.length_A 2, s.length_B 0, s.length_B 1, s.length_B 2,
    s.length_L 0, s.length_L 1, s.length_L 2⟩

/-- The entries of an admissible triple are at least `m`. -/
theorem Admissible.le_entry (h : Admissible m P) (i : Fin 3) : m ≤ P i := by
  obtain ⟨_, _, _, _, ⟨s⟩⟩ := h
  have := s.length_A i
  omega

/-- The system is unchanged by a cyclic shift of the indices. -/
theorem Admissible.rotate (h : Admissible m ![x, y, z]) : Admissible m ![y, z, x] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have shift : ![y, z, x] = fun i => ![x, y, z] (i + 1) := by ext i; fin_cases i <;> rfl
  exact shift ▸ ⟨hm, α, fun i => a (i + 1), distinct.comp (add_left_injective 1), ⟨{
    A i := s.A (i + 1), B i := s.B (i + 1), L i := s.L (i + 1), V i := s.V (i + 1)
    eq_A _ := s.eq_A _, eq_B _ := s.eq_B _, length_A _ := s.length_A _, length_B _ := s.length_B _
    length_L i := add_right_comm i 1 2 ▸ s.length_L (i + 1) }⟩⟩

/-- It is also unchanged by the reflection that exchanges A with B and the last two indices. So admissibility does not
depend on the order of the entries. -/
theorem Admissible.reflect (h : Admissible m ![x, y, z]) : Admissible m ![x, z, y] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  exact ⟨hm, α, fun i => a (-i), distinct.comp neg_injective, ⟨{
    A i := s.B (-i), B i := s.A (-i), L i := s.L (-i), V i := s.V (-i)
    eq_A := fun | 0 => (s.eq_B 2).symm | 1 => (s.eq_B 1).symm | 2 => (s.eq_B 0).symm
    eq_B := fun | 0 => (s.eq_A 2).symm | 1 => (s.eq_A 1).symm | 2 => (s.eq_A 0).symm
    length_A := fun | 0 => s.length_B 0 | 1 => s.length_B 2 | 2 => s.length_B 1
    length_B := fun | 0 => s.length_A 0 | 1 => s.length_A 2 | 2 => s.length_A 1
    length_L := fun
      | 0 => (s.length_L 0).trans (add_comm ..)
      | 1 => (s.length_L 2).trans (add_comm ..)
      | 2 => (s.length_L 1).trans (add_comm ..) }⟩⟩

/-! ## The subtraction step -/

/-- Two borders that are followed by different letters have different lengths. -/
theorem Admissible.ne (h : Admissible m ![x, y, z]) : x ≠ y := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have lengths := s.lengths
  have h₀ : (s.L 2)[(s.B 0).length]? = some (a 0) := letter_after_prefix (u := s.B 0) (s.eq_B 2).symm (by omega)
  have h₁ : (s.L 2)[(s.A 1).length]? = some (a 1) := letter_after_prefix (x := s.L 2) (s.eq_A 1) (by omega)
  intro same
  rw [show (s.B 0).length = (s.A 1).length by omega, h₁] at h₀
  exact distinct.ne (by decide) (Option.some.inj h₀)

/-- The two halves of the system, when the first border is the longest. -/
theorem BorderSystem.halves (s : BorderSystem a m ![x, y, z]) (hm : 1 ≤ m) (hy : y < x) (hz : z < x) :
    Half (s.A 0) (s.A 1) (s.A 2) (s.B 1) (s.B 2) (s.L 0) (s.L 1) (a 0 :: s.V 0) (a 2 :: s.V 2) ∧
    Half (s.B 0) (s.B 2) (s.B 1) (s.A 2) (s.A 1) (s.L 0) (s.L 2) (a 0 :: s.V 0) (a 1 :: s.V 1) := by
  have lengths := s.lengths
  exact ⟨⟨s.eq_A 0, s.eq_A 2, (s.eq_B 1).symm, by omega⟩, ⟨(s.eq_B 2).symm, (s.eq_B 0).symm, s.eq_A 1, by omega⟩⟩

/-- **Lemma 3.3(a).** The largest entry is at least the sum of the other two, up to an error below `m`. -/
theorem Admissible.largest (h : Admissible m ![x, y, z]) (hy : y ≤ x) (hz : z ≤ x) : -m < x - y - z := by
  have ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  obtain ⟨half, reflected⟩ := s.halves hm (lt_of_le_of_ne hy h.ne.symm) (lt_of_le_of_ne hz h.rotate.rotate.ne)
  have lengths := s.lengths
  by_contra forbidden
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = y + z - x - m := ⟨(y + z - x - m).toNat, by omega⟩
  -- These two words differ in position `t`, although both are prefixes of `L 0`.
  have hB : (s.B 1)[t]? = some (a 2) := half.letter (by omega)
  have hA : (s.A 2)[t]? = some (a 1) := reflected.letter (by omega)
  have := half.lengths
  have := reflected.lengths
  rw [prefixes_agree reflected.second (by omega) (by omega)] at hB
  rw [prefixes_agree half.second (by omega) (by omega), hB] at hA
  exact distinct.ne (by decide) (Option.some.inj hA)

/-- Lemma 3.3(a), whichever entry is the largest. -/
theorem Admissible.one_dominates (h : Admissible m ![x, y, z]) :
    -m < x - y - z ∨ -m < y - z - x ∨ -m < z - x - y := by
  have := h.largest
  have := h.rotate.largest
  have := h.rotate.rotate.largest
  omega

/-- **Lemma 3.3(b).** If x − y − z ≥ m, then S(x, y, z) is admissible too. -/
theorem Admissible.subtract (h : Admissible m ![x, y, z]) (large : m ≤ x - y - z) :
    Admissible m ![y, z, x - y - z] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have lengths := s.lengths
  obtain ⟨half, reflected⟩ := s.halves hm (by omega) (by omega)
  -- Delete the last y + z letters of six of the words.
  obtain ⟨A₀, L₁, V₂, e₁, e₂, e₃, _⟩ := half.shorten (by omega)
  obtain ⟨B₀, L₂, V₁, e₄, e₅, e₆, _⟩ := reflected.shorten (by omega)
  exact Admissible.rotate ⟨hm, α, a, distinct, ⟨{
    A := ![A₀, s.A 1, s.A 2], B := ![B₀, s.B 1, s.B 2], L := ![s.L 0, L₁, L₂], V := ![s.V 0, V₁, V₂]
    eq_A := fun | 0 => e₁ | 1 => e₆ | 2 => e₂
    eq_B := fun | 0 => e₅.symm | 1 => e₃.symm | 2 => e₄.symm
    length_A := by simp [Fin.forall_fin_succ]; omega
    length_B := by simp [Fin.forall_fin_succ]; omega
    length_L := by simp [Fin.forall_fin_succ]; omega }⟩⟩

/-! ## Constructing admissible triples -/

/-- The word `W` has a suffix `U` of length `ℓ` such that `U a` is a prefix. -/
def HasBorder (W : List α) (ℓ : ℤ) (a : α) : Prop :=
  ∃ U : List α, U.length = ℓ ∧ U <:+ W ∧ U ++ [a] <+: W

/-- A border of a border is a border. -/
theorem HasBorder.trans {U W : List α} {ℓ : ℤ} {a b : α} (h : HasBorder U ℓ a) (border : U <:+ W ∧ U ++ [b] <+: W) :
    HasBorder W ℓ a :=
  let ⟨U', length, suffix, pre⟩ := h
  ⟨U', length, suffix.trans border.1, pre.trans ((List.prefix_append ..).trans border.2)⟩

/-- **Definition 3.1.** The word `W` has three borders, with the lengths attached to `P`, that are followed by distinct
letters. -/
def Realizes (W : List α) (m : ℤ) (P : Triple) : Prop :=
  W.length = P 0 + P 1 + P 2 - m ∧ ∃ a : Fin 3 → α, Injective a ∧ ∀ i, HasBorder W (P i - m) (a i)

/-- A realized triple is admissible: take Aᵢ and Bᵢ to be the border Uᵢ. -/
theorem Realizes.admissible {W : List α} (h : Realizes W m P) (hm : 1 ≤ m) : Admissible m P := by
  obtain ⟨total, a, distinct, borders⟩ := h
  have factor (i) : ∃ U L V : List α, U.length = P i - m ∧ L ++ U = W ∧ U ++ a i :: V = W :=
    let ⟨U, length, ⟨L, hL⟩, V, hV⟩ := borders i
    ⟨U, L, V, length, hL, by simpa using hV⟩
  choose U L V length hL hV using factor
  refine ⟨hm, α, a, distinct, ⟨U, U, L, V, by simp [hL, hV], by simp [hL, hV], length, length, fun i => ?_⟩⟩
  have : (L i).length + (U i).length = W.length := by rw [← hL i, List.length_append]
  have : P i + P (i + 1) + P (i + 2) = P 0 + P 1 + P 2 := by fin_cases i <;> simp <;> omega
  have := length i
  omega

/-- **Definition 3.4.** Each border fits twice, with a gap, into the next longer border or into the word. -/
def Nested (m : ℤ) (P : Triple) : Prop :=
  m ≤ P 2 ∧ 2 * P 2 - P 1 < m ∧ 2 * P 1 - P 0 < m ∧ P 0 - P 1 - P 2 < m

/-- The word `U a Z U` can have any length above `2|U|`. -/
theorem exists_word_with_border (U : List α) (a : α) (n : ℤ) (gap : 2 * U.length < n) :
    ∃ W : List α, W.length = n ∧ U <:+ W ∧ U ++ [a] <+: W :=
  ⟨U ++ [a] ++ List.replicate (n.toNat - 2 * U.length - 1) a ++ U, by simp; omega, ⟨_, rfl⟩,
    ⟨_, (List.append_assoc ..).symm⟩⟩

/-- A nested triple is realized by a word. -/
theorem Nested.realized (h : Nested m P) : ∃ W : List (Fin 3), Realizes W m P := by
  unfold Nested at h
  obtain ⟨U₂, l₂⟩ : ∃ U : List (Fin 3), U.length = P 2 - m := ⟨.replicate (P 2 - m).toNat 0, by simp; omega⟩
  obtain ⟨U₁, l₁, b₂⟩ := exists_word_with_border U₂ 2 (P 1 - m) (by omega)
  obtain ⟨U₀, l₀, b₁⟩ := exists_word_with_border U₁ 1 (P 0 - m) (by omega)
  obtain ⟨W, total, b₀⟩ := exists_word_with_border U₀ 0 (P 0 + P 1 + P 2 - m) (by omega)
  exact ⟨W, total, id, injective_id, fun
    | 0 => ⟨U₀, l₀, b₀⟩
    | 1 => .trans ⟨U₁, l₁, b₁⟩ b₀
    | 2 => .trans (.trans ⟨U₂, l₂, b₂⟩ b₁) b₀⟩

/-- The subtraction step can be undone, by overlapping two copies of a word along its third border. -/
theorem Realizes.undo {W : List α} (h : Realizes W m (S P)) : ∃ W' : List α, Realizes W' m P := by
  obtain ⟨total, a, distinct, borders⟩ := h
  obtain ⟨U, length, ⟨L, rfl⟩, pre⟩ := borders 2
  have border : L ++ U <:+ L ++ (L ++ U) ∧ L ++ U ++ [a 2] <+: L ++ (L ++ U) := ⟨⟨L, rfl⟩, by simpa using pre⟩
  simp [S_apply] at total length
  exact ⟨L ++ (L ++ U), by simp; omega, fun i => a (i + 2), distinct.comp (add_left_injective 2), fun
    | 0 => ⟨L ++ U, by simp; omega, border⟩
    | 1 => (borders 0).trans border
    | 2 => (borders 1).trans border⟩

/-- **Lemma 3.5.** If SᵏP is nested for some `k`, then x > y > z ≥ m. -/
theorem ordered_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Nested m (S^[k] P)) : P 1 < P 0 ∧ P 2 < P 1 ∧ m ≤ P 2 := by
  induction k generalizing P with
  | zero =>
    simp only [Function.iterate_zero_apply, Nested] at h
    omega
  | succ k ih =>
    have := ih h
    simp only [S_apply, Matrix.cons_val] at this
    omega

/-- **Lemma 3.5.** If SᵏP is nested for some `k`, then `P` is realized by a word. -/
theorem realized_of_nested_iterate {k : ℕ} (h : Nested m (S^[k] P)) : ∃ W : List (Fin 3), Realizes W m P := by
  induction k generalizing P with
  | zero => exact h.realized
  | succ k ih => exact (ih h).elim fun _ hW => hW.undo

/-- In particular, such a triple is admissible. -/
theorem admissible_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Nested m (S^[k] P)) : Admissible m P :=
  (realized_of_nested_iterate h).elim fun _ hW => hW.admissible hm

end WordEquations
