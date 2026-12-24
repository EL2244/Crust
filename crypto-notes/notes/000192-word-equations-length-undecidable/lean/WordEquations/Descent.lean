import WordEquations.ThreeBorders

/-!
# Descent and a cubic form (Section 4)

A single admissible triple may follow any path of the Euclidean algorithm, and may stop while it is still large. Three
linked triples P, P', P'' hold each other to one path: they keep applying S until all their entries are O(m). The cubic
form N is invariant under S, so N(P) = O(m³), however large P is.
-/

namespace WordEquations

variable {m : ℤ} {P : Triple}

/-! ## Linked triples -/

/-- The triple P'. -/
def link₁ (P : Triple) : Triple := P + S (S P)

/-- The triple P''. -/
def link₂ (P : Triple) : Triple := S P + S (S P)

theorem link₁_eq (P : Triple) : link₁ P = ![P 0 + P 2, P 0 - P 2, 2 * P 1 + P 2 - P 0] := by
  ext i; fin_cases i <;> simp [link₁, S_apply, -Matrix.add_cons] <;> omega

theorem link₂_eq (P : Triple) : link₂ P = ![P 1 + P 2, P 0 - P 1, P 1 - P 2] := by
  ext i; fin_cases i <;> simp [link₂, S_apply] <;> omega

/-- The links are polynomials in S, and so they commute with it. -/
theorem link₁_commute : Function.Commute link₁ S := fun P => by simp only [link₁, map_add]

theorem link₂_commute : Function.Commute link₂ S := fun P => by simp only [link₂, map_add]

/-- The triples P, P' and P'' all have the property `good`. -/
def Linked (good : Triple → Prop) (P : Triple) : Prop := good P ∧ good (link₁ P) ∧ good (link₂ P)

/-! ## Descent -/

/-- What the proof uses about the first entries c₀, c₁, c₂, … of the sequence P, P', P'', SP, SP', SP'', …, whose member
Tⱼ is the triple (cⱼ, cⱼ₊₃, cⱼ₊₆). The last two properties are (4.4): a difference of entries of one triple is an entry
of a later triple, or twice such an entry. -/
structure Interleaved (c : ℕ → ℤ) : Prop where
  step : ∀ j, c (j + 9) = c j - c (j + 3) - c (j + 6)
  first_sub_second : ∀ j, c j - c (j + 3) = c (j + 5) ∨ c j - c (j + 3) = 2 * c (j + 5)
  first_sub_third : ∀ j, c j - c (j + 6) = c (j + 4) ∨ c j - c (j + 6) = 2 * c (j + 4)

namespace Interleaved

variable {c : ℕ → ℤ} (hc : Interleaved c)
include hc

/-- The terms cannot all be positive, since then c₀ > c₃ > c₆ > ⋯. -/
theorem exists_nonpos : ∃ j, c j ≤ 0 := by
  by_contra! pos
  have falls (k : ℕ) : c (3 * k) ≤ c 0 - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc.first_sub_second (3 * k)
      have := pos (3 * k + 5)
      rw [Nat.mul_succ]
      omega
  have := falls (c 0).toNat
  have := pos (3 * (c 0).toNat)
  omega

/-- The triple Tⱼ takes its step to Tⱼ₊₃, unless the new entry is below `m`. -/
theorem next {j : ℕ} (h : Admissible m ![c j, c (j + 3), c (j + 6)]) (large : m ≤ c (j + 9)) :
    Admissible m ![c (j + 3), c (j + 6), c (j + 9)] :=
  hc.step j ▸ h.subtract (hc.step j ▸ large)

/-- If the next two triples have positive entries, then the first entry of Tⱼ is its largest. So the new entry is above
`-m`. -/
theorem not_forbidden {j : ℕ} (h : Admissible m ![c j, c (j + 3), c (j + 6)]) (h₄ : 0 < c (j + 4))
    (h₅ : 0 < c (j + 5)) : -m < c (j + 9) :=
  hc.step j ▸ h.largest (by have := hc.first_sub_second j; omega) (by have := hc.first_sub_third j; omega)

/-- Sooner or later, one of three consecutive admissible triples stops. -/
theorem exists_stop (start : ∀ i < 3, Admissible m ![c i, c (i + 3), c (i + 6)]) :
    ∃ j, (∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)]) ∧ c (j + 9) < m := by
  by_contra! never
  have forever (j) : ∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)] := by
    induction j with
    | zero => simpa using start
    | succ j ih => exact fun
      | 0, _ => ih 1 (by omega)
      | 1, _ => ih 2 (by omega)
      | 2, _ => hc.next (ih 0 (by omega)) (never j ih)
  obtain ⟨j, nonpos⟩ := hc.exists_nonpos
  have h := forever j 0 (by omega)
  exact absurd (h.1.trans (h.le_entry 0)) (by simp; omega)

/-- **No triple stops while it is large.** If Tⱼ stops, then the new entries of Tⱼ₊₁ and Tⱼ₊₂ are small too. These are
Steps 1 to 3 of the paper's proof, with h = j + 9. -/
theorem small_at_stop {j : ℕ} (h : ∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)])
    (stop : c (j + 9) < m) : |c (j + 9)| < m ∧ |c (j + 10)| < 3 * m ∧ |c (j + 11)| < 11 * m := by
  have T₀ : Admissible m ![c j, c (j + 3), c (j + 6)] := h 0 (by omega)
  have T₁ : Admissible m ![c (j + 1), c (j + 4), c (j + 7)] := h 1 (by omega)
  have T₂ : Admissible m ![c (j + 2), c (j + 5), c (j + 8)] := h 2 (by omega)
  have pos {P} (h : Admissible m P) (i) : 0 < P i := h.1.trans (h.le_entry i)
  -- Step 1: no new entry is badly negative.
  have above₀ : -m < c (j + 9) := hc.not_forbidden T₀ (pos T₁ 1) (pos T₂ 1)
  have above₁ : -m < c (j + 10) := hc.not_forbidden T₁ (pos T₂ 1) (pos T₀ 2)
  have above₂ : -m < c (j + 11) := hc.not_forbidden T₂ (pos T₀ 2) (pos T₁ 2)
  -- Step 2: if Tⱼ₊₁ takes its step, the first two entries of the result are nearly equal, and the third is smaller.
  have below₁ : c (j + 10) < 3 * m := by
    by_contra large
    have T₄ : Admissible m ![c (j + 4), c (j + 7), c (j + 10)] := hc.next T₁ (show m ≤ c (j + 10) by omega)
    have close := hc.first_sub_second (j + 4)
    have smaller := hc.first_sub_third (j + 4)
    have : 0 < c (j + 8) := pos T₂ 2
    have := T₄.one_dominates
    simp only [Nat.add_assoc, Nat.reduceAdd] at close smaller
    omega
  -- Step 3: if Tⱼ₊₂ takes its step, all three entries of the result are nearly equal.
  have below₂ : c (j + 11) < 11 * m := by
    by_contra large
    have T₅ : Admissible m ![c (j + 5), c (j + 8), c (j + 11)] := hc.next T₂ (show m ≤ c (j + 11) by omega)
    have close := hc.first_sub_second (j + 5)
    have close' := hc.first_sub_third (j + 5)
    have := T₅.one_dominates
    simp only [Nat.add_assoc, Nat.reduceAdd] at close close'
    omega
  simp only [abs_lt]
  omega

end Interleaved

/-- The first entries of the sequence (4.2): P, P', P'', SP, SP', SP'', … -/
def firstEntries (P : Triple) : ℕ → ℤ
  | 0 => P 0
  | 1 => link₁ P 0
  | 2 => link₂ P 0
  | j + 3 => firstEntries (S P) j

/-- This is checked for j = 0, 1, 2, and passes from `j` to `j + 3` because it holds for every `P`. -/
theorem interleaved_firstEntries (P : Triple) : Interleaved (firstEntries P) := by
  constructor <;> intro j <;> induction P, j using firstEntries.induct
  any_goals assumption
  all_goals simp [firstEntries, link₁_eq, link₂_eq, S_apply] <;> omega

/-- Any three consecutive terms determine some SᵏP, by combinations with coefficients 0 and ±1. -/
theorem exists_iterate_le (P : Triple) (h : ℕ) :
    ∃ k, ∀ i, |(S^[k] P) i| ≤ |firstEntries P h| + |firstEntries P (h + 1)| + |firstEntries P (h + 2)| := by
  induction P, h using firstEntries.induct with
  | case4 P j ih => exact ih.elim fun k hk => ⟨k + 1, hk⟩
  | _ P =>
    refine ⟨0, ?_⟩
    simp [Fin.forall_fin_succ, firstEntries, link₁_eq, link₂_eq, S_apply]
    simp only [abs_eq_max_neg]
    omega

/-- **Proposition 4.1.** Three linked admissible triples descend until they are small. -/
theorem descent (h : Linked (Admissible m) P) : ∃ k, ∀ i, |(S^[k] P) i| < 15 * m := by
  have start : ∀ i < 3, Admissible m ![firstEntries P i, firstEntries P (i + 3), firstEntries P (i + 6)] := by
    have entries (Q : Triple) : ![Q 0, S Q 0, S (S Q) 0] = Q := by ext i; fin_cases i <;> rfl
    intro i hi
    interval_cases i <;> simp only [firstEntries, link₁_commute _, link₂_commute _, entries]
    exacts [h.1, h.2.1, h.2.2]
  obtain ⟨j, admissible, stop⟩ := (interleaved_firstEntries P).exists_stop start
  obtain ⟨h₀, h₁, h₂⟩ := (interleaved_firstEntries P).small_at_stop admissible stop
  obtain ⟨k, hk⟩ := exists_iterate_le P (j + 9)
  exact ⟨k, fun i => (hk i).trans_lt ((add_lt_add (add_lt_add h₀ h₁) h₂).trans_eq (by ring))⟩

/-! ## The cubic form -/

/-- The cubic form N(P) = det(S²P, SP, P). -/
def N (P : Triple) : ℤ := (Matrix.of ![S (S P), S P, P]).det

/-- Equation (4.5). -/
theorem N_eq (P : Triple) : N P =
    let x := P 0; let y := P 1; let z := P 2
    x ^ 3 + 2 * y ^ 3 + z ^ 3 - 2 * x ^ 2 * y - x ^ 2 * z + 2 * y ^ 2 * z + x * z ^ 2 + 2 * y * z ^ 2
      - 2 * x * y * z := by
  simp [N, Matrix.det_fin_three, S_apply]
  ring

/-- The form is invariant under S. -/
theorem N_S (P : Triple) : N (S P) = N P := by
  simp [N_eq, S_apply]
  ring

theorem N_iterate (k : ℕ) (P : Triple) : N (S^[k] P) = N P :=
  congrFun (Function.iterate_invariant (g := N) (funext N_S) k) P

/-- The absolute values of the coefficients of N sum to 14. -/
theorem abs_N_le {M : ℤ} (h : ∀ i, |P i| ≤ M) : |N P| ≤ 14 * M ^ 3 := by
  have term (i j k) : -M ^ 3 ≤ P i * P j * P k ∧ P i * P j * P k ≤ M ^ 3 := by
    have nonneg := (abs_nonneg _).trans (h 0)
    rw [← abs_le, abs_mul, abs_mul, show M ^ 3 = M * M * M by ring]
    gcongr <;> apply h
  rw [N_eq, abs_le]
  constructor <;> linarith [term 0 0 0, term 1 1 1, term 2 2 2, term 0 0 1, term 0 0 2, term 1 1 2, term 0 2 2,
    term 1 2 2, term 0 1 2]

/-- **Corollary 4.2.** Linked admissible triples lie in the horn N(P) = O(m³). -/
theorem horn (h : Linked (Admissible m) P) : |N P| < 5 * 10 ^ 4 * m ^ 3 := by
  obtain ⟨k, small⟩ := descent h
  have pos : 0 < m ^ 3 := pow_pos h.1.1 3
  calc |N P| = |N (S^[k] P)| := by rw [N_iterate]
    _ ≤ 14 * (15 * m) ^ 3 := abs_N_le fun i => (small i).le
    _ < 5 * 10 ^ 4 * m ^ 3 := by linarith

end WordEquations
