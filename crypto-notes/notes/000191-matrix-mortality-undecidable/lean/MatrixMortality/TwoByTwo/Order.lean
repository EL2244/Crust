import MatrixMortality.TwoByTwo.Ties

/-!
# Arbitrary products (Section 5.4)

A sequence of edges that is not a path falls into paths with stray wrappers between them. At a prime that is good for
all these paths, the number then alternates between units and nonzero nonunits, and never returns to 0. There is such a
prime, because the prime 2 counts the switches and allows only three.
-/

namespace MatrixMortality.TwoByTwo

open Complexity Matrix Finset

variable {M : CounterMachine 2} {s t : Vertex M} {e : Edge (Vertex M) Move} {π l : List (Edge (Vertex M) Move)}
  {j : Fin 4} {x : ℚ} {N σ : ℕ}

/-! ## Ping-pong -/

/-- The units at `p`, as points of the projective line. -/
def unitsAt (p : ℕ) [Fact p.Prime] : Set (OnePoint ℚ) := (↑) '' {x | ν p x = 0}

/-- The other rational numbers, among them 0. -/
def nonunitsAt (p : ℕ) [Fact p.Prime] : Set (OnePoint ℚ) := (↑) '' {x | ν p x ≠ 0}

theorem nonzero_nonunit {p : ℕ} [Fact p.Prime] {k : ℤ} (h : ν p x = k) (ne : k ≠ 0) : ↑x ∈ nonunitsAt p \ {origin} :=
  ⟨⟨x, by simpa [h], rfl⟩, by simpa using (ν p).ne_top_iff.1 (h ▸ WithTop.coe_ne_top)⟩

/-- **Lemma 5.6(a).** If `0 < |d| ≤ m`, then `U_d` sends every nonunit to a unit. -/
theorem Choices.ping (C : Choices M) {d : ℤ} (ne : d ≠ 0) (small : |d| ≤ C.m) :
    Set.MapsTo (U d • ·) (nonunitsAt (C.p j)) (unitsAt (C.p j)) := by
  rintro _ ⟨x, nonunit, rfl⟩
  -- For units `a` and `b`, the valuation of `a x + b` does not depend on them.
  have same {a b} (ha : ν (C.p j) a = 0) (hb : ν (C.p j) b = 0) : ν (C.p j) (a * x + b) = min (ν (C.p j) x) 0 := by
    rw [AddValuation.map_add_of_distinct_val _ (by simpa [ha, hb]), AddValuation.map_mul, ha, hb, zero_add]
  have finite : min (ν (C.p j) x) 0 ≠ ⊤ := by simp
  have := abs_le.1 small
  have := C.large j
  have unit (a : ℤ) (h : a = 1 - 16 * d ∨ a = 16 * d ∨ a = -16 * d ∨ a = 1 + 16 * d) : ν (C.p j) a = 0 :=
    ν_of_abs_lt (by omega) (abs_lt.2 (by omega))
  have numerator := same (unit (1 - 16 * d) (by simp)) (unit (16 * d) (by simp))
  have denominator := same (unit (-16 * d) (by simp)) (unit (1 + 16 * d) (by simp))
  push_cast at numerator denominator
  have nonzero := (ν _).ne_top_iff.1 (denominator.trans_ne finite)
  refine ⟨((1 - 16 * d) * x + 16 * d) / (-16 * d * x + (1 + 16 * d)), ?_,
    ((OnePoint.smul_some_eq_ite (g := U d) (k := x)).trans (ite_eq_right nonzero)).symm⟩
  rw [Set.mem_ofPred_eq, AddValuation.map_div, numerator, denominator]
  exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top finite

/-- So a stray wrapper sends every nonunit to a unit. -/
theorem Choices.ping_stray (C : Choices M) (ne : t ≠ s) :
    Set.MapsTo (U (C.number t - C.number s) • ·) (nonunitsAt (C.p j)) (unitsAt (C.p j)) := by
  have := C.number_injective.ne ne
  have := C.number_le s
  have := C.number_le t
  exact C.ping (by omega) (abs_le.2 (by omega))

/-- A nonempty path within one phase moves onward. -/
theorem onward_displacement (h : IsPath (Steady M) s π t) (nonempty : π ≠ []) (same : s.phase = t.phase) :
    Onward t.phase (displacement π) := by
  induction h with
  | nil => contradiction
  | @cons e π t he rest ih =>
    have := phase_add_switches rest
    obtain ⟨stays, onward⟩ := he.2.resolve_left (by omega)
    rw [same] at stays onward
    by_cases empty : π = []
    · simpa [empty] using onward
    · exact onward.add (ih empty stays)

namespace Choices

variable (C : Choices M)

/-- **Lemma 5.6(b).** At a good index, a path sends 0 to a nonunit, and every unit to a nonzero nonunit. -/
theorem pong (h : IsPath (Steady M) s π t) (nonempty : π ≠ []) (good : C.Good π j) :
    C.unwrapped s π t • origin ∈ nonunitsAt (C.p j) ∧
      Set.MapsTo (C.unwrapped s π t • ·) (unitsAt (C.p j)) (nonunitsAt (C.p j) \ {origin}) := by
  have := phase_add_switches h
  have := t.phase_le
  have moves : s.phase = t.phase → height j (displacement π) ≠ 0 :=
    fun same => (onward_displacement h nonempty same).height_ne_zero j
  -- Modulo 8, the multiplier has the valuation 0, 1, 2 or 3, and the constant term is zero or has 4, 5, 6 or 7.
  have main {x} (unit : ν (C.p j) x = 0) : ν (C.p j) (C.κ t.phase * C.μ (displacement π) / C.κ s.phase * x) =
      (4 + t.phase + 8 * height j (displacement π) - (4 + s.phase) : ℤ) := by simp [unit, ν_κ, ν_μ]
  simp only [C.unwrapped_path h, unitsAt, Set.mapsTo_image_iff, Function.comp_def, affine_smul, mul_zero, zero_add]
  rcases good with balanced | ⟨k, hk⟩
  · simp only [show marks 0 π = 0 from balanced, map_zero, mul_zero, add_zero]
    exact ⟨⟨0, by simp⟩, fun x unit => nonzero_nonunit (main unit) (by omega)⟩
  · have constant : ν (C.p j) (C.κ t.phase * C.μ (displacement π) * C.value (marks 0 π)) =
        (4 + t.phase + 8 * height j (displacement π) + 8 * k : ℤ) := by simp [hk, ν_κ, ν_μ]
    exact ⟨(nonzero_nonunit constant (by omega)).1,
      fun x unit => nonzero_nonunit (ν_add_of_ne (main unit) constant (by omega)) (by omega)⟩

/-- Except at one index for each switch, any sequence of edges sends every unit to a nonzero nonunit. -/
theorem rally (h : Cut (Steady M) s l t) : ∃ bad : Finset (Fin 4), #bad ≤ switches l ∧ ∀ j ∉ bad,
    Set.MapsTo (C.unwrapped s l t • ·) (unitsAt (C.p j)) (nonunitsAt (C.p j) \ {origin}) := by
  induction h with
  | path path nonempty =>
    obtain ⟨bad, few, good⟩ := C.few_not_good path
    exact ⟨bad, few, fun j hj => (C.pong path nonempty (good j hj)).2⟩
  | @jump s t s' t' π l path nonempty ne _ ih =>
    obtain ⟨bad, few, good⟩ := C.few_not_good path
    obtain ⟨bad', few', rest⟩ := ih
    refine ⟨bad ∪ bad', (card_union_le ..).trans (by rw [switches_append]; omega), fun j hj x unit => ?_⟩
    rw [notMem_union] at hj
    simp only [C.unwrapped_append t s', mul_smul]
    exact rest j hj.2 (C.ping_stray ne ((C.pong path nonempty (good j hj.1)).2 unit).1)

/-- A sequence of edges with at most three switches can fix 0 only if it is a path. -/
theorem isPath_of_fixes_zero (h : Cut (Steady M) s l t) (three : switches l ≤ 3)
    (fixes : C.unwrapped s l t • origin = origin) : IsPath (Steady M) s l t := by
  cases h with
  | path path _ => exact path
  | @jump _ t₁ s' _ π l path nonempty ne rest =>
    obtain ⟨bad, few, good⟩ := C.few_not_good path
    obtain ⟨bad', few', rest⟩ := C.rally rest
    rw [switches_append] at three
    obtain ⟨j, hj⟩ := exists_index_notMem ((card_union_le bad bad').trans (by omega))
    rw [notMem_union] at hj
    simp only [C.unwrapped_append t₁ s', mul_smul] at fixes
    exact ((rest j hj.2 (C.ping_stray ne (C.pong path nonempty (good j hj.1)).1)).2 fixes).elim

end Choices

/-! ## The prime 2 counts the switches -/

/-- `2^σ w ≡ (8, 2^σ)` modulo 16, in the ring of rational numbers with odd denominator. -/
def Counts (σ : ℕ) (w : Fin 2 → ℚ) : Prop := ν 2 (2 ^ σ * w 0) = 3 ∧ 4 ≤ ν 2 (2 ^ σ * w 1 - 2 ^ σ)

variable {w : Fin 2 → ℚ} {a b : ℚ}

theorem ν_two_pow (σ : ℕ) : ν 2 (2 ^ σ) = σ := by exact_mod_cast ν_prime_zpow (p := 2) Nat.prime_two σ

/-- A multiple of 16 stays one when it is multiplied by a number with odd denominator. -/
theorem four_le_ν_mul (ha : 4 ≤ ν 2 a) (hb : 0 ≤ ν 2 b) : 4 ≤ ν 2 (a * b) :=
  (ν 2).map_mul a b ▸ le_add_of_le_of_nonneg ha hb

theorem four_le_ν_sixteen_mul (c : ℤ) : 4 ≤ ν 2 (16 * c) :=
  four_le_ν_mul (by exact_mod_cast (ν_two_pow 4).ge) (ν_intCast_nonneg c)

/-- Adding a multiple of 16 does not change the residue 8. -/
theorem ν_add_eq_three (ha : ν 2 a = 3) (hb : 4 ≤ ν 2 b) : ν 2 (a + b) = 3 :=
  ((ν 2).map_add_eq_of_lt_left (lt_of_lt_of_le (by rw [ha]; decide) hb)).trans ha

theorem Counts.integral (h : Counts σ w) : 0 ≤ ν 2 (2 ^ σ * w 1) := by
  rw [← sub_add_cancel (2 ^ σ * w 1) (2 ^ σ)]
  exact (ν 2).map_le_add (le_trans (by decide) h.2) (by simp [ν_two_pow, -AddValuation.map_pow])

/-- A wrapper is congruent to the identity. -/
theorem Counts.wrap (h : Counts σ w) (s : ℤ) : Counts σ (U s • w) := by
  have error := four_le_ν_mul (four_le_ν_sixteen_mul s) ((ν 2).map_le_sub h.integral (le_trans (by decide) h.1.ge))
  exact ⟨.trans (congrArg _ (by simp [val_U]; ring)) (ν_add_eq_three h.1 error),
    ((ν 2).map_le_add h.2 error).trans_eq (congrArg _ (by simp [val_U]; ring))⟩

theorem Counts.unwrap (h : Counts σ w) (s : ℤ) : Counts σ ((U s)⁻¹ • w) := U_neg s ▸ h.wrap (-s)

/-- An affine map counts the factors 2 that it divides out, if 16 divides its constant term. -/
theorem Counts.affine {d : ℕ} {ne : a ≠ 0} (h : Counts σ w) (ha : d + ν 2 a = 0) (hb : 4 ≤ ν 2 b) :
    Counts (σ + d) (affine a b ne • w) := by
  have power : 0 ≤ ν 2 (2 ^ d) := by simp [ν_two_pow, -AddValuation.map_pow]
  have main : ν 2 (2 ^ d * a * (2 ^ σ * w 0)) = 3 := by rw [(ν 2).map_mul, h.1, (ν 2).map_mul, ν_two_pow, ha, zero_add]
  exact ⟨.trans (congrArg _ (by simp; ring)) (ν_add_eq_three main (four_le_ν_mul (four_le_ν_mul hb power) h.integral)),
    (four_le_ν_mul h.2 power).trans_eq (congrArg _ (by simp; ring))⟩

/-- `8 + 2^σ · odd` vanishes modulo 16 only for `σ = 3`. -/
theorem Counts.eq_three (h : Counts σ w) (ha : ν 2 a = 0) (hb : ν 2 b = 0) (zero : a * w 0 + b * w 1 = 0) : σ = 3 := by
  have val := ν_add_eq_three (a := a * (2 ^ σ * w 0)) (by rw [(ν 2).map_mul, ha, h.1, zero_add])
    (four_le_ν_mul h.2 hb.ge)
  have sum : a * (2 ^ σ * w 0) + (2 ^ σ * w 1 - 2 ^ σ) * b = -(b * 2 ^ σ) := by linear_combination 2 ^ σ * zero
  rw [sum, (ν 2).map_neg, (ν 2).map_mul, hb, zero_add, ν_two_pow] at val
  exact_mod_cast val

namespace Choices

variable (C : Choices M)

theorem counts_product (inner : ∀ e ∈ l, e ∈ Inner M) (h : Counts σ w) : Counts (σ + switches l) (C.product l • w) := by
  induction l generalizing σ w with
  | nil => rwa [product_nil, one_smul]
  | cons e l ih =>
    obtain ⟨he, rest⟩ := List.forall_mem_cons.1 inner
    obtain ⟨c, mark⟩ := sixteen_dvd_mark he
    have phases := switches_cons (inner_subset_steady he) []
    have := e.dst.phase_le
    rw [switches_nil] at phases
    have multiplier : switches [e] + ν 2 (C.κ e.dst.phase * C.μ e.label.step / C.κ e.src.phase) = 0 := by
      rw [(ν 2).map_div, (ν 2).map_mul, ν_two_κ, ν_two_κ, ν_two_μ, add_zero, ← WithTop.coe_natCast]
      exact congrArg WithTop.some (by lia)
    have constant : 4 ≤ ν 2 (C.κ e.dst.phase * e.label.mark) := by
      rw [mul_comm, mark, Int.cast_mul]
      exact four_le_ν_mul (four_le_ν_sixteen_mul c) (by rw [ν_two_κ, WithTop.coe_nonneg]; omega)
    have edge : Counts (σ + switches [e]) (C.A e • w) := by
      rw [A, mul_smul, mul_smul]
      exact ((h.unwrap _).affine multiplier constant).wrap _
    rw [product_cons, mul_smul, ← List.singleton_append, switches_append, ← add_assoc]
    exact ih rest edge

/-- **Lemma 5.7.** If `uᵀ W v = 0` for the product `W` of some inner edges, then exactly three of them are switches. -/
theorem switches_eq_three (inner : ∀ e ∈ l, e ∈ Inner M) (zero : C.u N ⬝ᵥ C.product l • C.v N = 0) :
    switches l = 3 := by
  have seventeen : ν 2 17 = 0 := ν_of_not_dvd (a := 17) (by decide)
  have start : Counts 0 (fun i => C.g (first M N) i 1) := by simp [Counts, g, first, ν_two_κ, seventeen]
  have final := (C.counts_product (w := C.v N) inner (start.wrap (C.number (initial M)))).unwrap (C.number .Left)
  replace zero : (C.g (last M N) • (U (C.number .Left))⁻¹ • C.product l • C.v N) 0 = 0 := by rwa [← mul_smul]
  generalize (U (C.number .Left))⁻¹ • C.product l • C.v N = w at final zero
  rw [GeneralLinearGroup.fin_two_smul] at zero
  simpa using final.eq_three (by simp [g, last, ν_two_μ]) (by simp [g, last, ν_two_κ]) zero

/-- **No other order can succeed.** If `uᵀ W v = 0` for the product `W` of some inner edges, then they are the inner
edges of a balanced complete path. -/
theorem balanced_of_form_eq_zero (pos : 0 < N) (inner : ∀ e ∈ l, e ∈ Inner M)
    (zero : C.u N ⬝ᵥ C.product l • C.v N = 0) : IsPath (Inner M) (initial M) l .Left ∧ Balanced (complete N l) := by
  have three : switches (complete N l) = 3 := by
    simpa [switches, complete, first, last] using C.switches_eq_three inner zero
  have cut : Cut (Steady M) (initial M) (complete N l) .Left := by
    simpa [complete, first, last] using cut_of_mem (List.cons_ne_nil _ _) (steady_of_mem_complete pos inner)
  rw [form_eq_zero_iff, P_mul_product_mul_Q] at zero
  have path := C.isPath_of_fixes_zero cut three.le zero
  refine ⟨?_, (C.fixes_zero_iff_balanced path).1 zero⟩
  obtain ⟨t, middle, rest⟩ := isPath_append.1 (isPath_cons.1 path).2.2
  obtain rfl := (isPath_cons.1 rest).2.1
  exact middle.of_mem inner

end Choices

end MatrixMortality.TwoByTwo
