import PermutedCodes.Tower.Series

/-!
# The Riemann–Roch space as the solutions of a linear system

We describe `L(D P∞)` without visiting the ramified places, by an idea of Leonard and Pellikaan. Every function `f` whose
only pole is at infinity is a combination of the monomials `m_k`, divided by a fixed denominator `δ`. Not all such fractions
are free of other poles, but those poles have bounded order. So if a high power `f ^ Q` is such a fraction as well, then `f`
has no other poles. When `Q` is a power of the size of `K`, the map `f ↦ f ^ Q` is linear, and the condition becomes a linear
relation:

    ∑ a_k · m_k ^ Q + ∑ b_k · δ ^ (Q - 1) m_k = 0,        f = (∑ a_k m_k) / δ.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Place

variable {K R S : Type} [Field K] [Ring R] [Ring S] {ℓ r D : ℕ}

/-! ## The system -/

/-- The monomial `m_k` in the coordinates `a`. -/
def monomialAt (ℓ : ℕ) (a : Fin (r + 1) → R) (k : ℕ) : R := mono ℓ (fun i => if h : i < r + 1 then a ⟨i, h⟩ else 0) r k

/-- The common denominator `δ`. -/
def denom (ℓ : ℕ) (a : Fin (r + 1) → R) : R := (a 0 ^ ℓ + a 0) ^ ℓ ^ (r + 1)

/-- The order of the pole of `δ` at infinity. -/
def denomOrder (ℓ r : ℕ) : ℕ := ℓ ^ (r + 1) * ℓ ^ (r + 1)

/-- The exponent `Q`. -/
def power (ℓ r : ℕ) : ℕ := ℓ ^ 2 * denomOrder ℓ r

/-- The indices of the unknowns `a_k` and `b_k`. -/
abbrev Unknown (ℓ r D : ℕ) := Fin (D + denomOrder ℓ r + 1) ⊕ Fin (power ℓ r * D + denomOrder ℓ r + 1)

/-- What each unknown multiplies in the relation. -/
def term (ℓ D : ℕ) (a : Fin (r + 1) → R) : Unknown ℓ r D → R
  | .inl k => monomialAt ℓ a k ^ power ℓ r
  | .inr k => denom ℓ a ^ (power ℓ r - 1) * monomialAt ℓ a k

/-- The numerator `∑ a_k m_k` of the function that a solution `v` stands for. -/
def numerator [Algebra K R] (v : Unknown ℓ r D → K) (a : Fin (r + 1) → R) : R := ∑ k, v (.inl k) • monomialAt ℓ a k

/-- A relation that respects products passes from the coordinates to the monomials. -/
theorem mono_rel {Rel : R → S → Prop} (one : Rel 1 1) (mul : ∀ {a b a' b'}, Rel a b → Rel a' b' → Rel (a * a') (b * b'))
    {x : ℕ → R} {y : ℕ → S} (h : ∀ i < r + 1, Rel (x i) (y i)) (k : ℕ) : Rel (mono ℓ x r k) (mono ℓ y r k) := by
  have pow {a b} (h : Rel a b) (n : ℕ) : Rel (a ^ n) (b ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => simpa only [pow_succ] using mul ih h
  induction r generalizing k with
  | zero => exact pow (h 0 one_pos) k
  | succ r ih => exact mul (ih (fun i hi => h i (by omega)) _) (pow (h _ (by omega)) _)

theorem map_term [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (a : Fin (r + 1) → R) (u : Unknown ℓ r D) :
    φ (term ℓ D a u) = term ℓ D (fun i => φ (a i)) u := by
  have (k : ℕ) : φ (monomialAt ℓ a k) = monomialAt ℓ (fun i => φ (a i)) k :=
    mono_rel (Rel := fun a b => φ a = b) (map_one φ) (by simp +contextual) (fun i hi => by simp only [dite_eq_left hi]) k
  cases u <;> simp [term, denom, this]

/-! ## Functions with one pole -/

section OnePole

variable {F : Type} [Field F] [Algebra K F] {P : Place K F} {f : F}

theorem mem_onePoint_iff {n : ℤ} :
    f ∈ riemannRoch (Finsupp.single P n) ↔ f ∈ P.atLeast (-n) ∧ ∀ P' ≠ P, f ∈ P'.atLeast 0 := by
  classical
  simp only [mem_riemannRoch, Finsupp.single_apply]
  refine ⟨fun h => ⟨by simpa using h P, fun P' ne => by simpa [ne.symm] using h P'⟩, fun h P' => ?_⟩
  split_ifs with eq
  exacts [eq ▸ h.1, h.2 P' (Ne.symm eq)]

/-- If `m k` has a pole of order exactly `k`, then a combination with a pole of order at most `n` uses only `m 0, …, m n`. -/
theorem exists_short_combination {m : ℕ → F} (hm : ∀ k, P.ord (m k) = -k) (span : f ∈ Submodule.span K (Set.range m))
    {n : ℕ} (hf : f ∈ P.atLeast (-n)) : ∃ c : ℕ → K, f = ∑ k : Fin (n + 1), c k • m k := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 span
  rw [Finsupp.sum_of_support_subset c (s := range (n + 1 + c.support.sup id))
    (fun k hk => mem_range.2 (by have : k ≤ c.support.sup id := le_sup (f := id) hk; omega)) _ (by simp)] at hc
  refine ⟨c, Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => c k • m k) _).symm⟩
  generalize c.support.sup id = extra at hc
  induction extra with
  | zero => exact hc.symm
  | succ j ih =>
    rw [← add_assoc, sum_range_succ] at hc
    have top : c (n + 1 + j) • m (n + 1 + j) ∈ P.atLeast (-(n + j)) := by
      rw [eq_sub_of_add_eq' hc]
      exact sub_mem (mem_of_le hf (by omega)) <| Submodule.sum_mem _ fun k hk =>
        Submodule.smul_mem _ _ (P.mem_of_le_ord (by have := mem_range.1 hk; have := hm k; omega))
    have zero : c (n + 1 + j) = 0 := by
      by_contra ne
      rw [P.mem_atLeast_of_nonpos (by omega), P.ord_smul ne, hm] at top
      omega
    exact ih (by simpa [zero] using hc)

end OnePole

/-! ## The poles of the monomials and of the denominator -/

namespace Level

variable (X : Level K ℓ r) {P : Place K X.F} {f : X.F}

theorem monomialAt_coords : monomialAt ℓ X.coords = mono ℓ X.x r :=
  funext <| mono_rel (Rel := Eq) rfl (by simp +contextual) fun _ hi => dite_eq_left hi

theorem first_mem (hP : P ≠ X.infinity) : X.x 0 ∈ P.atLeast 0 := P.mem_of_le_ord (X.ord_first_nonneg hP)

/-- The pole of `m_k` at infinity has order exactly `k`. -/
theorem ord_monomialAt (hℓ : 2 ≤ ℓ) (k : ℕ) : X.infinity.ord (monomialAt ℓ X.coords k) = -k := by
  suffices ∀ s ≤ r, mono ℓ X.x s k ≠ 0 ∧ X.infinity.ord (mono ℓ X.x s k) = -(k * ℓ ^ (r - s)) by
    simpa [monomialAt_coords] using (this r le_rfl).2
  intro s hs
  induction s generalizing k with
  | zero => exact ⟨pow_ne_zero _ (X.x_ne_zero hℓ hs), by simp [mono, X.ord_infinity 0 hs]⟩
  | succ s ih =>
    have ⟨ne, ord⟩ := ih (k / ℓ) (by omega)
    have ne' := pow_ne_zero (k % ℓ) (X.x_ne_zero hℓ hs)
    have digits : (ℓ : ℤ) * (k / ℓ : ℕ) + (k % ℓ : ℕ) = k := mod_cast Nat.div_add_mod k ℓ
    refine ⟨mul_ne_zero ne ne', ?_⟩
    rw [mono, X.infinity.ord_mul ne ne', ord, ord_pow, X.ord_infinity _ hs, show r - s = r - (s + 1) + 1 by omega]
    linear_combination -(ℓ : ℤ) ^ (r - (s + 1)) * digits

/-- Away from infinity, the poles of all the monomials have bounded order. -/
theorem monomialAt_mem (hℓ : 2 ≤ ℓ) (hP : P ≠ X.infinity) (k : ℕ) :
    monomialAt ℓ X.coords k ∈ P.atLeast (-denomOrder ℓ r) := by
  suffices ∀ s ≤ r, mono ℓ X.x s k ∈ P.atLeast (-(s * ℓ ^ (r + 1))) by
    refine X.monomialAt_coords ▸ mem_of_le (this r le_rfl) (neg_le_neg ?_)
    exact_mod_cast Nat.mul_le_mul_right (ℓ ^ (r + 1)) (r.le_succ.trans (Nat.lt_pow_self hℓ).le)
  intro s hs
  induction s generalizing k with
  | zero => simpa [mono] using Place.pow_mem (X.first_mem hP) k
  | succ s ih =>
    have pole := (le_deg (poles_nonneg (X.x (s + 1))) P).trans_eq (X.deg_poles _ hs)
    have mem : X.x (s + 1) ∈ P.atLeast (-ℓ ^ r) := P.mem_of_le_ord (by rw [poles_apply] at pole; omega)
    have digit : ((k % ℓ : ℕ) : ℤ) * ℓ ^ r ≤ ℓ ^ (r + 1) := by
      rw [pow_succ']
      exact_mod_cast Nat.mul_le_mul_right (ℓ ^ r) (Nat.mod_lt k (by omega : 0 < ℓ)).le
    exact mem_of_le (Place.mul_mem (ih _ (by omega)) (Place.pow_mem mem _)) (by rw [Nat.cast_succ]; linarith)

theorem ord_denom (hℓ : 2 ≤ ℓ) : X.infinity.ord (denom ℓ X.coords) = -denomOrder ℓ r := by
  have ord : X.infinity.ord (X.coords 0) = -ℓ ^ r := X.ord_infinity 0 r.zero_le
  have lt : (ℓ : ℤ) ^ r < ℓ ^ r * ℓ := mod_cast Nat.pow_lt_pow_succ hℓ
  have := (ord_add_of_mem (f := X.coords 0 ^ ℓ) (g := X.coords 0) (pow_ne_zero ℓ (X.x_ne_zero hℓ r.zero_le))
    (X.infinity.mem_of_le_ord (by rw [ord_pow, ord]; linarith))).2
  rw [denom, ord_pow, this, ord_pow, ord, denomOrder]
  push_cast
  ring

theorem denom_ne_zero (hℓ : 2 ≤ ℓ) : denom ℓ X.coords ≠ 0 :=
  X.infinity.ne_zero_of_ord_ne_zero (by simp [X.ord_denom hℓ, denomOrder, show ℓ ≠ 0 by omega])

/-- The zeros of `δ` have bounded order. -/
theorem ord_denom_le (hℓ : 2 ≤ ℓ) (hP : P ≠ X.infinity) : P.ord (denom ℓ X.coords) ≤ denomOrder ℓ r := by
  classical
  have mem : denom ℓ X.coords ∈ riemannRoch (Finsupp.single X.infinity (denomOrder ℓ r)) :=
    mem_onePoint_iff.2 ⟨X.infinity.mem_of_le_ord (X.ord_denom hℓ).ge, fun P hP =>
      P.ring.pow_mem (P.ring.add_mem _ _ (P.ring.pow_mem (X.first_mem hP) ℓ) (X.first_mem hP)) _⟩
  simpa [X.degree_infinity, Finsupp.single_apply, hP.symm] using ord_add_le_deg mem (X.denom_ne_zero hℓ) P

/-! ## The criterion -/

/-- Every function in `L(D P∞)` is a fraction with denominator `δ`. -/
theorem exists_numerator (hℓ : 2 ≤ ℓ) (hf : f ∈ riemannRoch (Finsupp.single X.infinity D)) :
    ∃ c : ℕ → K, denom ℓ X.coords * f = ∑ k : Fin (D + denomOrder ℓ r + 1), c k • monomialAt ℓ X.coords k :=
  have ⟨pole, regular⟩ := mem_onePoint_iff.1 hf
  exists_short_combination (X.ord_monomialAt hℓ) (X.monomialAt_coords ▸ X.denominator f regular)
    (mem_of_le (Place.mul_mem (X.infinity.mem_of_le_ord (X.ord_denom hℓ).ge) pole) (by omega))

/-- If `f ^ Q` is a fraction with denominator `δ`, then `f` has no pole away from infinity. -/
theorem regular_of_power (hℓ : 2 ≤ ℓ) {n : ℕ} {c : Fin n → K}
    (h : denom ℓ X.coords * f ^ power ℓ r + ∑ k, c k • monomialAt ℓ X.coords k = 0) (hP : P ≠ X.infinity) :
    f ∈ P.atLeast 0 := P.mem_atLeast.2 fun f0 => by
  have mem : denom ℓ X.coords * f ^ power ℓ r ∈ P.atLeast (-denomOrder ℓ r) := eq_neg_of_add_eq_zero_left h ▸
    neg_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (X.monomialAt_mem hℓ hP k))
  have low := le_ord mem (mul_ne_zero (X.denom_ne_zero hℓ) (pow_ne_zero _ f0))
  rw [P.ord_mul (X.denom_ne_zero hℓ) (pow_ne_zero _ f0), ord_pow] at low
  have large : 2 * denomOrder ℓ r < power ℓ r :=
    Nat.mul_lt_mul_of_pos_right (hℓ.trans_lt (by simpa using Nat.pow_lt_pow_succ (n := 1) hℓ))
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  by_contra pole
  have : power ℓ r * P.ord f ≤ power ℓ r * -1 := by gcongr; omega
  have := X.ord_denom_le hℓ hP
  omega

variable [Fintype K]

/-- The relation, in terms of the function `f` that `v` stands for. This is where `f ↦ f ^ Q` has to be linear. -/
theorem sum_term (card : Fintype.card K = ℓ ^ 2) {v : Unknown ℓ r D → K} (h : denom ℓ X.coords * f = numerator v X.coords) :
    ∑ u, v u • term ℓ D X.coords u = denom ℓ X.coords ^ (power ℓ r - 1) *
      (denom ℓ X.coords * f ^ power ℓ r + ∑ k, v (.inr k) • monomialAt ℓ X.coords k) := by
  have eq : power ℓ r = Fintype.card K ^ (r + 2) := by rw [card, power, denomOrder]; ring
  have linear := congrArg (FiniteField.frobeniusAlgHom K X.F ^ (r + 2)) h
  simp only [numerator, map_sum, map_smul] at linear
  simp only [FiniteField.frobeniusAlgHom_pow_apply, ← eq] at linear
  rw [mul_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (eq ▸ Nat.pow_pos Fintype.card_pos), ← mul_pow, linear]
  simp [Fintype.sum_sum_type, term, mul_sum]

/-- **The functions in `L(D P∞)` are those that come from solutions of the relation.** -/
theorem mem_riemannRoch_iff (hℓ : 2 ≤ ℓ) (card : Fintype.card K = ℓ ^ 2) :
    f ∈ riemannRoch (Finsupp.single X.infinity D) ↔
      ∃ v : Unknown ℓ r D → K, ∑ u, v u • term ℓ D X.coords u = 0 ∧ denom ℓ X.coords * f = numerator v X.coords := by
  constructor
  · intro hf
    have ⟨pole, regular⟩ := mem_onePoint_iff.1 hf
    obtain ⟨a, ha⟩ := X.exists_numerator hℓ hf
    obtain ⟨b, hb⟩ := X.exists_numerator (f := f ^ power ℓ r) (D := power ℓ r * D) hℓ <| mem_onePoint_iff.2
      ⟨by simpa using Place.pow_mem pole (power ℓ r), fun P hP => by simpa using Place.pow_mem (regular P hP) (power ℓ r)⟩
    let v : Unknown ℓ r D → K := Sum.elim (a ·) (-b ·)
    exact ⟨v, by rw [X.sum_term card (v := v) ha]; simp [v, hb], ha⟩
  · rintro ⟨v, relation, h⟩
    rw [X.sum_term card h, mul_eq_zero, or_iff_right (pow_ne_zero _ (X.denom_ne_zero hℓ))] at relation
    refine mem_onePoint_iff.2 ⟨X.infinity.mem_atLeast.2 fun f0 => ?_, fun P => X.regular_of_power hℓ relation⟩
    have mem : denom ℓ X.coords * f ∈ X.infinity.atLeast (-(D + denomOrder ℓ r)) := h ▸ Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (X.infinity.mem_of_le_ord (by rw [X.ord_monomialAt hℓ]; omega))
    have := le_ord mem (mul_ne_zero (X.denom_ne_zero hℓ) f0)
    rw [X.infinity.ord_mul (X.denom_ne_zero hℓ) f0, X.ord_denom hℓ] at this
    omega

end Level

end PermutedCodes.Tower
