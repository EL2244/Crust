import PermutedCodes.FunctionField.Rational
import PermutedCodes.Tower.Genus
import PermutedCodes.Tower.Ramification

/-!
# Building the tower of Garcia and Stichtenoth

Level 0 is the rational function field. The next level adjoins a root of `lhs z = rhs (x r)`. The right side has a simple
pole at infinity, so the degree is `ℓ` and there is still a single place at infinity. Few places ramify, so the genus grows
by hardly more than the factor `ℓ`.
-/

noncomputable section

namespace PermutedCodes.Tower

open Place Polynomial Submodule

variable {K : Type} [Field K] {ℓ r : ℕ}

/-- Level 0 is `K(x)`. -/
theorem exists_level_zero : Nonempty (Level K ℓ 0) := by
  obtain ⟨infinity, rational, pole, genus, places, polynomials⟩ := rational_function_field K
  generalize (RatFunc.X : RatFunc K) = x at pole places polynomials
  have order (P : Place K (RatFunc K)) : max 0 (-P.ord x) = Finsupp.single infinity 1 P := DFunLike.congr_fun pole P
  have regular (P : Place K (RatFunc K)) (finite : P ≠ infinity) : x ∈ P.atLeast 0 :=
    P.mem_of_le_ord (by simpa [finite.symm] using order P)
  exact ⟨{
    F := RatFunc K
    infinity
    x := fun _ => x
    follows := nofun
    degree_infinity := rational
    poles_first := by rw [pole, pow_zero]
    ord_infinity := fun i _ => by have := order infinity; simp only [Finsupp.single_eq_same] at this; simp; omega
    deg_poles := fun _ _ => by simp [pole, rational]
    genus := by simpa using genus
    exists_place := fun a _ => by simpa using places (a 0)
    denominator := fun f hf => polynomials _ fun P finite =>
      mem_of_le (Place.mul_mem (Place.pow_mem (lhs_regular (regular P finite)) _) (hf P finite)) (by simp) }⟩

namespace Level

variable (L : Level K ℓ r) {F' : Type} [Field F'] [Algebra L.F F'] {z : F'} {i : ℕ}

/-- The coordinates of the next level: the old ones, and then `z`. -/
def extend (z : F') (i : ℕ) : F' := if i ≤ r then algebraMap L.F F' (L.x i) else z

theorem extend_old (hi : i ≤ r) : L.extend z i = algebraMap L.F F' (L.x i) := ite_eq_left hi

theorem extend_new : L.extend z (r + 1) = z := ite_eq_right (by omega)

/-- A claim about all the coordinates is checked on the old ones and on `z`. -/
theorem forall_extend {p : ℕ → F' → Prop} (old : ∀ i ≤ r, p i (algebraMap L.F F' (L.x i))) (new : p (r + 1) z) :
    ∀ i ≤ r + 1, p i (L.extend z i) := fun i hi => by
  rcases Nat.le_succ_iff.1 hi with le | rfl
  · rw [L.extend_old le]; exact old i le
  · rwa [L.extend_new]

theorem mono_extend {s : ℕ} (hs : s ≤ r) (k : ℕ) : mono ℓ (L.extend z) s k = algebraMap L.F F' (mono ℓ L.x s k) := by
  induction s generalizing k with
  | zero => rw [mono, mono, map_pow, L.extend_old hs]
  | succ s ih => rw [mono, mono, map_mul, map_pow, L.extend_old hs, ih (by omega)]

variable [Algebra K F'] [IsScalarTower K L.F F']

/-- An old monomial times a low power of `z` is a new monomial. -/
theorem mul_pow_mem_span {f : L.F} (hf : f ∈ span K (Set.range (mono ℓ L.x r))) (hi : i < ℓ) :
    algebraMap L.F F' f * z ^ i ∈ span K (Set.range (mono ℓ (L.extend z) (r + 1))) := by
  induction hf using span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    refine subset_span ⟨i + ℓ * k, ?_⟩
    rw [mono, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi,
      zero_add, L.mono_extend le_rfl, extend_new]
  | zero => simp
  | add _ _ _ _ hf hg => rw [map_add, add_mul]; exact Submodule.add_mem _ hf hg
  | smul a _ _ hf => rw [← Algebra.smul_def, smul_assoc, Algebra.smul_def _ (z ^ i)]; exact smul_mem _ a hf

variable [Fintype K] (hK : IsSquareField K ℓ)
include hK

/-- Away from infinity, the poles of the right side are cancelled by a power of `lhs (x 0)`. -/
theorem cancels_poles {P : Place K L.F} (finite : P ≠ L.infinity) :
    lhs ℓ (L.x 0) ^ ℓ ^ (r + 1) ∈ P.atLeast (-min 0 (P.ord (rhs ℓ (L.x r)))) := by
  have regular : 0 ≤ P.ord (lhs ℓ (L.x 0)) :=
    (P.mem_atLeast_of_nonpos le_rfl).1 (lhs_regular (P.mem_of_le_ord (L.ord_first_nonneg finite)))
  rcases regular.eq_or_lt with unit | zero
  · exact P.mem_of_le_ord (by simp [L.ord_rhs_of_unit hK unit.symm le_rfl, ← unit])
  have bound := le_deg (poles_nonneg (rhs ℓ (L.x r))) P
  rw [L.deg_poles_rhs hK le_rfl, poles_apply] at bound
  exact mem_of_le (Place.pow_mem (P.mem_of_le_ord (n := 1) zero) _) (by push_cast; omega)

variable [FiniteDimensional L.F F']

/-- The common denominator at the next level. One factor makes the coefficients in `z` regular, and a second writes them in
the old monomials. -/
theorem denominator_succ (hz : IsArtinSchreier ℓ (rhs ℓ (L.x r)) z) {f : F'}
    (hf : ∀ P ≠ L.infinity, ∀ (P' : Place K F') e, P'.Over P e → f ∈ P'.atLeast 0) :
    lhs ℓ (L.extend z 0) ^ ℓ ^ (r + 2) * f ∈ span K (Set.range (mono ℓ (L.extend z) (r + 1))) := by
  obtain ⟨p, hp, rfl⟩ := hz.spans f
  obtain ⟨k, hk⟩ : ∃ k, ℓ = 1 + (k + 1) := ⟨ℓ - 2, by have := hK.two_le; omega⟩
  rw [aeval_eq_sum_range, Finset.mul_sum, L.extend_old r.zero_le, ← map_lhs, ← map_pow]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases le_or_gt ℓ i with high | low
  · simp [mem_degreeLT_iff_coeff.1 hp i high]
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, show ℓ ^ (r + 2) = ℓ ^ (r + 1) * (1 + (k + 1)) by rw [← hk, pow_succ],
    pow_mul, pow_add _ 1, pow_one, pow_succ _ k, mul_assoc, mul_assoc]
  refine L.mul_pow_mem_span (L.denominator _ fun P finite => ?_) low
  have cancels := L.cancels_poles hK finite
  exact mem_of_le (Place.mul_mem (Place.pow_mem (mem_of_le (m := 0) cancels (by omega)) k)
    (Place.mul_mem cancels (hz.coeff_mem hK hp (hf P finite) i))) (by simp)

end Level

variable [Fintype K] (hK : IsSquareField K ℓ)
include hK

/-- From one level to the next. -/
theorem Level.exists_succ (L : Level K ℓ r) : Nonempty (Level K ℓ (r + 1)) := by
  have two := hK.two_le
  have pos (k : ℕ) : 0 < (ℓ : ℤ) ^ k := pow_pos (by omega) k
  have last : L.infinity.ord (L.x r) = -1 := by simpa using L.ord_infinity r le_rfl
  have simple : L.infinity.ord (rhs ℓ (L.x r)) = -1 := (ord_rhs_of_pole two (by omega)).trans last
  -- The new field, and its place at infinity.
  obtain ⟨F', _, _, _, z, root, small, artinSchreier⟩ := exists_root two (rhs ℓ (L.x r))
  let _ : Algebra K F' := ((algebraMap L.F F').comp (algebraMap K L.F)).toAlgebra
  have : IsScalarTower K L.F F' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, _⟩ := functionField_extension K L.F F'
  obtain ⟨degree, infinity, ramified, rational, only⟩ :=
    totally_ramified two root small simple L.degree_infinity L.poles_first (pos r)
  have hz := artinSchreier degree
  refine ⟨{ F := F', x := L.extend z, infinity, degree_infinity := rational, follows := ?follows,
            poles_first := ?poles_first, ord_infinity := ?ord_infinity, deg_poles := ?deg_poles, genus := ?genus,
            exists_place := ?exists_place, denominator := ?denominator }⟩
  case follows =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
    · rw [L.extend_old lt.le, L.extend_old lt]
      simpa [Follows] using congrArg (algebraMap L.F F') (L.follows i lt)
    · have ne : L.x i ^ (ℓ - 1) + 1 ≠ 0 := fun zero => by simp [rhs, zero] at simple
      rw [L.extend_old le_rfl, extend_new, Follows, ← lhs, root]
      simpa only [rhs, map_mul, map_add, map_pow, map_one] using
        congrArg (algebraMap L.F F') (div_mul_cancel₀ (L.x i ^ ℓ) ne)
  case poles_first => rw [L.extend_old r.zero_le, only, pow_succ']
  case ord_infinity =>
    refine L.forall_extend (p := fun i y => infinity.ord y = -(ℓ : ℤ) ^ (r + 1 - i)) (fun i hi => ?_) ?_
    · rw [ramified.ord_eq, L.ord_infinity i hi, Nat.succ_sub hi, pow_succ', mul_neg]
    · have := mul_left_cancel₀ (by omega) (min_ord_root two root ramified)
      rw [Nat.sub_self, pow_zero]
      omega
  case deg_poles =>
    refine L.forall_extend (p := fun _ y => deg (poles K y) = (ℓ : ℤ) ^ (r + 1)) (fun i hi => ?_) ?_
    · rw [deg_poles_algebraMap, degree, L.deg_poles i hi, pow_succ']
    · refine mul_left_cancel₀ (show (ℓ : ℤ) ≠ 0 by omega) ?_
      rw [← deg_poles_lhs two, root, deg_poles_algebraMap, degree, L.deg_poles_rhs hK le_rfl]
  case genus =>
    obtain ⟨S, effective, few, reduce⟩ := L.exists_ramification_divisor hK
    convert hz.genusAtMost hK L.genus effective reduce (f := L.x 0) (L.deg_poles 0 r.zero_le ▸ pos r) using 1
    rw [few, show (r + 1 + 1) / 2 = r / 2 + 1 by omega]
    ring
  case exists_place =>
    intro a ha
    obtain ⟨P, old⟩ := L.exists_place a fun i hi => ha i (by omega)
    obtain ⟨P', e, above, new⟩ := hz.exists_place hK (hasValue_rhs two (old r le_rfl) (ha r r.lt_succ_self))
    exact ⟨P', L.forall_extend (p := fun i y => P'.HasValue y (a i)) (fun i hi => hasValue_above above (old i hi)) new⟩
  case denominator =>
    refine fun f hf => L.denominator_succ hK hz fun P finite P' e above => hf P' ?_
    rintro rfl
    have := mul_nonneg above.pos.le (L.ord_first_nonneg finite)
    rw [← above.ord_eq, ramified.ord_eq, L.ord_infinity 0 r.zero_le] at this
    exact this.not_gt (mul_neg_of_pos_of_neg ramified.pos (neg_neg_of_pos (pos _)))

/-- **Every level of the tower exists.** -/
theorem exists_level (r : ℕ) : Nonempty (Level K ℓ r) := by
  induction r with
  | zero => exact exists_level_zero
  | succ r ih => exact ih.elim (Level.exists_succ hK)

end PermutedCodes.Tower
