import RigidMatrices.Curve.Tower.Split

/-!
# A function that vanishes at all the poles of `v` is zero

The `(ℓ + 1) ^ j` points of `Split` are all the poles of `v` on level `j`. The proof is by leading terms. A function is
a polynomial of degree at most `ℓ` in the last coordinate, whose leading coefficient takes `ℓ + 1` values above each
point of the level below. So the leading terms of its monomials cannot cancel.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset Laurent
open scoped LaurentSeries

variable {K : Type} [Field K] {ℓ j : ℕ}

open Polynomial in
/-- If `y ^ (ℓ + 1)` lies in `A`, then `A[y]` is spanned over `A` by the lower powers of `y`. -/
private theorem exists_eq_sum {S : Type} [CommRing S] [Algebra K S] {A : Subalgebra K S} {y f : S}
    (power : y ^ (ℓ + 1) ∈ A) (mem : f ∈ Algebra.adjoin K (insert y (A : Set S))) :
    ∃ g : ℕ → A, f = ∑ k ∈ range (ℓ + 1), g k * y ^ k := by
  nontriviality S
  obtain ⟨F, rfl⟩ := Algebra.adjoin_le (S := (aeval (R := A) y).range.restrictScalars K)
    (Set.insert_subset ⟨X, aeval_X y⟩ fun a mem => ⟨C ⟨a, mem⟩, aeval_C ..⟩) mem
  let G : A[X] := X ^ (ℓ + 1) - C ⟨_, power⟩
  have degree : G.natDegree = ℓ + 1 := natDegree_X_pow_sub_C
  have short := natDegree_modByMonic_lt F (q := G) (monic_X_pow_sub_C _ ℓ.succ_ne_zero) fun one => by
    simp [one] at degree
  exact ⟨(F %ₘ G).coeff,
    (aeval_modByMonic_eq_self_of_root (by simp [G])).symm.trans (aeval_eq_sum_range' (degree ▸ short) y)⟩

/-- The entry of the tuple `α` at a point depends only on the first `i` digits of the point. -/
private def DependsOnDigits (ℓ i : ℕ) {n : ℕ} (α : Fin n → K) : Prop :=
  α.FactorsThrough fun P => P.val % (ℓ + 1) ^ i

/-- What is proved of the functions of level `i`, by induction. The leading coefficient depends only on the first `i`
digits, and the degree is not negative. -/
private def LeadsAsOnLevel (ℓ i : ℕ) {n : ℕ} (f : (Fin n → K)⸨X⸩) : Prop :=
  ∀ d, DegreeLE d f → DependsOnDigits ℓ i (coeff d f) ∧ (d < 0 → f = 0)

/-- It is true of the polynomials in `v`, which are the functions of level 0. -/
private theorem leadsAsOnLevel_aeval {n : ℕ} (points : 0 < n) (F : Polynomial K) :
    LeadsAsOnLevel ℓ 0 (Polynomial.aeval (v : (Fin n → K)⸨X⸩) F) := fun d degree => by
  have top := leading_aeval (𝔸 := Fin n → K) F
  rcases lt_trichotomy d F.natDegree with less | rfl | more
  · obtain rfl : F = 0 := by simpa using congrFun (top.2.symm.trans (degree _ less)) ⟨0, points⟩
    simp [DependsOnDigits, Function.FactorsThrough]
  · exact ⟨fun P P' _ => (congrFun top.2 P).trans (congrFun top.2 P').symm, by omega⟩
  · exact ⟨fun P P' _ => (congrFun (top.1 d more) P).trans (congrFun (top.1 d more) P').symm, by omega⟩

namespace Tower

variable [Fintype K] {i : ℕ} {d : ℤ} {g : ℕ → (Fin ((ℓ + 1) ^ j) → K)⸨X⸩}

/-- The powers of a new leading coefficient are independent over the tuples that depend only on the earlier digits. -/
private theorem independent (T : Tower K ℓ ((ℓ + 1) ^ j)) (lt : i < j) {α : ℕ → Fin ((ℓ + 1) ^ j) → K}
    (earlier : ∀ k < ℓ + 1, DependsOnDigits ℓ i (α k))
    (zero : ∀ P, ∑ k ∈ range (ℓ + 1), α k P * (T.ζ ^ (P.val / (ℓ + 1) ^ i % (ℓ + 1))) ^ k = 0) :
    ∀ k < ℓ + 1, α k = 0 := fun k hk => funext fun P => by
  -- The points with the same earlier digits as `P` give a Vandermonde system.
  refine congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun k : Fin (ℓ + 1) => α k P)
    (f := fun l => T.ζ ^ l.val) (fun l l' same => Fin.ext (T.primitive.pow_inj l.2 l'.2 same)) fun l => ?_) ⟨k, hk⟩
  have pos : 0 < (ℓ + 1) ^ i := Nat.pow_pos ℓ.succ_pos
  have low := Nat.mod_lt P.val pos
  have small : P.val % (ℓ + 1) ^ i + (ℓ + 1) ^ i * l < (ℓ + 1) ^ j :=
    calc _ < (ℓ + 1) ^ i * (l + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ (ℓ + 1) ^ (i + 1) := Nat.mul_le_mul_left _ l.2
      _ ≤ _ := Nat.pow_le_pow_right ℓ.succ_pos lt
  rw [← zero ⟨_, small⟩, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [@earlier k k.2 ⟨_, small⟩ P (by simp), Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt low, Nat.zero_add,
    Nat.mod_eq_of_lt l.2]

/-- The coefficient of `v ^ d` in a polynomial in the next coordinate, if no term has a higher degree. -/
private theorem coeff_sum (T : Tower K ℓ ((ℓ + 1) ^ j)) (bounded : ∀ k < ℓ + 1, DegreeLE (d - k) (g k)) (P) :
    coeff d (∑ k ∈ range (ℓ + 1), g k * T.x (i + 1) ^ k) P =
      ∑ k ∈ range (ℓ + 1), coeff (d - k) (g k) P * (T.ζ ^ (P.val / (ℓ + 1) ^ i % (ℓ + 1))) ^ k := by
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun k hk => by
    simpa using congrFun ((bounded k (mem_range.1 hk)).leading.mul ((T.leading i).pow k)).2 P

/-- The leading terms cannot cancel, so no term has a higher degree than the sum. -/
private theorem degreeLE_terms (T : Tower K ℓ ((ℓ + 1) ^ j)) (lt : i < j) (hg : ∀ k, LeadsAsOnLevel ℓ i (g k))
    (degree : DegreeLE d (∑ k ∈ range (ℓ + 1), g k * T.x (i + 1) ^ k)) : ∀ k < ℓ + 1, DegreeLE (d - k) (g k) := by
  obtain ⟨s, bounded⟩ : ∃ s : ℕ, ∀ k < ℓ + 1, DegreeLE (d + s - k) (g k) := by
    choose bound bounds using fun k => exists_degreeLE (g k)
    refine ⟨(∑ k ∈ range (ℓ + 1), bound k) + ℓ + d.natAbs, fun k hk => (bounds k).mono ?_⟩
    have := single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (mem_range.2 hk)
    omega
  induction s with
  | zero => simpa using bounded
  | succ s descend =>
    have cancel := T.independent lt (α := fun k => coeff (d + (s + 1 : ℕ) - k) (g k))
      (fun k hk => (hg k _ (bounded k hk)).1)
      fun P => (T.coeff_sum bounded P).symm.trans (congrFun (degree (d + (s + 1 : ℕ)) (by omega)) P)
    exact descend fun k hk => ((bounded k hk).pred (cancel k hk)).mono (by omega)

private theorem leadsAsOnLevel (T : Tower K ℓ ((ℓ + 1) ^ j)) (le : i ≤ j) {f} (mem : f ∈ T.ring i) :
    LeadsAsOnLevel ℓ i f := by
  induction i generalizing f with
  | zero =>
    obtain ⟨F, rfl⟩ : f ∈ (Polynomial.aeval (R := K) v).range := Algebra.adjoin_le (by
      rintro _ ⟨i, zero, rfl⟩
      exact ⟨Polynomial.X, by simp [Nat.le_zero.1 zero, T.x_zero]⟩) mem
    exact leadsAsOnLevel_aeval (Nat.pow_pos ℓ.succ_pos) F
  | succ i ih =>
    obtain ⟨g, rfl⟩ := exists_eq_sum (A := T.ring i) (y := T.x (i + 1)) (ℓ := ℓ) (f := f)
      (eq_sub_of_add_eq (T.step i) ▸ sub_mem (pow_mem (add_mem (T.x_mem le_rfl) (one_mem _)) _) (one_mem _))
      (Algebra.adjoin_mono (by
        rintro _ ⟨k, hk, rfl⟩
        exact (Nat.le_succ_iff.1 hk).elim (.inr <| T.x_mem ·) (.inl <| congrArg T.x ·)) mem)
    have hg (k : ℕ) := ih (by omega) (g k).2
    intro d degree
    have bounded := T.degreeLE_terms le hg degree
    have term {k : ℕ} (hk : k ∈ range (ℓ + 1)) := hg k _ (bounded k (mem_range.1 hk))
    refine ⟨fun P P' same => ?_, fun negative => sum_eq_zero fun k hk => by rw [(term hk).2 (by omega), zero_mul]⟩
    beta_reduce at same
    rw [T.coeff_sum bounded, T.coeff_sum bounded, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← pow_succ, same]
    exact sum_congr rfl fun k hk => by rw [(term hk).1 (Nat.ModEq.of_dvd (pow_dvd_pow _ i.le_succ) same)]

/-- **A polynomial in the coordinates that vanishes at all the poles of `v` is zero.** -/
theorem discrete (T : Tower K ℓ ((ℓ + 1) ^ j)) : ∀ f ∈ T.ring j, DegreeLE (-1) f → f = 0 :=
  fun _ mem degree => (T.leadsAsOnLevel le_rfl mem _ degree).2 (by omega)

end Tower

end RigidMatrices.Curve
