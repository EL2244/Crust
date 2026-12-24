import RigidMatrices.Curve.Degree

/-!
# Section operators

Let `q` be a power of `|K|`. Raising a series to the power `q` only replaces `v` by `v ^ q`. So every series is
`∑ i < q, v ^ i * fᵢ ^ q` in exactly one way, where the *section* `fᵢ` lists every `q`-th coefficient.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset
open scoped LaurentSeries

variable {K ι S : Type} [Field K] [Fintype K] [CommRing S] {q q' i : ℕ}

variable (K) in
/-- `q` is a power of the size of `K`. -/
def FrobeniusPower (q : ℕ) : Prop := ∃ e, q = Fintype.card K ^ e

namespace FrobeniusPower

theorem pos (hq : FrobeniusPower K q) : 0 < q := by
  obtain ⟨e, rfl⟩ := hq
  exact Nat.pow_pos Fintype.card_pos

omit [Field K] in
theorem mul (hq : FrobeniusPower K q) (hq' : FrobeniusPower K q') : FrobeniusPower K (q * q') := by
  obtain ⟨⟨e, rfl⟩, e', rfl⟩ := And.intro hq hq'
  exact ⟨e + e', (pow_add ..).symm⟩

theorem dvd_of_le (hq : FrobeniusPower K q) (hq' : FrobeniusPower K q') (le : q ≤ q') : q ∣ q' := by
  obtain ⟨⟨e, rfl⟩, e', rfl⟩ := And.intro hq hq'
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 le)

variable (K) in
theorem exists_gt (d : ℕ) : ∃ q, FrobeniusPower K q ∧ d < q := ⟨_, ⟨d, rfl⟩, Nat.lt_pow_self Fintype.one_lt_card⟩

theorem pow_eq (hq : FrobeniusPower K q) (a : K) : a ^ q = a := by
  obtain ⟨e, rfl⟩ := hq
  exact FiniteField.pow_card_pow e a

theorem tuple_pow_eq (hq : FrobeniusPower K q) (α : ι → K) : α ^ q = α := funext fun P => hq.pow_eq (α P)

/-- The Frobenius map. -/
def hom [Algebra K S] (hq : FrobeniusPower K q) : S →+* S := (FiniteField.frobeniusAlgHom K S ^ hq.choose).toRingHom

@[simp] theorem hom_apply [Algebra K S] (hq : FrobeniusPower K q) (x : S) : hq.hom x = x ^ q := by
  simp [hom, FiniteField.coe_frobeniusAlgHom, ← hq.choose_spec]

theorem add_pow [Algebra K S] (hq : FrobeniusPower K q) (x y : S) : (x + y) ^ q = x ^ q + y ^ q := by
  simpa only [hom_apply] using hq.hom.map_add x y

end FrobeniusPower

/-- The combination `∑ i < q, x ^ i * fᵢ ^ q`, by which `q` functions are merged into one. -/
def merge (q : ℕ) (x : S) (f : ℕ → S) : S := ∑ i ∈ range q, x ^ i * f i ^ q

theorem merge_sub [Algebra K S] (hq : FrobeniusPower K q) (x : S) (f g : ℕ → S) :
    merge q x f - merge q x g = merge q x fun i => f i - g i := by
  simp only [merge, ← sum_sub_distrib, ← mul_sub, ← hq.hom_apply, map_sub]

theorem pow_mul_merge (x g : S) (f : ℕ → S) : g ^ q * merge q x f = merge q x fun i => g * f i := by
  simp only [merge, mul_sum, mul_pow, mul_left_comm]

namespace Laurent

/-- The series whose coefficient of `v ^ k` is the coefficient of `v ^ (q k + i)` in `f`. -/
def sectionOf (q i : ℕ) (f : (ι → K)⸨X⸩) : (ι → K)⸨X⸩ :=
  let d : ℤ := (exists_degreeLE f).choose
  vpow d * ofSeries (PowerSeries.mk fun k => coeff (q * (d - k) + i) f)

theorem coeff_sectionOf (hq : FrobeniusPower K q) (f : (ι → K)⸨X⸩) (k : ℤ) :
    coeff k (sectionOf q i f) = coeff (q * k + i) f :=
  coeff_mk (c := fun k => coeff (q * k + i) f) (fun k above => (exists_degreeLE f).choose_spec _ <| by
    have : (1 : ℤ) ≤ q := by exact_mod_cast hq.pos
    have := le_mul_of_one_le_left (show 0 ≤ k by omega) this
    omega) k

/-- A section has about `1 / q` times the degree. -/
theorem DegreeLE.sectionOf (hq : FrobeniusPower K q) {f : (ι → K)⸨X⸩} {d e : ℤ} (h : DegreeLE d f)
    (small : d < q * (e + 1) + i) : DegreeLE e (sectionOf q i f) := fun k above => by
  have := mul_le_mul_of_nonneg_left (show e + 1 ≤ k by omega) (Int.natCast_nonneg q)
  rw [coeff_sectionOf hq, h _ (by omega)]

/-- The coefficients of `v ^ j * f ^ q` are those of `f`, at the exponents that are `j` modulo `q`. -/
theorem coeff_v_pow_mul_pow (hq : FrobeniusPower K q) {j : ℕ} (hi : i < q) (hj : j < q) (k : ℤ) (f : (ι → K)⸨X⸩) :
    coeff (q * k + i) (v ^ j * f ^ q) = if j = i then coeff k f else 0 := by
  induction f using induction_on_degree (𝔸 := ι → K) (k - 1) with
  | small f degree =>
    rw [(degreeLE_v_pow j).mul (degree.pow q) _ (by rw [mul_sub]; omega), degree k (by omega), ite_self]
  | step d above f degree ih =>
    -- The leading term is raised to the power `q` separately.
    obtain ⟨α, top⟩ : ∃ α, Leading d α f := ⟨_, degree.leading⟩
    have rest := ih _ (top.cancel (leading_iff.2 ⟨PowerSeries.C α, by simp, rfl⟩))
    have monomial (k d : ℤ) : coeff k (vpow d * ofSeries (PowerSeries.C α)) = if k = d then α else 0 := by
      rw [coeff_eq, PowerSeries.coeff_C]
      grind
    have same : q * k + i = j + q * d ↔ j = i ∧ k = d := by
      rcases (show k = d ∨ k + 1 ≤ d by omega) with rfl | less
      · omega
      · have := mul_le_mul_of_nonneg_left less (Int.natCast_nonneg q)
        rw [mul_add] at this
        omega
    rw [← sub_add_cancel f (vpow d * ofSeries (PowerSeries.C α)), hq.add_pow, mul_add, map_add, map_add, rest, mul_pow,
      ← map_pow, ← map_pow, hq.tuple_pow_eq, vpow_pow, ← vpow_natCast, ← mul_assoc, ← vpow_add, monomial, monomial]
    simp only [same]
    by_cases eq : j = i <;> simp [eq]

/-- The sections recover the series that were merged. -/
theorem sectionOf_merge (hq : FrobeniusPower K q) (hi : i < q) (f : ℕ → (ι → K)⸨X⸩) :
    sectionOf q i (merge q v f) = f i := Laurent.ext fun k => by
  rw [coeff_sectionOf hq, merge, map_sum, sum_congr rfl fun j hj => coeff_v_pow_mul_pow hq hi (mem_range.1 hj) k _]
  simp [hi]

/-- Every series is merged from its sections. -/
theorem merge_sectionOf (hq : FrobeniusPower K q) (f : (ι → K)⸨X⸩) : (merge q v fun i => sectionOf q i f) = f :=
  Laurent.ext fun k => by
    have pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    obtain ⟨i, remainder⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k pos.ne')
    have := Int.emod_lt_of_pos k pos
    rw [← Int.mul_ediv_add_emod k q, remainder, ← coeff_sectionOf hq, ← coeff_sectionOf hq,
      sectionOf_merge hq (by omega)]

theorem sectionOf_zero (hq : FrobeniusPower K q) : sectionOf q i (0 : (ι → K)⸨X⸩) = 0 :=
  Laurent.ext fun k => by rw [coeff_sectionOf hq, map_zero, map_zero]

/-- The section operators are linear over the `q`-th powers. -/
theorem sectionOf_pow_mul (hq : FrobeniusPower K q) (hi : i < q) (g f : (ι → K)⸨X⸩) :
    sectionOf q i (g ^ q * f) = g * sectionOf q i f := by
  conv_lhs => rw [← merge_sectionOf hq f, pow_mul_merge, sectionOf_merge hq hi]

theorem coeff_pow (hq : FrobeniusPower K q) (k : ℤ) (f : (ι → K)⸨X⸩) : coeff (q * k) (f ^ q) = coeff k f := by
  simpa using coeff_v_pow_mul_pow hq hq.pos hq.pos k f

theorem sectionOf_pow (hq : FrobeniusPower K q) (hq' : FrobeniusPower K q') (f : (ι → K)⸨X⸩) :
    sectionOf (q' * q) (q' * i) (f ^ q') = sectionOf q i f := Laurent.ext fun k => by
  rw [coeff_sectionOf (hq'.mul hq), coeff_sectionOf hq, ← coeff_pow hq' _ f]
  congr 2
  push_cast
  ring

open Polynomial in
/-- Over the `q`-th powers, `v` may be replaced by any other `q`-th root `t` of `v ^ q`. -/
theorem exists_substitution (hq : FrobeniusPower K q) (embed : (ι → K)⸨X⸩ →+* S) {t : S}
    (root : t ^ q = embed v ^ q) : ∃ φ : (ι → K)⸨X⸩ →+* S, φ v = t ∧ ∀ f, φ f ^ q = embed f ^ q := by
  let atV := eval₂RingHom hq.hom (v : (ι → K)⸨X⸩)
  let atRoot := eval₂RingHom (embed.comp hq.hom) t
  have onto : Function.Surjective atV := fun f =>
    ⟨∑ i ∈ range q, X ^ i * C (sectionOf q i f), by
      simpa only [atV, merge, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, hq.hom_apply]
        using merge_sectionOf hq f⟩
  have kernel (P : (ι → K)⸨X⸩[X]) (zero : P ∈ RingHom.ker atV) : atRoot P = 0 := by
    rcases subsingleton_or_nontrivial (ι → K)⸨X⸩ with _ | _
    · rw [Subsingleton.elim P 0, map_zero]
    have monic := monic_X_pow_sub_C (v : (ι → K)⸨X⸩) hq.pos.ne'
    have short := degree_modByMonic_lt P monic
    rw [degree_X_pow_sub_C hq.pos] at short
    have zero : (P %ₘ (X ^ q - C v)).eval₂ hq.hom v = 0 := (eval₂_modByMonic_eq_self_of_root (by simp)).trans zero
    refine (eval₂_modByMonic_eq_self_of_root (q := X ^ q - C v) (by simp [root])).symm.trans ?_
    generalize P %ₘ (X ^ q - C v) = P at short zero
    obtain rfl | nonzero := eq_or_ne P 0
    · simp
    have short := (natDegree_lt_iff_degree_lt nonzero).2 short
    have zero : merge q v P.coeff = 0 := by simpa [eval₂_eq_sum_range' _ short, merge, mul_comm] using zero
    refine absurd (leadingCoeff_eq_zero.1 ?_) nonzero
    rw [leadingCoeff, ← sectionOf_merge hq short P.coeff, zero, sectionOf_zero hq]
  obtain ⟨φ, value⟩ : ∃ φ : (ι → K)⸨X⸩ →+* S, ∀ P, φ (atV P) = atRoot P :=
    ⟨_, atV.liftOfSurjective_comp_apply onto ⟨atRoot, kernel⟩⟩
  exact ⟨φ, by simpa [atV, atRoot] using value X, fun f => by simpa [atV, atRoot] using value (C f)⟩

end Laurent

end RigidMatrices.Curve
