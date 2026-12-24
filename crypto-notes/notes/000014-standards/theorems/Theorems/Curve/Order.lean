import Theorems.Curve.Edwards
import Theorems.Field
import Mathlib.GroupTheory.Sylow

/-! Points of small order on a complete Edwards curve, the doubles, and the number of points. -/
namespace Standards
variable {F : Type} [Field F] [DecidableEq F]

/-- Changing the sign of `u`. -/
def Montgomery.flip (M : Montgomery F) [M.Smooth] [(⟨-M.A, -M.B⟩ : Montgomery F).Smooth] :
    (⟨-M.A, -M.B⟩ : Montgomery F).Point ≃+ M.Point where
  toFun P := ⟨P.1.map fun (u, v) => (-u, v), by
    obtain ⟨_ | ⟨u, v⟩, h⟩ := P
    exacts [trivial, by simp only [Option.map_some, OnCurve] at h ⊢; linear_combination -h]⟩
  invFun P := ⟨P.1.map fun (u, v) => (-u, v), by
    obtain ⟨_ | ⟨u, v⟩, h⟩ := P
    exacts [trivial, by simp only [Option.map_some, OnCurve] at h ⊢; linear_combination -h]⟩
  left_inv P := Subtype.ext (by obtain ⟨_ | _, _⟩ := P <;> simp)
  right_inv P := Subtype.ext (by obtain ⟨_ | _, _⟩ := P <;> simp)
  map_add' P Q := Subtype.ext (by
    change Option.map _ (add _ P.1 Q.1) = M.add (P.1.map _) (Q.1.map _)
    obtain ⟨_ | ⟨u₁, v₁⟩, _⟩ := P <;> obtain ⟨_ | ⟨u₂, v₂⟩, _⟩ := Q <;> try rfl
    simp only [add, Option.map_some, neg_inj]
    split_ifs
    · rfl
    · rw [show 2 * -M.B * v₁ = -(2 * M.B * v₁) by ring, div_neg, Option.map_some]; congr 2 <;> ring
    · rw [show -u₂ - -u₁ = -(u₂ - u₁) by ring, div_neg, Option.map_some]; congr 2 <;> ring)

namespace Edwards
variable {E : Edwards F} [h : E.Complete]

omit [DecidableEq F] in
theorem Point.val_add (P Q : E.Point) : (P + Q).1 = E.add P.1 Q.1 := rfl
theorem Point.val_sub (P Q : E.Point) : (P - Q).1 = E.add P.1 (neg Q.1) := by rw [sub_eq_add_neg]; rfl

theorem Point.two_nsmul_eq_zero (P : E.Point) : 2 • P = 0 ↔ P.1.1 = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Subtype.ext_iff, Prod.ext_iff]
  change P.1.1 = -P.1.1 ∧ _ = _ ↔ _
  rw [eq_neg_iff_add_eq_zero, ← two_mul]; simp [h.two]; exact fun _ => rfl

theorem Point.four_nsmul_eq_zero (P : E.Point) : 4 • P = 0 ↔ P.1.1 * P.1.2 = 0 := by
  rw [show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_eq_zero, two_nsmul, val_add, add,
    div_eq_zero_iff, or_iff_left (den_ne P.2 P.2).1, ← two_mul, mul_eq_zero_iff_left h.two]

theorem Point.four_nsmul_eq_zero_of_eight (had : ¬IsSquare (E.a - E.d)) (P : E.Point) (e : 8 • P = 0) : 4 • P = 0 := by
  rw [show 8 = 2 * 4 from rfl, mul_nsmul, four_nsmul_eq_zero, mul_eq_zero, ← two_nsmul_eq_zero, ← mul_nsmul] at e
  refine e.resolve_right fun e => had ?_
  rw [two_nsmul, val_add, add, div_eq_zero_iff, or_iff_left (den_ne P.2 P.2).2] at e
  obtain ⟨⟨x, y⟩, hP⟩ := P
  obtain ⟨r, hr⟩ := h.a
  refine ⟨r * (E.d * x ^ 2 - 1), ?_⟩
  simp only [OnCurve] at hP e
  linear_combination (E.d * x ^ 2 - 1) ^ 2 * hr + E.d * hP - E.d * (1 - E.d * x ^ 2) * e

/-- The test for being the double of a point. -/
def IsEven (P : E.Point) : Prop := IsSquare ((E.a - E.d) * (1 - P.1.2 ^ 2))

theorem IsEven.add {P Q : E.Point} (hP : IsEven P) (hQ : IsEven Q) : IsEven (P + Q) := by
  have had := a_sub_d_ne (E := E)
  have key (P Q : E.Point) (hP : IsEven P) (hQ : IsEven Q) (n : P.1.2 ≠ Q.1.2) (n₁ : P.1.1 ≠ 0) (n₂ : Q.1.1 ≠ 0) :
      IsEven (P + Q) := by
    obtain ⟨⟨x₁, y₁⟩, h₁⟩ := P
    obtain ⟨⟨x₂, y₂⟩, h₂⟩ := Q
    obtain ⟨r, hr⟩ := hP
    obtain ⟨s, hs⟩ := hQ
    have Y := y_add h₁ h₂ (den_ne h₁ h₂).2
    have n := sub_ne_zero.2 n.symm
    change IsSquare (_ * (1 - (E.add _ _).2 ^ 2))
    generalize (E.add (x₁, y₁) (x₂, y₂)).2 = y₃ at *
    refine ⟨(1 - y₃) * r * s * (x₂ - x₁) / ((E.a - E.d) * x₁ * x₂ * (y₂ - y₁)), ?_⟩
    simp only at *
    rw [OnCurve] at h₁ h₂
    have e₁ : r ^ 2 = (E.a - E.d) * x₁ ^ 2 * (E.a - E.d * y₁ ^ 2) := by linear_combination -hr - (E.a - E.d) * h₁
    have e₂ : s ^ 2 = (E.a - E.d) * x₂ ^ 2 * (E.a - E.d * y₂ ^ 2) := by linear_combination -hs - (E.a - E.d) * h₂
    field_simp
    rw [e₁, e₂]
    linear_combination (E.a - E.d) ^ 2 * x₁ ^ 2 * x₂ ^ 2 * (1 - y₃) * Y
  have easy (P Q : E.Point) (hQ : IsEven Q) (hx : P.1.1 = 0) : IsEven (P + Q) := by
    obtain ⟨⟨x, y⟩, hP⟩ := P
    obtain rfl := hx
    rcases (x_eq_zero hP).1 rfl with rfl | rfl <;> simpa [IsEven, Point.val_add, Edwards.add] using hQ
  by_cases x₁ : P.1.1 = 0
  · exact easy _ _ hQ x₁
  by_cases x₂ : Q.1.1 = 0
  · rw [add_comm]; exact easy _ _ hP x₂
  by_cases n : P.1.2 = Q.1.2
  · let T : E.Point := ⟨(0, -1), by simp [OnCurve]⟩
    have hT : T + T = 0 := by rw [← two_nsmul, Point.two_nsmul_eq_zero]
    by_cases y₁ : P.1.2 = 0
    · have hP := P.2; have hQ := Q.2
      refine ⟨0, ?_⟩
      simp only [Point.val_add, Edwards.add, OnCurve, ← n, y₁] at hP hQ ⊢
      grind
    · rw [show P + Q = T + (T + P + Q) by rw [add_assoc, ← add_assoc, hT, zero_add]]
      refine easy _ _ (key _ _ (easy _ _ hP rfl) hQ ?_ ?_ x₂) rfl <;> simp [T, Point.val_add, Edwards.add, x₁, ← n]
      rw [neg_eq_iff_add_eq_zero, ← two_mul]; simp [h.two, y₁]
  · exact key _ _ hP hQ n x₁ x₂

theorem isEven_two_nsmul (P : E.Point) : IsEven (2 • P) := by
  rw [two_nsmul]
  obtain ⟨⟨x, y⟩, hP⟩ := P
  have := (den_ne hP hP).2
  refine ⟨2 * (E.a - E.d) * x * y / (1 - E.d * x * x * y * y), ?_⟩
  simp only [Point.val_add, Edwards.add]
  rw [OnCurve] at hP
  generalize hf : 1 - E.d * x * x * y * y = f at *
  field_simp
  subst f
  grind

theorem order_four {r : F} (hr : E.a * r ^ 2 = 1) :
    addOrderOf (⟨(r, 0), by simpa [OnCurve] using hr⟩ : E.Point) = 4 :=
  addOrderOf_eq_prime_pow (p := 2) (n := 1) (mt (Point.two_nsmul_eq_zero _).1 (by rintro rfl; simp at hr))
    ((Point.four_nsmul_eq_zero _).2 (mul_zero _))

theorem Point.nsmul_eq_iff (k : ℕ) (P Q : E.Point) :
    k • P = Q ↔ (E.mulExtended k (.ofAffine P.1)).toAffine = Q.1 := by
  rw [((Represents.ofAffine P).mul k).toAffine, Subtype.ext_iff]

variable [Fintype F]

instance : Finite E.Point := inferInstanceAs (Finite {_P // _})

theorem card_le : Nat.card E.Point ≤ 2 * Fintype.card F := by
  classical
  have := Fintype.ofFinite E.Point
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun P : E.Point => P.1.2) (by simp) 2 fun y _ => ?_
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun P : E.Point => P.1.2 = y) with e | ⟨P, hP⟩
  · simp [e]
  refine (Finset.card_le_card (t := {P, -P}) fun Q hQ => ?_).trans Finset.card_le_two
  obtain ⟨⟨x₁, y₁⟩, h₁⟩ := P
  obtain ⟨⟨x₂, y₂⟩, h₂⟩ := Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
  subst hP hQ
  have : (x₂ - x₁) * (x₂ + x₁) * (E.a - E.d * y₂ ^ 2) = 0 := by rw [OnCurve] at h₁ h₂; linear_combination h₂ - h₁
  rw [mul_eq_zero_iff_right (a_sub_ne _), mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at this
  rcases this with rfl | rfl
  exacts [by simp, by simp; exact .inr rfl]

omit [Fintype F] in
theorem card_torsion_two : Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 2 := by
  have : (-1 : F) ≠ 1 := fun e => h.two (by linear_combination -e)
  refine Nat.card_eq_two_iff.2 ⟨0, ⟨⟨(0, -1), by simp [OnCurve]⟩, (Point.two_nsmul_eq_zero _).2 rfl⟩,
    fun e => this (congrArg (·.1.1.2) e).symm, Set.eq_univ_of_forall ?_⟩
  rintro ⟨⟨⟨x, y⟩, hP⟩, e⟩
  obtain rfl : x = 0 := (Point.two_nsmul_eq_zero _).1 e
  rcases (x_eq_zero hP).1 rfl with rfl | rfl
  exacts [.inl rfl, .inr rfl]

/-- If some point fails the test, those that pass it are the doubles. -/
theorem isEven_iff {R : E.Point} (hR : ¬IsEven R) (P : E.Point) : IsEven P ↔ ∃ Q, 2 • Q = P := by
  refine ⟨fun hP => ?_, by rintro ⟨Q, rfl⟩; exact isEven_two_nsmul Q⟩
  let K : AddSubgroup E.Point := ⟨⟨⟨{P | IsEven P}, IsEven.add⟩, ⟨0, by change _ * (1 - 1 ^ 2) = _; ring⟩⟩, id⟩
  let f := nsmulAddMonoidHom (α := E.Point) 2
  have le : f.range ≤ K := by rintro _ ⟨Q, rfl⟩; exact isEven_two_nsmul Q
  have i : f.range.index = 2 := by
    have := f.ker.card_mul_index; have := f.range.card_mul_index
    rw [AddSubgroup.index_ker, card_torsion_two] at *
    have : 0 < Nat.card f.range := Nat.card_pos
    nlinarith
  have := AddSubgroup.relIndex_mul_index le
  have k : K.index ≠ 1 := fun e => hR (AddSubgroup.index_eq_one.1 e ▸ AddSubgroup.mem_top R : R ∈ K)
  have : f.range.relIndex K = 1 := by
    rw [i] at this; rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ this) with e | e
    exacts [e, absurd (by rw [e] at this; omega) k]
  exact AddSubgroup.relIndex_eq_one.1 this hP

/-- The number of points, from points of order `c` and `l`. -/
theorem card_eq {c l k q : ℕ} {P Q : E.Point} (hP : addOrderOf P = c) (hQ : addOrderOf Q = l) (co : c.Coprime l)
    (hq : Fintype.card F = q) (hk : 2 * q < k * (c * l)) : ∃ m, 0 < m ∧ m < k ∧ Nat.card E.Point = m * (c * l) := by
  subst hq
  obtain ⟨m, hm⟩ := co.mul_dvd_of_dvd_of_dvd (hP ▸ addOrderOf_dvd_natCard P) (hQ ▸ addOrderOf_dvd_natCard Q)
  have := card_le (E := E)
  have : 0 < Nat.card E.Point := Nat.card_pos
  exact ⟨m, Nat.pos_of_ne_zero (by rintro rfl; omega), lt_of_mul_lt_mul_right (a := c * l) (by nlinarith) (Nat.zero_le _),
    by rw [hm, mul_comm]⟩

omit [Fintype F] in
theorem card_torsion_four {r : F} (hr : E.a * r ^ 2 = 1) : Nat.card (nsmulAddMonoidHom (α := E.Point) 4).ker = 4 := by
  have n : (-1 : F) ≠ 1 := fun e => h.two (by linear_combination -e)
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  have nr : r ≠ -r := by rw [Ne, eq_neg_iff_add_eq_zero, ← two_mul]; simp [h.two, r0]
  have : Subtype.val '' ((nsmulAddMonoidHom (α := E.Point) 4).ker : Set E.Point) =
      ({(0, 1), (0, -1), (r, 0), (-r, 0)} : Finset (F × F)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, Point.four_nsmul_eq_zero,
      Subtype.exists, exists_and_right, exists_eq_right, exists_prop, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, mul_eq_zero]
    rw [OnCurve]
    constructor
    · rintro ⟨e, rfl | rfl⟩
      · have : y ^ 2 = 1 := by linear_combination e
        rw [sq_eq_one_iff] at this; tauto
      · have : x ^ 2 = r ^ 2 := mul_left_cancel₀ h.a_ne (by linear_combination e - hr)
        rw [sq_eq_sq_iff_eq_or_eq_neg] at this; tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hr]
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, this,
    Set.ncard_coe_finset]
  simp [Finset.card_insert_of_notMem, n.symm, nr, r0.symm]

theorem not_eight_dvd_card (had : ¬IsSquare (E.a - E.d)) {r : F} (hr : E.a * r ^ 2 = 1) : ¬8 ∣ Nat.card E.Point := fun e => by
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative E.Point) 2 (n := 3) e
  have le : H.toAddSubgroup' ≤ (nsmulAddMonoidHom (α := E.Point) 4).ker := fun P hP =>
    Point.four_nsmul_eq_zero_of_eight had P (congrArg Subtype.val (hH ▸ pow_card_eq_one' (x := (⟨_, hP⟩ : H))))
  have := AddSubgroup.card_le_of_le le
  rw [card_torsion_four hr, show Nat.card H.toAddSubgroup' = 2 ^ 3 from hH] at this
  omega

end Edwards

/-- In a group of order `c l` with points `T` and `B` of these orders, `c P` is one multiple of `g B`. -/
theorem exists_unique_multiple {G : Type} [AddCommGroup G] [Finite G] {c l g : ℕ} [NeZero l] {T B : G}
    (hT : addOrderOf T = c) (hB : addOrderOf B = l) (co : l.Coprime c) (hg : g.Coprime l)
    (card : Nat.card G = c * l) (P : G) : ∃! k : GF l, c • P = k.val • g • B := by
  have : addOrderOf (B + T) = Nat.card G := by
    rw [(AddCommute.all B T).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rwa [hT, hB]), hT, hB, card, mul_comm]
  have top := AddSubgroup.eq_top_of_card_eq (AddSubgroup.zmultiples (B + T)) (by rw [Nat.card_zmultiples, this])
  obtain ⟨m, rfl⟩ := (mem_multiples_iff_mem_zmultiples).2 (top ▸ AddSubgroup.mem_top P :)
  have o : addOrderOf (g • B) = l := by rw [addOrderOf_nsmul, hB, hg.symm.gcd_eq_one, Nat.div_one]
  have : B ∈ AddSubgroup.zmultiples (g • B) := by
    rw [AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (nsmul_mem (AddSubgroup.mem_zmultiples B) g))
      (by rw [Nat.card_zmultiples, Nat.card_zmultiples, o, hB])]
    exact AddSubgroup.mem_zmultiples B
  obtain ⟨j, hj⟩ := (mem_multiples_iff_mem_zmultiples).2 this
  have e' : c • m • (B + T) = (GF.ofNat l (m * c * j)).val • g • B := by
    have hj : j • g • B = B := hj
    rw [GF.val_ofNat, ← o, mod_addOrderOf_nsmul, mul_nsmul', hj, smul_comm, nsmul_add, ← hT,
      addOrderOf_nsmul_eq_zero, add_zero, mul_nsmul']
  exact ⟨_, e', fun k e => GF.ext (nsmul_injOn_Iio_addOrderOf (by rw [o]; exact k.val_lt)
    (by rw [o]; exact GF.val_lt _) (e.symm.trans e'))⟩

end Standards
