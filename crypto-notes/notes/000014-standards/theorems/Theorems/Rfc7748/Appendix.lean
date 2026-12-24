import Theorems.Rfc7748.Functions

/-! Appendix A.1 to A.3. -/
namespace Standards.Rfc7748
open Montgomery
set_option exponentiation.threshold 448

theorem hasCofactor_iff {n h : ℕ} : HasCofactor n h ↔ ∃ l : ℕ, l.Prime ∧ n = h * l ∧ h ≠ 0 := by
  rw [HasCofactor, isPrime_iff]
  refine ⟨fun ⟨d, e⟩ => ⟨_, e, (Nat.mul_div_cancel' d).symm, by rintro rfl; exact Nat.not_prime_zero (n.div_zero ▸ e)⟩, ?_⟩
  rintro ⟨l, hl, rfl, h0⟩
  exact ⟨⟨_, rfl⟩, by rwa [Nat.mul_div_cancel_left _ h0.bot_lt]⟩

variable {p : ℕ}

private theorem find?_elements {f : GF p → Bool} {x : GF p} :
    (GF.elements p).find? f = some x ↔ f x ∧ ∀ y, f y → x.val ≤ y.val := by
  rw [List.find?_eq_some_iff_getElem]
  have get (j) (h : j < (GF.elements p).length) : ((GF.elements p)[j]).val = j :=
    congrArg Fin.val (List.getElem_finRange h)
  have len (w : GF p) : w.val < (GF.elements p).length := w.val_lt.trans_eq List.length_finRange.symm
  simp only [Bool.not_eq_true', ← Bool.not_eq_true]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, len x, GF.ext (get ..), fun j hj e => ?_⟩⟩
  · rintro ⟨i, hi, rfl, h⟩ w e
    exact le_of_not_gt fun lt => h w.val (get i hi ▸ lt) (by rwa [GF.ext (get _ (len w))])
  · have := h _ e; rw [get] at this; omega

variable [NeZero p]

/-- The searches give the minimal value. -/
theorem find1Mod4_eq_some (h) {A : GF p} :
    find1Mod4 p h = some A ↔ Suitable 8 4 A ∧ ∀ A' : GF p, Suitable 8 4 A' → A.val ≤ A'.val := by
  simp only [find1Mod4, find?_elements, decide_eq_true_eq]

theorem find3Mod4_eq_some (h) {A : GF p} :
    find3Mod4 p h = some A ↔ Suitable 4 4 A ∧ ∀ A' : GF p, Suitable 4 4 A' → A.val ≤ A'.val := by
  simp only [find3Mod4, find?_elements, decide_eq_true_eq]

variable [GF.OddPrime p]

/-- `Suitable` speaks of the groups of the curve and of its twist by any nonsquare. -/
theorem suitable_iff {h h' : ℕ} {A B : GF p} (hB : ¬IsSquare B) : Suitable h h' A ↔ 2 < A.val ∧ A.val % 4 = 2 ∧
    HasCofactor (Nat.card (Montgomery.mk A 1).Point) h ∧ HasCofactor (Nat.card (Montgomery.mk A B).Point) h' := by
  rw [Suitable, curveOrder_eq A one_ne_zero .one, (twistOrder_eq A hB).1]
  exact and_congr_right fun lt => and_congr_left' (by omega)

/-- Such an `A` is neither 2 nor -2, as section 3 asks. -/
theorem Suitable.smooth {h h' : ℕ} {A : GF p} (s : Suitable h h' A) : (Montgomery.mk A 1).Smooth := by
  have := (GF.OddPrime.prime (p := p)).eq_two_or_odd; have lt := GF.OddPrime.two_lt (p := p)
  have two : (2 : GF p).val = 2 := Nat.mod_eq_of_lt lt
  refine ⟨GF.two_ne_zero', one_ne_zero, fun e => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := s
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e.trans (show (4 : GF p) = 2 ^ 2 by norm_num)) with rfl | rfl
  · omega
  · rw [GF.val_neg, two, Nat.mod_eq_of_lt (by omega)] at h₁ h₂; omega

private theorem klein {G} [AddCommGroup G] {a b : G} (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (n : a ≠ b) : 4 ∣ Nat.card G := by
  let g (x : G) (h : x + x = 0) := ZMod.lift 2 ⟨zmultiplesHom G x, by simpa [two_zsmul] using h⟩
  have one (x h) : g x h 1 = x := by simpa using ZMod.lift_coe 2 ⟨zmultiplesHom G x, _⟩ 1
  have : a + b ≠ 0 := fun e => n (add_left_cancel (ha.trans e.symm))
  have cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  simpa using AddSubgroup.card_dvd_of_injective _ <| (injective_iff_map_eq_zero ((g a ha).coprod (g b hb))).2
    fun (i, j) => by rcases cases i with rfl | rfl <;> rcases cases j with rfl | rfl <;> simp [*]

theorem four_dvd_card (M : Montgomery (GF p)) [M.Smooth] : 4 ∣ Nat.card M.Point := by
  have two := Smooth.two (M := M); have hB := Smooth.B (M := M)
  let T (u) (e : u * (u ^ 2 + M.A * u + 1) = 0) : M.Point := ⟨some (u, 0), by rw [OnCurve]; linear_combination -e⟩
  have double (u e) : T u e + T u e = 0 := Subtype.ext (show M.add (some (u, 0)) (some (u, 0)) = none by simp [Montgomery.add])
  -- A point with u = 1 or u = -1 has order four.
  have four (u v) (hu : u ^ 2 = 1) (c : M.OnCurve (some (u, v))) : 4 ∣ Nat.card M.Point := by
    have v0 : v ≠ 0 := by
      rintro rfl; apply Smooth.A (M := M); rw [OnCurve] at c; grind
    have e : (⟨_, c⟩ + ⟨_, c⟩ : M.Point) = T 0 (by simp) := by
      have n : ¬v = -v := fun e => mul_ne_zero two v0 (by linear_combination e)
      have c' : M.OnCurve (M.add (some (u, v)) (some (u, v))) := (⟨_, c⟩ + ⟨_, c⟩ : M.Point).2
      refine Subtype.ext (show M.add (some (u, v)) (some (u, v)) = some (0, 0) from ?_)
      simp only [Montgomery.add, n, and_false, ite_false, ite_true] at c' ⊢
      have z : M.B * ((3 * u ^ 2 + 2 * M.A * u + 1) / (2 * M.B * v)) ^ 2 - M.A - u - u = 0 := by
        rw [OnCurve] at c; field_simp; grind
      rw [z] at c' ⊢
      generalize _ * (u - 0) - v = w at c' ⊢
      rw [show w = 0 by simpa [OnCurve, hB] using c']
    refine (addOrderOf_eq_prime_pow (p := 2) (n := 1) (x := (⟨_, c⟩ : M.Point)) ?_ ?_).symm.dvd.trans
      (addOrderOf_dvd_natCard _)
    · rw [pow_one, two_nsmul, e]; exact fun e => nomatch congrArg Subtype.val e
    · rw [show 2 ^ (1 + 1) = 2 + 2 from rfl, add_nsmul, two_nsmul, e]; exact double 0 (by simp)
  by_cases h₁ : IsSquare ((M.A + 2) * M.B)
  · obtain ⟨w, e⟩ := h₁
    exact four 1 (w / M.B) (by simp) (by rw [OnCurve]; field_simp; linear_combination -e)
  by_cases h₂ : IsSquare ((M.A - 2) * M.B)
  · obtain ⟨w, e⟩ := h₂
    exact four (-1) (w / M.B) (by simp) (by rw [OnCurve]; field_simp; linear_combination -e)
  -- Otherwise u² + A u + 1 has a root r, and the points of order two generate a group of four.
  obtain ⟨w, e⟩ := GF.isSquare_mul h₁ h₂
  obtain ⟨r, hr⟩ : ∃ r, r ^ 2 + M.A * r + 1 = 0 :=
    ⟨(w / M.B - M.A) / 2, by field_simp; linear_combination -e⟩
  exact klein (double 0 (by simp)) (double r (by simp [hr])) (fun e => nomatch congrArg Subtype.val e)
    (fun e => nomatch congrArg Subtype.val e) fun e => by cases e; simp at hr

/-- Both numbers of points are multiples of four, and for `p = 1 mod 4` exactly one is a multiple of eight. -/
theorem minimal_cofactors {A : GF p} (hA : A ^ 2 ≠ 4) : 4 ∣ curveOrder A ∧ 4 ∣ twistOrder A ∧
    (p % 4 = 1 → (8 ∣ curveOrder A ↔ ¬8 ∣ twistOrder A)) := by
  obtain ⟨B, hB⟩ := FiniteField.exists_nonsquare (F := GF p)
    (by rw [ringChar.eq (GF p) p]; exact GF.OddPrime.two_lt.ne')
  have := (twistOrder_eq A hB).2
  have := (GF.OddPrime.prime (p := p)).eq_two_or_odd; have := GF.OddPrime.two_lt (p := p)
  have := curveOrder_eq A one_ne_zero .one ▸ @four_dvd_card _ _ _ ⟨A, 1⟩ ⟨GF.two_ne_zero', one_ne_zero, hA⟩
  omega

theorem suitable_curve25519 : Suitable 8 4 curve25519.A := by
  have e := (curveOrder_eq curve25519.A one_ne_zero .one).trans order_curve25519.2
  refine ⟨by decide +kernel, by decide +kernel, hasCofactor_iff.2 ⟨_, primes25519.2.1, e, by decide⟩,
    hasCofactor_iff.2 ⟨_, primes25519.2.2, ?_, by decide⟩⟩
  rw [twistOrder, e]; decide +kernel

theorem suitable_curve448 : Suitable 4 4 curve448.A := by
  have e := (curveOrder_eq curve448.A one_ne_zero .one).trans order_curve448.2
  refine ⟨by decide +kernel, by decide +kernel, hasCofactor_iff.2 ⟨_, primes448.2.1, e, by decide⟩,
    hasCofactor_iff.2 ⟨_, primes448.2.2, ?_, by decide⟩⟩
  rw [twistOrder, e]; decide +kernel

theorem findBasepoint_eq_some {A u : GF p} [(Montgomery.mk A 1).Smooth] {order : ℕ} : findBasepoint A order = some u ↔
    let inSubgroup (u) := u ≠ 0 ∧ ∃ v, ∃ P : (Montgomery.mk A 1).Point, P.1 = some (u, v) ∧ order • P = 0
    inSubgroup u ∧ ∀ u', inSubgroup u' → u.val ≤ u'.val := by
  have (u : GF p) : (u.val > 0 ∧ ∃ v ∈ GF.elements p, v ^ 2 = u ^ 3 + A * u ^ 2 + u ∧
      Montgomery.mul { A, B := 1 } order (some (u, v)) = none) ↔
      u ≠ 0 ∧ ∃ v, ∃ P : (Montgomery.mk A 1).Point, P.1 = some (u, v) ∧ order • P = 0 :=
    and_congr (Nat.pos_iff_ne_zero.trans (not_congr ⟨fun e => GF.ext (e.trans (Nat.zero_mod p).symm),
        by rintro rfl; exact Nat.zero_mod p⟩)) <| exists_congr fun v =>
      ⟨fun ⟨_, c, e⟩ => ⟨⟨some (u, v), (one_mul _).trans c⟩, rfl, Subtype.ext ((Point.val_nsmul ..).trans e)⟩,
       fun ⟨P, hP, e⟩ => ⟨GF.mem_elements v, (one_mul _).symm.trans (hP ▸ P.2 :),
        hP ▸ (Point.val_nsmul ..).symm.trans (congrArg Subtype.val e)⟩⟩
  simp only [findBasepoint, find?_elements, decide_eq_true_eq, this]

/-- A point that `l` kills is fixed by the ladder for `l + 1`. -/
private theorem findBasepoint_eq {A a24 u v : GF p} [(Montgomery.mk A 1).Smooth] {bits l : ℕ}
    (P : (Montgomery.mk A 1).Point) (hP : P.1 = some (u, v)) (order : addOrderOf P = l)
    (h : p ≤ 2 ^ bits ∧ 4 * a24 = A - 2 ∧ l + 1 < 2 ^ bits ∧ u ≠ 0 ∧
      ∀ i < u.val, ladder bits a24 (l + 1) (.ofNat p i) = .ofNat p i → GF.ofNat p i = 0) : findBasepoint A l = some u := by
  obtain ⟨hp, ha, hl, u0, h⟩ := h
  refine findBasepoint_eq_some.2 ⟨⟨u0, v, P, hP, order ▸ addOrderOf_nsmul_eq_zero P⟩, fun u' ⟨n, v', Q, hQ, e⟩ =>
    le_of_not_gt fun lt => n ?_⟩
  obtain ⟨R, rfl⟩ := Point.equivAffine.surjective Q
  have U (R) : uCoordinate _ R = u₀ (Point.equivAffine (M := ⟨A, 1⟩) R).1 := by cases R <;> rfl
  have := ladder_eq (M := ⟨A, 1⟩) hp ha hl R
  rw [U, U, map_nsmul, succ_nsmul, e, zero_add, hQ] at this
  simpa only [GF.ofNat_val] using h _ lt (by rwa [GF.ofNat_val])

theorem findBasepoint_curve25519 : findBasepoint curve25519.A curve25519.order = some curve25519.P.1 :=
  have : Smooth ⟨curve25519.A, 1⟩ := inferInstanceAs curve25519.Smooth
  findBasepoint_eq (bits := 255) (a24 := a24_25519) curve25519.base rfl order_curve25519.1 (by decide +kernel)

theorem findBasepoint_curve448 : findBasepoint curve448.A curve448.order = some curve448.P.1 :=
  have : Smooth ⟨curve448.A, 1⟩ := inferInstanceAs curve448.Smooth
  findBasepoint_eq (bits := 448) (a24 := a24_448) curve448.base rfl order_curve448.1 (by decide +kernel)

end Standards.Rfc7748
