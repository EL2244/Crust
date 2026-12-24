import Shared.Algebra.MvPolynomial.Functions

/-!
# Dickson's theorem

After an affine change of variables, a quadratic function over the field with two elements is an inner product of `2 m`
variables plus an affine function of the others. The proof splits off one product of two affine functions at a time.
-/

noncomputable section

open Finset

variable {σ ι R : Type*} [Fintype σ] [CommRing R]

theorem HasDegreeLE.apply_add_sum {f : (σ → R) → R} (hf : HasDegreeLE f 1) (x : σ → R) (I : Finset ι) (c : ι → R)
    (u : ι → σ → R) : f (x + ∑ j ∈ I, c j • u j) = f x + ∑ j ∈ I, c j * (f (u j) - f 0) := by
  obtain ⟨a, b, h⟩ := hasDegreeLEIn_one_iff.1 hf
  simp [h, mul_add, sum_add_distrib, mul_sum, mul_left_comm (c _), add_right_comm _ b, sum_comm (s := I)]

theorem HasDegreeLE.apply_add {f : (σ → R) → R} (hf : HasDegreeLE f 1) (x y : σ → R) : f (x + y) = f x + (f y - f 0) := by
  simpa using hf.apply_add_sum x {()} 1 fun _ => y

variable [DecidableEq σ]

/-- `f = ∑ a j * b j + l` with affine `a j`, `b j` and `l`, where the `a j` and `b j` can be set freely without changing `l`.
The last field says that `f` has correlation `2 ^ -m` with `l`. -/
structure DicksonForm {m : ℕ} (f : (σ → ZMod 2) → ZMod 2) (a b : Fin m → (σ → ZMod 2) → ZMod 2)
    (l : (σ → ZMod 2) → ZMod 2) : Prop where
  affine_left : ∀ j, HasDegreeLE (a j) 1
  affine_right : ∀ j, HasDegreeLE (b j) 1
  affine : HasDegreeLE l 1
  eq : ∀ x, f x = ∑ j, a j x * b j x + l x
  free : ∀ x (α β : Fin m → ZMod 2), ∃ y, (∀ j, a j y = α j) ∧ (∀ j, b j y = β j) ∧ l y = l x
  correlation : 2 ^ m * ∑ x, (if f x = l x then 1 else -1 : ℤ) = 2 ^ Fintype.card σ

private def HasPeriod (f : (σ → ZMod 2) → ZMod 2) (w : σ → ZMod 2) : Prop := ∀ x, f (x + w) = f x

private theorem exists_dicksonForm_periods {f : (σ → ZMod 2) → ZMod 2} (hf : HasDegreeLE f 2) :
    ∃ (m : ℕ) (a b : Fin m → _) (l : _), DicksonForm f a b l ∧
      ∀ w, HasPeriod f w → (∀ j, HasPeriod (a j) w) ∧ (∀ j, HasPeriod (b j) w) ∧ HasPeriod l w := by
  classical
  induction hk : #{w | ¬HasPeriod f w} using Nat.strong_induction_on generalizing f with | _ k ih
  have bit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  by_cases H : ∀ u v, f (u + v) - f u = f v - f 0
  · have : HasDegreeLE (fun x => f x - f 0) 1 := LinearMap.hasDegreeLE
      { toFun := fun x => f x - f 0
        map_add' := fun u v => by linear_combination H u v
        map_smul' := fun c x => by obtain rfl | rfl := bit c <;> simp }
    exact ⟨0, 0, 0, f, ⟨(·.elim0), (·.elim0), by simpa using this.add (.const (f 0)), by simp,
      fun x _ _ => ⟨x, (·.elim0), (·.elim0), rfl⟩, by simp⟩, fun w h => ⟨(·.elim0), (·.elim0), h⟩⟩
  simp only [not_forall] at H
  obtain ⟨u, v, H⟩ := H
  have twice (x w : σ → ZMod 2) : x + w + w = x :=
    funext fun i => (by decide : ∀ s t : ZMod 2, s + t + t = s) (x i) (w i)
  have swap : ∀ s t : ZMod 2, s - t = t - s := by decide
  have one := (bit _).resolve_left (sub_ne_zero.2 H)
  -- The two differences of `f` change by `1` in one of the directions `u`, `v`, and are constant in the other.
  obtain ⟨A, eA⟩ : ∃ A : _ → ZMod 2, ∀ x, f (x + v) - f x = A x := ⟨_, fun _ => rfl⟩
  obtain ⟨B, eB⟩ : ∃ B : _ → ZMod 2, ∀ x, f (x + u) - f x = B x := ⟨_, fun _ => rfl⟩
  have hA : HasDegreeLE A 1 := (hf.difference v).congr eA
  have hB : HasDegreeLE B 1 := (hf.difference u).congr eB
  have Au (x) : A (x + u) = A x + 1 := by rw [hA.apply_add, ← eA u, ← eA 0, zero_add, one]
  have Bv (x) : B (x + v) = B x + 1 := by rw [hB.apply_add, ← eB v, ← eB 0, zero_add, add_comm v]; linear_combination one
  have Av (x) : A (x + v) = A x := by rw [← eA, twice, swap, eA]
  have Bu (x) : B (x + u) = B x := by rw [← eB, twice, swap, eB]
  have pA {w} (h : HasPeriod f w) : HasPeriod A w := fun x => by rw [← eA, add_right_comm, h, h, eA]
  have pB {w} (h : HasPeriod f w) : HasPeriod B w := fun x => by rw [← eB, add_right_comm, h, h, eB]
  -- What is left after removing their product has `u` and `v` as new periods.
  obtain ⟨g, eg⟩ : ∃ g : _ → ZMod 2, ∀ x, f x - A x * B x = g x := ⟨_, fun _ => rfl⟩
  have gu : HasPeriod g u := fun x => by rw [← eg, ← eg, Au, Bu]; linear_combination eB x
  have gv : HasPeriod g v := fun x => by rw [← eg, ← eg, Av, Bv]; linear_combination eA x
  have pg {w} (h : HasPeriod f w) : HasPeriod g w := fun x => by rw [← eg, h, pA h, pB h, eg]
  have fewer : #{w | ¬HasPeriod g w} < k := by
    have fu : ¬HasPeriod f u := fun h => by simpa using (Au 0).symm.trans (pA h 0)
    rw [← hk]
    refine card_lt_card ((ssubset_iff_of_subset fun w => ?_).2 ⟨u, by simp [fu, gu]⟩)
    simpa using mt (@pg w)
  obtain ⟨m, a, b, l, D, P⟩ := ih _ fewer ((hf.sub (hA.mul hB)).congr eg) rfl
  refine ⟨m + 1, Fin.cons A a, Fin.cons B b, l, ⟨Fin.cases hA D.affine_left, Fin.cases hB D.affine_right, D.affine,
    fun x => ?_, fun x α β => ?_, ?_⟩,
    fun w h => ⟨Fin.cases (pA h) (P w (pg h)).1, Fin.cases (pB h) (P w (pg h)).2.1, (P w (pg h)).2.2⟩⟩
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; linear_combination eg x + D.eq x
  · obtain ⟨y, ha, hb, hl⟩ := D.free x (α ·.succ) (β ·.succ)
    obtain ⟨⟨au, bu, lu⟩, av, bv, lv⟩ := And.intro (P u gu) (P v gv)
    obtain ⟨s, hs⟩ : ∃ s, α 0 = A y + s := ⟨α 0 - A y, by ring⟩
    obtain ⟨t, ht⟩ : ∃ t, β 0 = B y + t := ⟨β 0 - B y, by ring⟩
    unfold HasPeriod at au bu lu av bv lv
    refine ⟨y + s • u + t • v, ?_⟩
    obtain rfl | rfl := bit s <;> obtain rfl | rfl := bit t <;>
      simp [Fin.forall_fin_succ, hs, ht, Au, Av, Bu, Bv, au, av, bu, bv, lu, lv, ha, hb, hl]
  · have four : ∀ s t c e : ZMod 2, ((if c + s * t = e then 1 else -1) + (if c + (s + 1) * t = e then 1 else -1) +
        ((if c + s * (t + 1) = e then 1 else -1) + (if c + (s + 1) * (t + 1) = e then 1 else -1)) : ℤ) =
          2 * if c = e then 1 else -1 := by decide
    have double (φ : (σ → ZMod 2) → ℤ) (w) : 2 * ∑ x, φ x = ∑ x, (φ x + φ (x + w)) := by
      rw [sum_add_distrib, two_mul]; exact congrArg _ (Equiv.sum_comp (Equiv.addRight w) φ).symm
    have ef (x) : f x = g x + A x * B x := by linear_combination eg x
    rw [← D.correlation, pow_succ, mul_assoc]
    refine congrArg _ (mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_)
    rw [double _ u, double _ v, mul_sum]
    exact sum_congr rfl fun x _ => by
      simp only [ef, gu _, gv _, (P u gu).2.2 _, (P v gv).2.2 _, Au, Av, Bu, Bv, four]

/-- **Dickson's theorem.** -/
theorem HasDegreeLE.exists_dicksonForm {f : (σ → ZMod 2) → ZMod 2} (hf : HasDegreeLE f 2) :
    ∃ (m : ℕ) (a b : Fin m → _) (l : _), DicksonForm f a b l :=
  have ⟨m, a, b, l, h, _⟩ := exists_dicksonForm_periods hf
  ⟨m, a, b, l, h⟩

/-- On some affine subspace, a quadratic function with `m` products is the inner product plus a constant. -/
theorem DicksonForm.exists_restriction {m : ℕ} {f l : (σ → ZMod 2) → ZMod 2} {a b : Fin m → (σ → ZMod 2) → ZMod 2}
    (D : DicksonForm f a b l) : ∃ (x : σ → ZMod 2) (u v : Fin m → σ → ZMod 2), ∀ α β : Fin m → ZMod 2,
      f (x + ∑ j, α j • u j + ∑ j, β j • v j) = ∑ j, α j * β j + f x := by
  obtain ⟨x, ax, bx, -⟩ := D.free 0 0 0
  choose u au bu lu using fun i => D.free 0 (fun j => a j 0 + if i = j then 1 else 0) (b · 0)
  choose v av bv lv using fun i => D.free 0 (a · 0) fun j => b j 0 + if i = j then 1 else 0
  exact ⟨x, u, v, fun α β => by
    simp [D.eq, (D.affine_left _).apply_add_sum, (D.affine_right _).apply_add_sum, D.affine.apply_add_sum, ax, bx, au,
      bu, lu, av, bv, lv]⟩
