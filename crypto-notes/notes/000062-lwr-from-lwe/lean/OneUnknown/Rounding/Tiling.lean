import OneUnknown.Background.Samples

/-!
# The rounding intervals tile the residues

This is equation (3.1). For `q = k p`, every residue is `k w - e` for exactly one rounded value `w` and one rounding
error `e`, and it rounds to `w`.
-/

noncomputable section
namespace OneUnknown

variable {q k p : ℕ} {ι : Type} [Fintype ι]

/-- The residue `k w` for which the rounded value `w` stands. -/
def lift (q k : ℕ) (w : ZMod p) : ZMod q := k * w.val

/-- The rounding error `k ⌊x⌉ - x`, as an integer. -/
def errorOf (k p : ℕ) (o : ℤ) (x : ZMod q) : ℤ := o / p - (x.val + o / p) % k

/-- Any representative of `x` can be used to round it. -/
theorem roundTo_intCast [NeZero q] (o x : ℤ) : roundTo p o (x : ZMod q) = ((p * x + o) / q : ℤ) := by
  rw [roundTo, ZMod.val_intCast, show p * (x % q) + o = p * x + o + q * (-(p * (x / q))) by rw [Int.emod_def]; ring,
    Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 (NeZero.ne q))]
  simp

theorem roundTo_intCast_of_dvd [NeZero q] [NeZero p] (hq : q = k * p) (o x : ℤ) :
    roundTo p o (x : ZMod q) = ((x + o / p) / k : ℤ) := by
  rw [roundTo_intCast, hq, Nat.cast_mul, mul_comm (k : ℤ), ← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg p),
    add_comm _ o, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 (NeZero.ne p)), add_comm]

theorem lift_intCast [NeZero p] (hq : q = k * p) (w : ℤ) : lift q k (w : ZMod p) = k * w := by
  have zero : (k * p : ZMod q) = 0 := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_self]
  rw [lift, ← Int.cast_natCast (ZMod.val _), ZMod.val_intCast, Int.emod_def]
  push_cast
  linear_combination -((w / p : ℤ) : ZMod q) * zero

variable [NeZero q] [NeZero p]

theorem lift_roundTo (hq : q = k * p) (o : ℤ) (x : ZMod q) : lift q k (roundTo p o x) = x + errorOf k p o x := by
  have rounded := roundTo_intCast_of_dvd hq o x.val
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at rounded
  rw [rounded, lift_intCast hq, errorOf, Int.emod_def]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

variable [NeZero k]

/-- The rounded value and the rounding error of a uniform residue are independent, and have the laws one expects. -/
theorem law_roundTo_errorOf (hq : q = k * p) (o : ℤ) :
    (law fun x : ZMod q => (roundTo p o x, errorOf k p o x)) = (unif (ZMod p)).prod (roundingError k p o) := by
  have positive : (0 : ℤ) < k := Int.natCast_pos.2 (NeZero.pos k)
  let place (x : ZMod q) : Fin k :=
    ⟨((x.val + o / p) % k).toNat, by have := Int.emod_lt_of_pos (x.val + o / p) positive; omega⟩
  have error (x : ZMod q) : errorOf k p o x = o / p - (place x).val := by
    rw [errorOf, Int.toNat_of_nonneg (Int.emod_nonneg _ positive.ne')]
  have bijective : Function.Bijective fun x => (roundTo p o x, place x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y same => ?_, by simp [hq, mul_comm]⟩
    obtain ⟨value, position⟩ := Prod.mk.inj same
    have := lift_roundTo hq o x
    rwa [value, lift_roundTo hq, error, error, position, add_left_inj, eq_comm] at this
  simp only [error]
  exact (law_comp (law_bijective bijective) fun y => (y.1, o / p - y.2.val)).trans (law_prod _)

theorem ex_roundTo_errorOf (hq : q = k * p) (o : ℤ) (F : (ι → ZMod p) → (ι → ℤ) → ℝ) :
    𝔼 x : ι → ZMod q, F (roundTo p o ∘ x) (errorOf k p o ∘ x) =
      𝔼 w : ι → ZMod p, 𝔼 e ← (roundingError k p o).iid ι, F w e := by
  have := law_pi_eq_pi fun (_ : ι) (x : ZMod q) => (roundTo p o x, errorOf k p o x)
  rw [law_roundTo_errorOf hq, Law.pi_prod, ← unif_pi] at this
  exact congrArg (·.ex fun y => F (fun i => (y i).1) fun i => (y i).2) this

/-- A rounded uniform vector is uniform. -/
theorem ex_roundTo (hq : q = k * p) (o : ℤ) (F : (ι → ZMod p) → ℝ) :
    𝔼 x : ι → ZMod q, F (roundTo p o ∘ x) = 𝔼 w : ι → ZMod p, F w := by
  simpa only [Law.ex_const] using ex_roundTo_errorOf hq o fun w _ => F w

/-- **The labels can be drawn first.** For uniform `w` and rounding errors `e`, the vector `k w - e` is uniform, and it
rounds to `w`. -/
theorem labels_first (hq : q = k * p) (o : ℤ) (F : (ι → ZMod q) → (ι → ZMod p) → ℝ) :
    𝔼 e ← (modulo q (roundingError k p o)).iid ι, 𝔼 w : ι → ZMod p, F (lift q k ∘ w - e) w =
      𝔼 x : ι → ZMod q, F x (roundTo p o ∘ x) := by
  rw [iid_modulo, Law.ex_map, Law.ex_comm, ← ex_roundTo_errorOf hq]
  fix x
  congr 1
  ext i
  simp [lift_roundTo hq]

end OneUnknown
