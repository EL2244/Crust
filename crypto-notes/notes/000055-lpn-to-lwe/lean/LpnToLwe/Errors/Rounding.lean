import LpnToLwe.Definitions
import LpnToLwe.Errors.Interval
import LpnToLwe.Errors.Rows

/-!
# From errors to rounding

Let `Q = p Δ`. An equation `b = ⟨a, x⟩ + e` says that `(b, -a)` has the inner product `e` with the secret `(1, x)`. If
`e` is uniform on `{0, …, Δ - 1}` and we add `Δ o` to `b` for a uniform `o < p`, then this inner product is uniform, and
we know that it rounds to `o`. A random change of basis makes the first entry of the secret uniform too. The paper takes
any invertible matrix for this, and we take the shear that turns `(1, x)` into `(1 + ⟨r, x⟩, x)`.
-/

noncomputable section
namespace LpnToLwe
open Matrix

section Ring
variable {R : Type} [CommRing R] {k : ℕ}

/-- The row `(b, -a)` after the change of basis `r`. -/
def sheared (r : Fin k → R) : (Fin k → R) × R ≃+ (Fin (k + 1) → R) where
  toFun q := vecCons q.2 (-q.1 - q.2 • r)
  invFun v := (-vecTail v - vecHead v • r, vecHead v)
  left_inv q := by simp
  right_inv v := by simp
  map_add' q q' := by
    rw [cons_add_cons, Prod.fst_add, Prod.snd_add, add_smul]
    congr 1
    abel

theorem sheared_dotProduct (r x : Fin k → R) (q : (Fin k → R) × R) :
    sheared r q ⬝ᵥ vecCons (1 + r ⬝ᵥ x) x = q.2 - q.1 ⬝ᵥ x := by
  refine (cons_dotProduct_cons _ _ _ _).trans ?_
  rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

variable [Finite R]

/-- The new secret is uniform unless no entry of `x` is a unit. -/
theorem close_sheared_secret (units : (unif R).pr (¬IsUnit ·) ≤ 1 / 2) : Close ((1 / 2) ^ k) (unif (Fin (k + 1) → R))
    ((unif (Fin k → R)).bind fun r => law fun x => vecCons (1 + r ⬝ᵥ x) x) := by
  classical
  have uniform (x : Fin k → R) (h : ¬∀ i, ¬IsUnit (x i)) :
      (law fun y => vecCons y x) = law fun r : Fin k → R => vecCons (1 + r ⬝ᵥ x) x := by
    obtain ⟨i, u, hu⟩ := not_forall_not.1 h
    have : (law fun r : Fin k → R => r ⬝ᵥ x) = unif R :=
      law_of_surjective (.mk' (· ⬝ᵥ x) fun _ _ => add_dotProduct _ _ _) fun y =>
        ⟨Pi.single i (y * ↑u⁻¹), by simp [← hu]⟩
    exact (law_comp ((law_comp this (1 + ·)).trans (law_add_left 1)) _).symm
  have close := (Close.of_bad (unif _) uniform).mono (δ := (1 / 2) ^ k) <| by
    rw [pr_unif_forall (¬IsUnit ·), Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) units k
  convert close using 1
  exacts [(law_id.symm.trans (law_finCons _)).trans (Law.bind_comm _ _ _), Law.bind_comm _ _ _]

end Ring

/-- Modulo a power of two, one of `y` and `y + 1` is a unit. -/
theorem pr_not_isUnit (J : ℕ) : (unif (ZMod (2 ^ J))).pr (¬IsUnit ·) ≤ 1 / 2 := by
  have unit {d : ℕ} (odd : Odd d) : IsUnit (d : ZMod (2 ^ J)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (odd.coprime_two_right.pow_right J)
  have next (y : ZMod (2 ^ J)) (h : ¬IsUnit y) : IsUnit (y + 1) := by
    simpa using unit (d := y.val + 1) (Nat.odd_add_one.2 fun odd => h (by simpa using unit odd))
  linarith [((unif _).pr_mono next).trans_eq (pr_unif_comp (law_add_right 1) IsUnit),
    (unif (ZMod (2 ^ J))).pr_not IsUnit]

variable {Q p Δ k m S R : ℕ} [NeZero Q] [NeZero p] [NeZero Δ] {ε β : ℝ} {χ : Law (ZMod Q)}

/-- A uniform residue is `Δ o + w` for a uniform `o < p` and a uniform `w < Δ`, and it rounds to `o`. -/
theorem ex_unif_rounded (hQ : Q = p * Δ) (φ : ZMod Q → ZMod p → ℝ) :
    ((unif (ZMod Q)).ex fun y => φ y (y.val * p / Q : ℕ)) =
      (unif (ZMod p)).ex fun o => (interval Q Δ).ex fun w => φ (Δ * o.val + w) o := by
  let join (q : ZMod p × Fin Δ) : ZMod Q := Δ * q.1.val + q.2.val
  have value (q) : (join q).val = Δ * q.1.val + q.2.val := by
    rw [← ZMod.val_cast_of_lt (n := Q) (a := Δ * q.1.val + q.2.val) (by nlinarith [q.1.val_lt, q.2.2])]
    simp only [join, Nat.cast_add, Nat.cast_mul]
  have rounds (q) : (((join q).val * p / Q : ℕ) : ZMod p) = q.1 := by
    rw [value, hQ, mul_comm p, Nat.mul_div_mul_right _ _ (NeZero.pos p), Nat.mul_add_div (NeZero.pos Δ),
      Nat.div_eq_of_lt q.2.2, add_zero, ZMod.natCast_zmod_val]
  have bijective : join.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun q q' h => ?_, by simp [hQ]⟩
    have first : q.1 = q'.1 := by rw [← rounds q, h, rounds]
    exact Prod.ext first (Fin.ext (by simpa [value, first] using congrArg ZMod.val h))
  rw [← ex_unif_comp (law_bijective bijective), ex_unif_pair]
  simp only [rounds]
  rfl

variable (p) in
/-- One sample of learning with rounding. -/
def roundedRow (x : Fin k → ZMod Q) : Law ((Fin k → ZMod Q) × ZMod p) :=
  law fun a : Fin k → ZMod Q => (a, ((a ⬝ᵥ x).val * p / Q : ℕ))

omit [NeZero p] in
theorem lwr_map_rows : (lwr Q p k m).map rows = (unif _).bind fun x => (roundedRow p x).iid (Fin m) :=
  (Law.bind_comm (unif (Matrix (Fin m) (Fin k) (ZMod Q))) (unif (Fin k → ZMod Q)) _).trans <| Law.bind_congr _ fun x =>
    law_pi_eq_pi fun (_ : Fin m) (a : Fin k → ZMod Q) => (a, (((a ⬝ᵥ x).val * p / Q : ℕ) : ZMod p))

variable (Δ) in
/-- The reduction for one equation `(a, b)`: add `Δ o` to `b`, change the basis, and claim that the result rounds
to `o`. -/
def toRounded (r : Fin k → ZMod Q) (o : ZMod p) (q : (Fin k → ZMod Q) × ZMod Q) : (Fin (k + 1) → ZMod Q) × ZMod p :=
  (sheared r (q.1, Δ * o.val + q.2), o)

omit [NeZero p] [NeZero Δ] in
theorem equation_map_toRounded (r x : Fin k → ZMod Q) (o : ZMod p) (χ : Law (ZMod Q)) :
    (equation x χ).map (toRounded Δ r o) =
      (equation x (χ.map ((Δ : ZMod Q) * o.val + ·))).map fun q => (sheared r q, o) := by
  ext φ
  simp only [equation, toRounded, Law.ex_map, Law.ex_bind, ex_law, add_left_comm]

/-- An equation whose error is uniform on the interval becomes a sample of learning with rounding. -/
theorem toRounded_interval (hQ : Q = p * Δ) (r x : Fin k → ZMod Q) :
    ((unif (ZMod p)).bind fun o => (equation x (interval Q Δ)).map (toRounded Δ r o)) =
      roundedRow p (vecCons (1 + r ⬝ᵥ x) x) := by
  simp only [equation_map_toRounded]
  ext φ
  rw [roundedRow, ex_law, ← ex_unif_comp (law_bijective (sheared r).bijective), ← equation_unif x]
  simp only [equation, Law.ex_bind, ex_law, sheared_dotProduct, add_sub_cancel_left]
  exact (ex_unif_rounded hQ fun y o => (unif _).ex fun a => φ (sheared r (a, a ⬝ᵥ x + y), o)).symm

omit [NeZero Δ] in
/-- A uniform equation stays uniform. -/
theorem toRounded_unif (r : Fin k → ZMod Q) :
    ((unif (ZMod p)).bind fun o => (unif _).map (toRounded Δ r o)) = unif _ := by
  rw [← equation_unif (0 : Fin k → ZMod Q)]
  simp only [equation_map_toRounded]
  simp only [unif_map, law_add_left, equation_unif]
  rw [← law_id (Ω := _ × ZMod p), law_prod']
  exact Law.bind_congr _ fun o => law_comp (law_bijective (sheared r).bijective) (·, o)

/-- A rare and small error can be replaced by one that is uniform on the interval. -/
theorem HardLWE.uniform_error (h : HardLWE S ε k m χ) (rare : RareError R β χ) (hβ : 3 * β ≤ 1 / 2) (hR : 2 * R ≤ Δ)
    (hΔ : Δ ≤ Q) (t : ℕ) : HardLWE S (m * (3 * β) ^ t + ε) k m (interval Q Δ) :=
  let ⟨offset, close⟩ := rare.exists_offset hβ hR hΔ t
  (h.signed_offset offset inward_mul_self).of_close close

/-- An error that is uniform on the interval can be replaced by rounding, in one more dimension. -/
theorem HardLWE.rounding (h : HardLWE S ε k m (interval Q Δ)) (hQ : Q = p * Δ)
    (units : (unif (ZMod Q)).pr (¬IsUnit ·) ≤ 1 / 2) : (lwr Q p (k + 1) m).map rows ≋[S, (1 / 2) ^ k + ε] unif _ := by
  have for_each_basis (r : Fin k → ZMod Q) :
      ((unif _).bind fun x => (roundedRow p (vecCons (1 + r ⬝ᵥ x) x)).iid (Fin m)) ≋[S, ε] unif _ :=
    AffIndist.rowwise h (unif (ZMod p)) (toRounded Δ r)
      (fun _ => ((Affine.of_hom (sheared r).toAddMonoidHom).comp (by fun_prop)).prodMk (.const _))
      (fun x _ => toRounded_interval hQ r x) (toRounded_unif r)
  have secret := (close_sheared_secret (k := k) units).bind_left fun x => (roundedRow p x).iid (Fin m)
  exact (secret.affIndist.trans (AffIndist.bind (unif _) for_each_basis)).congr lwr_map_rows.symm (Law.bind_const _ _)

end LpnToLwe
