import Proof.Claims.Bytes
import Proof.Claims.Derive
import Proof.Twin.Distance
import Proof.Weil.Main

/-! # The fourth-root map on field elements -/
namespace HashToGroup.Claim.FourthRoot
open NistP
open Standards hiding Pt IsAff coords
open HashToGroup.FourthRoot
open Sec1 (clog2)
open HashToGroup.Proof (ConstsFourth nested xchi)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

private theorem isSquare_iff (h : p % 16 = 15) {a : GF p} (ha : a ≠ 0) : IsSquare (-a) ↔ ¬IsSquare a := by
  obtain ⟨-, e, s, -⟩ := sqrt (by omega) a
  refine ⟨fun h1 h2 => GF.not_isSquare (x := -1) (Odd.neg_one_pow (n := p / 2) (Nat.odd_iff.2 (by omega))) ?_,
    fun n => ⟨_, (if_neg (mt e.1 n) ▸ s).symm.trans (pow_two _)⟩⟩
  simpa [neg_div, ha] using h1.div h2

theorem root (h : p % 16 = 15) (s q : GF p) (hs : s ≠ 0) (hq : q ≠ 0) :
    let sq := (ROOT s q).1
    let z := (ROOT s q).2.1
    let r := (ROOT s q).2.2
    (sq ↔ IsSquare s) ∧ z ^ 2 = (if sq then s else -s) ∧ r ^ 2 * q = z ∧ IsSquare (q * r) := by
  obtain ⟨j, hj⟩ : ∃ j, p = 16 * j + 15 := ⟨p / 16, by omega⟩
  have key : (((s * q ^ 2) ^ (2 * j + 1) * s * q) ^ 2 * q) ^ 2 = s * s ^ (p / 2) * (q ^ (p / 2)) ^ 2 := by
    rw [show p / 2 = 8 * j + 7 by omega]; ring
  have one : (q ^ (p / 2)) ^ 2 = 1 := by obtain ⟨-, e⟩ | ⟨-, e⟩ := GF.pow_half q hq <;> simp [e]
  have ne : -s ≠ s := fun e => mul_ne_zero GF.two_ne_zero' hs (by linear_combination -e)
  simp only [ROOT, show (p - 7) / 8 = 2 * j + 1 by omega, key, one, decide_eq_true_eq]
  refine and_assoc.1 ⟨?_, trivial, (s * q ^ 2) ^ (j + 1), by ring⟩
  obtain ⟨a, e⟩ | ⟨a, e⟩ := GF.pow_half s hs <;> simp [a, e, ne]

theorem root_unique (h : p % 16 = 15) (s q z r : GF p) (hs : s ≠ 0) (hq : q ≠ 0)
    (h1 : z ^ 2 = s ∨ z ^ 2 = -s) (h2 : r ^ 2 * q = z) (h3 : IsSquare (q * r)) : (ROOT s q).2 = (z, r) := by
  have := root h s q hs hq
  generalize ROOT s q = out at this ⊢
  obtain ⟨sq, z', r'⟩ := out
  obtain ⟨a0, a1, a2, a3⟩ := this
  -- Two elements with equal squares agree if both become squares under the same factor.
  have sign {c u v : GF p} (hc : c * u ≠ 0) (e : v ^ 2 = u ^ 2) (hu : IsSquare (c * u)) (hv : IsSquare (c * v)) : v = u :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_right fun e => (isSquare_iff h hc).1 (by rwa [e, mul_neg] at hv) hu
  have hz : z ≠ 0 := by rintro rfl; grind
  have hr : r ≠ 0 := by rintro rfl; grind
  have ez : z' = z := by
    refine sign (mul_ne_zero hq hz) ?_ ⟨r * q, by linear_combination -q * h2⟩ ⟨r' * q, by linear_combination -q * a2⟩
    obtain e | e := h1
    · rw [a1, if_pos (a0.2 ⟨z, e.symm.trans (pow_two _)⟩), e]
    · rw [a1, if_neg (mt a0.1 ((isSquare_iff h hs).1 ⟨z, e.symm.trans (pow_two _)⟩)), e]
  exact Prod.ext ez (sign (mul_ne_zero hq hr) (mul_right_cancel₀ hq (a2.trans (ez.trans h2.symm))) h3 a3)

theorem complete_addition (S T : Triple p) (P Q : E.Point) (hP : Represents E S P) (hQ : Represents E T Q) :
    Represents E (ADD E S T) (P + Q) := by
  rw [(twin E).reps_iff] at *
  rw [map_add, Twin.ADD_eq]; exact HashToGroup.Proof.addProj_reps hP hQ

theorem weil (c : GF p) (ψ : AddChar E.Point ℂ) :
    ‖∑ P : E.Point, (P.1.elim 0 fun xy => quadraticChar (GF p) (xy.1 - c) : ℤ) * ψ P‖ ≤ 2 * √p + 1 := by
  let T := twin E
  have χ (a : GF p) : quadraticChar (GF p) a = quadraticChar _ (T.φ a) := by
    simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero, ← T.isSquare_iff]
  let _ := (curve E).instFintypePoint
  refine (congrArg _ (Fintype.sum_equiv T.ψ.toEquiv _ _ fun P => ?_)).trans_le
    (HashToGroup.Proof.weil (curve E) (T.φ c) (ψ.compAddMonoidHom T.ψ.symm))
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P
  · simp [T.ψ_none, show xchi (T.φ c) 0 = 0 from rfl]
  · obtain ⟨h', e⟩ := T.isAff x y h
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, AddChar.coe_compAddMonoidHom, Function.comp_apply,
      AddMonoidHom.coe_coe, AddEquiv.symm_apply_apply, Option.elim, χ, map_sub]
    rw [e]; rfl

variable (h16 : p % 16 = 15)
include h16

theorem isSquare_sqrt2 : IsSquare (ConstsFourth.byRule (curve E) h16).sqrt2 :=
  HashToGroup.Proof.isSquare_root (Admissible.p_mod E) 2

theorem total (uv : GF p × GF p) :
    let P1 := (points E uv).1
    let P2 := (points E uv).2
    Represents E P1 (point E P1) ∧ Represents E P2 (point E P2) ∧
      Represents E (MAP E uv) (point E P1 + point E P2) ∧ FourthRoot.onPairs E uv = point E P1 + point E P2 := by
  obtain ⟨u, v⟩ := uv
  let T := twin E
  let k := ConstsFourth.byRule (curve E) h16
  obtain ⟨e1, e2⟩ := T.points_eq k (isSquare_sqrt2 E h16) u v
  obtain ⟨r1, r2⟩ := k.parts_reps (T.φ u) (T.φ v)
  have h1 := (T.ψ_point (e1 ▸ r1)).2
  have h2 := (T.ψ_point (e2 ▸ r2)).2
  rw [FourthRoot.onPairs, MAP]
  generalize points E (u, v) = out at h1 h2 ⊢
  exact ⟨h1, h2, complete_addition E _ _ _ _ h1 h2, (complete_addition E _ _ _ _ h1 h2).point_eq⟩

theorem try_exact (P : E.Point) : Exact (FourthRoot.TRY E P.1) {uv | uv.2 ≠ 0 ∧ FourthRoot.onPairs E uv = P} := by
  let T := twin E
  let k := ConstsFourth.byRule (curve E) h16
  refine (exact_congr (T.φ.toEquiv.prodCongr (.refl _)) T.φ₂
    (fun c => T.fourthRoot_TRY_eq k (isSquare_sqrt2 E h16) P c.1 c.2) fun uv => ?_).2 (k.sampleFourth_exact (T.ψ P))
  rw [← T.ψ_fourthRoot k (isSquare_sqrt2 E h16), T.ψ.injective.eq_iff]
  exact and_congr_left' (map_ne_zero T.φ).symm

theorem round_trip (hL : clog2 p ≤ 8 * L) {k} (P : E.Point) (coins bytes)
    (e : FourthRoot.INVERT E L k P.1 coins = some bytes) : FourthRoot.onBytes E L bytes = P := by
  obtain ⟨uv, h1, h2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h1
  have := write_read hL uv coins.2
  rw [h2, Option.map_some, Option.some.injEq] at this
  exact (congrArg (FourthRoot.onPairs E) this).trans ((try_exact E h16 P).1 c uv hc).2

end HashToGroup.Claim.FourthRoot
