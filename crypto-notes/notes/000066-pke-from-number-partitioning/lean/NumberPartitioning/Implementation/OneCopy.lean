import NumberPartitioning.Scheme.Noise
import NumberPartitioning.Background.Machines.Cosines
import NumberPartitioning.Background.Machines.Sampling

/-!
# One copy takes time polynomial in `m`

The probabilities of the noise and the score are made of cosines of rational numbers of turns, and all other random choices
are uniform. So each step of one copy can be carried out to any precision, given only `m` and `k` in unary.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Real
open scoped FourierTransform

variable {α : Type*} {code : α → Tree}

/-- `w` is the least number with `m ^ w ≥ 2 ^ (4 m)`, so it can be computed. -/
@[ptime] theorem ptime_summands {m : α → ℕ} (hm : PTime code m) : PTime code fun a => summands (m a) := by
  refine (BTime.clog hm.btime ((BTime.const 2).powNat ((PTime.const 4).mulNat hm))).congr fun a => ?_
  rw [← natCeil_logb_natCast, summands, logb, logb, Nat.cast_pow, log_pow, div_div_eq_mul_div]
  push_cast
  rfl

namespace Parameters

section Written
variable (P : Parameters)

/-- An entry of a key, or the ciphertext of one copy, in binary. -/
abbrev WrittenPair : Type := Str P.m × ZMod P.p

/-- **Key**, with its results in binary. -/
def writtenKeyGen (q : ℕ) [NeZero q] : Law ((P.Index → P.WrittenPair) × Str P.m) :=
  (P.keyGen q).map fun key => (fun i => P.write (key.1 i), bin P.m key.2.val)

/-- **Encrypt**, with the key and the result in binary. -/
def writtenEncrypt (q : ℕ) (key : P.Index → P.WrittenPair) (β : F2) : Law P.WrittenPair :=
  (P.encrypt (fun i => P.read q (key i)) β).map P.write

/-- Up to the factor `√(k + 1)`, this is the real part of the sum in `P_t` for `φ = 0`, and its imaginary part for
`φ = 1/4`. -/
def cosineSum (θ φ : ℚ) : ℝ :=
  ∑ x ∈ P.window, cos (2 * π * (x / (4 * P.k + 4) : ℚ)) * cos (2 * π * (x * θ - φ : ℚ))

theorem blur_eq_cosineSum {t θ : ℚ} {b : ZMod P.p} (hθ : θ = t - b.val / P.p) : P.blur t b =
    (P.cosineSum θ 0 * P.cosineSum θ 0 + P.cosineSum θ (1 / 4) * P.cosineSum θ (1 / 4)) * (1 / ((P.k + 1) * P.p) : ℚ) := by
  have amplitude (x : ℤ) : P.f x = cos (2 * π * (x / (4 * P.k + 4) : ℚ)) / √(P.k + 1) :=
    congrArg (cos · / _) (by push_cast; field_simp; ring)
  have re : (∑ x ∈ P.window, P.f x * (𝐞 (x * θ) : ℂ)).re = P.cosineSum θ 0 / √(P.k + 1) := by
    rw [Complex.re_sum, cosineSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have angle : 2 * π * (x * θ - 0 : ℚ) = 2 * π * (x * θ) := by push_cast; ring
    rw [Complex.re_ofReal_mul, re_fourierChar, amplitude, div_mul_eq_mul_div, angle]
  have im : (∑ x ∈ P.window, P.f x * (𝐞 (x * θ) : ℂ)).im = P.cosineSum θ (1 / 4) / √(P.k + 1) := by
    rw [Complex.im_sum, cosineSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have angle : 2 * π * (x * θ - 1 / 4 : ℚ) = 2 * π * (x * θ) - π / 2 := by push_cast; ring
    rw [Complex.im_ofReal_mul, fourierChar_apply, Complex.exp_ofReal_mul_I_im, amplitude, div_mul_eq_mul_div, angle,
      cos_sub_pi_div_two]
  have offset : (t - position b : ℝ) = θ := by rw [hθ, position]; push_cast; rfl
  rw [blur, offset, Complex.sq_norm, Complex.normSq_apply, re, im, div_mul_div_comm, div_mul_div_comm,
    mul_self_sqrt (by positivity), ← add_div, div_div, div_eq_mul_one_div]
  push_cast
  rfl

end Written

variable {P : α → Parameters} {q : α → ℕ} {t : α → ℚ}

theorem ptime_p (hk : PTime code fun a => (P a).k) : PTime code fun a => (P a).p := (PTime.const 8).mulNat hk

/-! ## The noise -/

theorem preal_cosineSum (hk : PTime code fun a => (P a).k) (ht : BTime code t) (φ : ℚ) :
    PReal code fun a => (P a).cosineSum (t a) φ := by
  have range : PTime code fun a => (P a).window := by
    refine PTime.congr (f := fun a => (Finset.range (2 * (P a).k + 1)).image fun i : ℕ => (i - (P a).k : ℤ)) (by ptime)
      fun a => Finset.ext fun x => ?_
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h => ⟨(x + (P a).k).toNat, by omega⟩, fun ⟨i, h⟩ => by omega⟩
  exact PReal.sum (ι := fun _ => ℤ) range (.mul (.cos_turn (by polytime)) (.cos_turn (by polytime)))

/-- The probabilities `P_t(b)` can be computed. -/
theorem preal_blur {b : ∀ a, ZMod (P a).p} (hk : PTime code fun a => (P a).k) (ht : BTime code t) (hb : PTime code b) :
    PReal code fun a => (P a).blur (t a) (b a) := by
  have hp := (ptime_p hk).btime.natCastRat
  have part := preal_cosineSum hk (ht.subRat (hb.zmodVal.btime.natCastRat.divRat hp))
  have factor := (BTime.const 1).divRat ((hk.btime.natCastRat.addRat (.const 1)).mulRat hp)
  exact ((((part 0).mul (part 0)).add ((part (1 / 4)).mul (part (1 / 4)))).mul (.ratCast factor)).congr
    fun a => (P a).blur_eq_cosineSum rfl

/-- So the noise can be drawn. -/
theorem papprox_noise (hk : PTime code fun a => (P a).k) (ht : BTime code t) : PApprox code fun a => (P a).noise (t a) :=
  papprox_of_mass (puniform_zmod (ptime_p hk)) ((ptime_p hk).congr fun _ => ZMod.card _)
    ((preal_blur hk.weaken ht.weaken .var).congr fun _ => by rw [mass_noise])

/-! ## The three steps -/

theorem papprox_writtenEntry [∀ a, NeZero (q a)] {s : ∀ a, ZMod (q a)} (hm : PTime code fun a => (P a).m)
    (hk : PTime code fun a => (P a).k) (hq : BTime code q) (hs : BTime code s) :
    PApprox code fun a => ((P a).entry (s a)).map (P a).write := by
  have residue : BTime (ext code fun a => Binary (ZMod (q a))) fun p => p.2.val := .val .var
  have blurred : PApprox (ext code fun a => Binary (ZMod (q a))) fun p =>
      (P p.1).noise ((s p.1 * p.2.val).val / q p.1 : ℚ) :=
    papprox_noise hk.weaken ((hq.weaken.mulZMod hs.weaken residue).zmodVal.natCastRat.divRat hq.weaken.natCastRat)
  have digits : PTime (ext code fun a => Binary (ZMod (q a))) fun p => bin (P p.1).m p.2.val.val :=
    ptime_binaryDigits hm.weaken residue.zmodVal
  have written := blurred.map (Y := fun p => (P p.1).WrittenPair)
    (f := fun (p : Σ a, Binary (ZMod (q a))) b => (bin (P p.1).m p.2.val.val, b)) (digits.weaken.pair .var)
  refine ((papprox_residue hq).bind (f := fun a (x : Binary (ZMod (q a))) =>
    ((P a).noise ((s a * x.val).val / q a : ℚ)).map fun b => (bin (P a).m x.val.val, b)) written).congr fun a => ?_
  simp only [entry_eq, Law.bind_map, Law.map_map, law_bind, write, position, Rat.cast_div, Rat.cast_natCast]

/-- **Key.** -/
theorem papprox_writtenKeyGen [∀ a, NeZero (q a)] (hm : PTime code fun a => (P a).m) (hk : PTime code fun a => (P a).k)
    (hq : BTime code q) : PApprox code fun a => (P a).writtenKeyGen (q a) := by
  have secret : BTime (ext code fun a => Binary (ZMod (q a))) fun p => p.2.val := .val .var
  have entries : PApprox (ext code fun a => Binary (ZMod (q a)))
      fun p => (((P p.1).entry p.2.val).map (P p.1).write).iid (P p.1).Index :=
    (papprox_writtenEntry hm.weaken hk.weaken hq.weaken secret).iid
      ((Listed.fin (ptime_summands hm.weaken)).prod (.fin hm.weaken))
  have digits : PTime (ext code fun a => Binary (ZMod (q a))) fun p => bin (P p.1).m p.2.val.val :=
    ptime_binaryDigits hm.weaken secret.zmodVal
  refine ((papprox_residue hq).bind
    (f := fun a s => ((((P a).entry s.val).map (P a).write).iid (P a).Index).map fun key => (key, bin (P a).m s.val.val))
    (entries.map (f := fun p key => (key, bin (P p.1).m p.2.val.val)) (PTime.var.pair digits.weaken))).congr fun a => ?_
  simp only [Law.iid, Law.pi_map]
  rfl

/-- **Encrypt.** -/
theorem papprox_writtenEncrypt {key : ∀ a, (P a).Index → (P a).WrittenPair} {β : α → F2} (hm : PTime code fun a => (P a).m)
    (hk : PTime code fun a => (P a).k) (hq : BTime code q) (hkey : PTime code key) (hβ : PTime code β) :
    PApprox code fun a => (P a).writtenEncrypt (q a) (key a) (β a) := by
  have hp := ptime_p hk
  have hw : PTime code fun a => (P a).w := ptime_summands hm
  have u : BTime (ext code fun a => Fin (P a).w → Fin (P a).m) fun p => ∑ j, num (key p.1 (j, p.2 j)).1 :=
    .sumNat (by ptime) (Noise.btime_num (by ptime) (by ptime))
  have v : PTime (ext code fun a => Fin (P a).w → Fin (P a).m)
      fun p => (∑ j, (key p.1 (j, p.2 j)).2) + (((β p.1).val * ((P p.1).p / 2) : ℕ) : ZMod (P p.1).p) := by polytime
  refine (PApprox.law (X := fun a => Fin (P a).w → Fin (P a).m) (Y := fun a => Str (P a).m × ZMod (P a).p)
    (f := fun a choice => (bin (P a).m ((∑ j, num (key a (j, choice j)).1) % q a),
      (∑ j, (key a (j, choice j)).2) + (((β a).val * ((P a).p / 2) : ℕ) : ZMod (P a).p))) (by ptime)
    ((ptime_binaryDigits hm.weaken (u.modNat hq.weaken)).pair v)).congr fun a => ?_
  rw [writtenEncrypt, encrypt_eq, law_map]
  refine law_congr fun choice => ?_
  simp only [write, ciphertext, read, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, add_zero, ← Nat.cast_sum,
    ZMod.val_natCast]

/-- **The score.** -/
theorem preal_score {s : α → ℕ} {c : ∀ a, (P a).WrittenPair} (hm : PTime code fun a => (P a).m)
    (hk : PTime code fun a => (P a).k) (hq : BTime code q) (hs : BTime code s) (hc : PTime code c) :
    PReal code fun a => (P a).score (s a) ((P a).read (q a) (c a)) := by
  have received := hc.snd.zmodVal.btime.natCastRat.divRat (ptime_p hk).btime.natCastRat
  have expected := ((hs.mulNat (Noise.btime_num hm hc.fst)).modNat hq).natCastRat.divRat hq.natCastRat
  refine (PReal.cos_turn (received.subRat expected)).congr fun a => ?_
  simp only [score, read, position, ← Nat.cast_mul, ZMod.val_natCast, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]

end Parameters
end NumberPartitioning
