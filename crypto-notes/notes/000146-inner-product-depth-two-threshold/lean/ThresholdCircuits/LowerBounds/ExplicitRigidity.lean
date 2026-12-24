import ThresholdCircuits.LowerBounds.Frobenius
import ThresholdCircuits.LowerBounds.Hadamard
import ThresholdCircuits.LowerBounds.Parameters
import ThresholdCircuits.LowerBounds.Vanishing

/-!
# Rigidity, for a tiny fraction of the entries

The value of the certificate at the Walsh–Hadamard matrix is a nonzero integer of absolute value at most `64 ^ N`. If
the matrix were not rigid in characteristic 0, this integer would be zero. If it were not rigid in an odd characteristic
`p`, the integer would be a multiple of `p ^ (4 N)`. To treat all fields at once, we regard the two factors of the
low-rank matrix as variables.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset MvPolynomial

variable {σ ζ : Type} {n : ℕ}

theorem exists_common_denominator {G : MvPolynomial σ ℂ} (h : ∀ m, ∃ (z : ℤ) (e : ℕ), G.coeff m = z / 2 ^ e) :
    ∃ (e : ℕ) (G₀ : MvPolynomial σ ℤ), map (Int.castRingHom ℂ) G₀ = C (2 ^ e) * G := by
  choose z e h using h
  refine ⟨G.support.sup e, ∑ m ∈ G.support, monomial m (z m * 2 ^ (G.support.sup e - e m)), ?_⟩
  refine Eq.trans ?_ (congrArg _ (support_sum_monomial_coeff G))
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [map_monomial, C_mul_monomial, h, eq_intCast]
  push_cast
  rw [pow_sub₀ _ two_ne_zero (le_sup hm)]
  congr 1; ring

/-- Vanishing for all complex values of the variables is an identity between integer polynomials. -/
theorem vanishesToOrder_generic [Finite ζ] {G : MvPolynomial σ ℤ} {a : σ → MvPolynomial ζ ℤ} {m : ℕ}
    (h : ∀ z, (map (Int.castRingHom ℂ) G).VanishesToOrder (fun i => eval₂Hom (Int.castRingHom ℂ) z (a i)) m) :
    (map (Int.castRingHom (MvPolynomial ζ ℤ)) G).VanishesToOrder a m := by
  intro s hs
  obtain ⟨z, hz⟩ := not_forall.1 <| mt MvPolynomial.funext
    ((map_ne_zero_iff _ (map_injective (Int.castRingHom ℂ) Int.cast_injective)).2 (mem_support_iff.1 hs))
  rw [map_zero] at hz
  have commute (φ : MvPolynomial ζ ℤ →+* ℂ) (G : MvPolynomial σ ℤ) :
      taylor (fun i => φ (a i)) (map (Int.castRingHom ℂ) G) = map φ (taylor a (map (Int.castRingHom _) G)) := by
    induction G using induction_on with
    | C c => rw [map_C, map_C, taylor_C, taylor_C, map_C, eq_intCast, eq_intCast, map_intCast φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, map_add, hp, map_X, taylor_X, map_C]
  refine h z s ?_
  rwa [mem_support_iff, commute, coeff_map, coe_eval₂Hom, ← eval_map]

/-- Whenever a matrix of low rank over `A` is mostly congruent to `c H` modulo an ideal, the integer `c ^ (6 N) v` lies
in the `N`-th power of the ideal. -/
def ForcedIntoPowers (A : Type) [CommRing A] (n N : ℕ) (v : ℤ) : Prop :=
  ∀ (f : Bits n → Bits n → A) (R : ℕ) (c : ℤ) (J : Ideal A), LowRank A f R → R ≤ (2 : ℝ) ^ (√(n : ℝ) / 3) →
    fraction (fun x y => f x y - c * walshHadamard A n x y ∉ J) ≤ sparsity → ((c ^ (3 * (2 * N)) * v : ℤ) : A) ∈ J ^ N

/-- This holds for the value `z` of the certificate of degree `6 N`, times its denominator. -/
theorem exists_forced (h : Certificate) (large : 4000 ≤ n) (even : Even n) (ζ : Type) [Finite ζ] :
    ∃ (N e : ℕ) (z : ℤ), 0 < N ∧ z ≠ 0 ∧ |z| ≤ 64 ^ (2 * N) ∧ ForcedIntoPowers (MvPolynomial ζ ℤ) n N (2 ^ e * z) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h n large even)
  obtain ⟨G, homogeneous, dyadic, ⟨z, nonzero, value⟩, bounded, vanishes⟩ := hN (2 * (N + 1)) (by omega)
  obtain ⟨e, G₀, clear⟩ := exists_common_denominator dyadic
  refine ⟨N + 1, e, z, N.succ_pos, nonzero, ?_, fun f R c J hf hR few => ?_⟩
  · have := bounded (fun p => walshHadamard ℂ n p.1 p.2) fun p => by
      rcases hadamard_eq (F := ℂ) p.1 p.2 with h | h <;> simp [h]
    rw [value, Complex.norm_intCast] at this
    exact_mod_cast this
  -- The point `a` is low rank plus sparse, so the certificate vanishes there to order `N`. It is congruent to `c H`.
  let H (p : Bits n × Bits n) : MvPolynomial ζ ℤ := c * walshHadamard _ n p.1 p.2
  let a (p : Bits n × Bits n) := if f p.1 p.2 - H p ∈ J then f p.1 p.2 else H p
  have zero : (map (Int.castRingHom (MvPolynomial ζ ℤ)) G₀).VanishesToOrder a (N + 1) := by
    refine vanishesToOrder_generic fun w => ?_
    generalize eval₂Hom (Int.castRingHom ℂ) w = φ
    have := vanishes (.of fun x y => φ (f x y)) (.of fun x y => φ (a (x, y)) - φ (f x y))
      (le_trans (Nat.cast_le.2 (lowRank_iff_rank_le.1 (hf.map φ))) hR)
      (le_trans (fraction_mono fun x y ne mem => ne (sub_eq_zero.2 (congrArg φ (ite_eq_left mem)))) few)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Nat.ceil_natCast] at this
    rw [clear]
    exact .mul_left (by simpa using this) _
  have at_hadamard : eval (fun p => c * walshHadamard ℤ n p.1 p.2) G₀ = c ^ (3 * (2 * (N + 1))) * (2 ^ e * z) := by
    refine Int.cast_injective (α := ℂ) ((map_eval (Int.castRingHom ℂ) _ G₀).trans ?_)
    rw [show Int.castRingHom ℂ ∘ _ = (c : ℂ) • fun p : Bits n × Bits n => walshHadamard ℂ n p.1 p.2 from
      funext fun p => by rw [Function.comp_apply, map_mul, map_hadamard]; rfl, clear, eval_mul, eval_C,
      homogeneous.eval_smul, value]
    push_cast; ring
  rw [← at_hadamard, ← eq_intCast (Int.castRingHom (MvPolynomial ζ ℤ)), map_eval, ← aeval_eq_eval]
  refine aeval_mem_pow zero fun p => ?_
  rw [Function.comp_apply, map_mul, map_hadamard]
  show H p - (if f p.1 p.2 - H p ∈ J then f p.1 p.2 else H p) ∈ J
  split_ifs with mem
  · exact neg_sub _ (H p) ▸ neg_mem mem
  · exact (sub_self (H p)).symm ▸ zero_mem J

/-- A polynomial of degree 15 that turns agreement with `±1` modulo `p` into agreement with `±2048` modulo `p ^ 8`. -/
def amplifier {A : Type} [CommRing A] (u : A) : A := ∑ i ∈ range (15 + 1), u ^ i •
  ([0, 6435, 0, -15015, 0, 27027, 0, -32175, 0, 25025, 0, -12285, 0, 3465, 0, -429] : List A).getD i 0

theorem amplifier_dvd {A : Type} [CommRing A] (u : A) {s : A} (hs : s = 1 ∨ s = -1) :
    (u - s) ^ 8 ∣ amplifier u - ((2 ^ 11 : ℤ) : A) * s := by
  refine ⟨-(s * (2048 + 22248 * u ^ 2 + 23760 * u ^ 4 + 3432 * u ^ 6) +
    9949 * u + 29115 * u ^ 3 + 11979 * u ^ 5 + 429 * u ^ 7), ?_⟩
  simp only [amplifier, sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, smul_eq_mul]
  rcases hs with rfl | rfl <;> push_cast <;> ring

section
variable {A F : Type} [CommRing A] [CommRing F] {φ : A →+* F} {f : Bits n → Bits n → A} {N R : ℕ} {v : ℤ}

theorem sub_mem_ker {x y : Bits n} (eq : φ (f x y) = walshHadamard F n x y) :
    f x y - walshHadamard A n x y ∈ RingHom.ker φ := by
  rw [RingHom.mem_ker, map_sub, map_hadamard, eq, sub_self]

/-- If a matrix of low rank over `F` mostly agrees with `H`, then `v` is zero in `F`. -/
theorem ForcedIntoPowers.cast_eq_zero (forced : ForcedIntoPowers A n N v) (pos : 0 < N) (hf : LowRank A f R)
    (hR : R ≤ (2 : ℝ) ^ (√(n : ℝ) / 3)) (few : fraction (fun x y => φ (f x y) ≠ walshHadamard F n x y) ≤ sparsity) :
    (v : F) = 0 := by
  have mem := forced f R 1 (RingHom.ker φ) hf hR (few.trans' (fraction_mono fun x y => by
    rw [Int.cast_one, one_mul]; exact mt sub_mem_ker))
  simpa using Ideal.pow_le_self pos.ne' mem

/-- If the rank is lower still, the amplifier puts `v`, times a power of 2, into the `8 N`-th power of the kernel. -/
theorem ForcedIntoPowers.amplify (forced : ForcedIntoPowers A n N v) (hf : LowRank A f R)
    (hR : ((R + 1) ^ 15 : ℕ) ≤ (2 : ℝ) ^ (√(n : ℝ) / 3))
    (few : fraction (fun x y => φ (f x y) ≠ walshHadamard F n x y) ≤ sparsity) :
    (((2 ^ 11) ^ (3 * (2 * N)) * v : ℤ) : A) ∈ RingHom.ker φ ^ (8 * N) := by
  rw [pow_mul _ 8]
  refine forced (fun x y => amplifier (f x y)) _ _ _ (hf.polynomial 15 _) hR (few.trans' (fraction_mono fun x y => ?_))
  exact mt fun eq => Ideal.mem_of_dvd _ (amplifier_dvd _ (hadamard_eq x y)) (Ideal.pow_mem_pow (sub_mem_ker eq) 8)

end

/-- A nonzero integer up to `64 ^ (2 N)` is too small to be a multiple of `p ^ (8 N) ≥ 81 ^ (2 N)`. -/
theorem not_pow_dvd {p N : ℕ} {z : ℤ} (prime : p.Prime) (odd : p ≠ 2) (pos : 0 < N) (nonzero : z ≠ 0)
    (bound : |z| ≤ 64 ^ (2 * N)) (e : ℕ) : ¬(p : ℤ) ^ (8 * N) ∣ 2 ^ e * z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  intro divides
  have le : p ^ (8 * N) ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 nonzero)
    ((((Nat.coprime_primes prime Nat.prime_two).2 odd).pow _ _).dvd_of_dvd_mul_left divides)
  have bound : z.natAbs ≤ 64 ^ (2 * N) := by rw [Int.abs_eq_natAbs] at bound; exact_mod_cast bound
  have := ((Nat.pow_le_pow_left (show 3 ≤ p from prime.two_le.lt_of_ne odd.symm) _).trans le).trans bound
  rw [pow_mul, pow_mul] at this
  exact this.not_gt (Nat.pow_lt_pow_left (by norm_num) pos.ne')

/-- A matrix is the image of a matrix of integer polynomials that has the same rank. -/
theorem exists_generic {F : Type} [Field F] (L : Matrix (Bits n) (Bits n) F) :
    ∃ (ζ : Type) (_ : Finite ζ) (f : Bits n → Bits n → MvPolynomial ζ ℤ) (φ : MvPolynomial ζ ℤ →+* F),
      LowRank (MvPolynomial ζ ℤ) f L.rank ∧ ∀ x y, φ (f x y) = L x y := by
  obtain ⟨u, v, factors⟩ := Matrix.rank_le_iff_exists_sum.1 (le_refl L.rank)
  generalize L.rank = R at u v factors
  exact ⟨Bool × Fin R × Bits n, inferInstance, fun x y => ∑ i, X (true, i, y) * X (false, i, x),
    eval₂Hom (Int.castRingHom F) fun p => if p.1 then v p.2.1 p.2.2 else u p.2.1 p.2.2,
    ⟨Fin R, inferInstance, fun i x => X (false, i, x), fun i y => X (true, i, y), by simp,
      fun _ _ => by simp only [smul_eq_mul]⟩,
    fun x y => by simp [factors, mul_comm]⟩

/-- **Rigidity with explicit constants.** -/
theorem explicitRigidity (h : Certificate) : ExplicitRigidity := by
  intro F _ n large even L small
  obtain ⟨ζ, _, f, φ, hf, hφ⟩ := exists_generic L
  obtain ⟨N, e, z, pos, nonzero, bound, forced⟩ := exists_forced h large even ζ
  simp only [← hφ]
  refine lt_of_not_ge fun few : _ ≤ sparsity => ?_
  have charZero (_ : CharZero F) (hR : L.rank ≤ (2 : ℝ) ^ (√(n : ℝ) / 3)) : False :=
    mul_ne_zero (pow_ne_zero e two_ne_zero) nonzero (Int.cast_eq_zero.1 (forced.cast_eq_zero pos hf hR few))
  obtain ⟨zero, hR⟩ | ⟨two, hR⟩ := small
  · exact charZero zero hR
  have amplified : (((L.rank + 1) ^ 15 : ℕ) : ℝ) ≤ 2 ^ (√(n : ℝ) / 3) := by
    rw [show √(n : ℝ) / 3 = √(n : ℝ) / 45 * (15 : ℕ) by push_cast; ring, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (le_sub_iff_add_le.1 hR) _
  obtain ⟨p, char⟩ := CharP.exists F
  obtain rfl | prime := (CharP.char_is_prime_or_zero F p).symm
  · exact charZero (CharP.charP_to_charZero F)
      (le_trans (Nat.cast_le.2 (L.rank.le_succ.trans (Nat.le_self_pow (n := 15) (by decide) _))) amplified)
  have divides := pow_dvd_of_mem_pow prime (I := RingHom.ker φ)
    (fun c => by rw [RingHom.mem_ker, map_intCast, CharP.intCast_eq_zero_iff F p]) _ _ (forced.amplify hf amplified few)
  rw [← pow_mul, ← mul_assoc, ← pow_add] at divides
  have odd : p ≠ 2 := by rintro rfl; exact two (by exact_mod_cast CharP.cast_eq_zero F 2)
  exact not_pow_dvd prime odd pos nonzero bound _ divides

end ThresholdCircuits.LowerBounds
