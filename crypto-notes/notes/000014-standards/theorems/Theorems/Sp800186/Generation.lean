import Theorems.Rfc7748.Functions
import Theorems.Sp800186.Curves
import Theorems.Sp800186.Seeds

/-! C.1 to C.3.2 for the curves over prime fields. -/
namespace Standards.Sp800186
open Rfc7748
set_option exponentiation.threshold 521

/-- C.1. -/
theorem criteria_iff (isPrime : ℕ → Bool) (q order h n : ℕ) [NeZero n] : criteria isPrime q order h n ↔
    (isPrime q ∨ ∃ m, isPrime m ∧ q = 2 ^ m) ∧ (order = h * n ∧ isPrime n ∧ h.Coprime n ∧ h ≤ 2 ^ 10) ∧ order ≠ q ∧
      ∀ k, 0 < k → q ^ k ≡ 1 [MOD n] → 2 ^ 10 ≤ k := by
  have field : isPrime q.log2 ∧ q = 2 ^ q.log2 ↔ ∃ m, isPrime m ∧ q = 2 ^ m :=
    ⟨fun h => ⟨_, h⟩, by rintro ⟨m, h, rfl⟩; simpa⟩
  have pow (k) : GF.ofNat n q ^ k = 1 ↔ q ^ k ≡ 1 [MOD n] := by
    rw [← GF.toZMod_injective.eq_iff, GF.toZMod_pow, GF.toZMod_ofNat, show (1 : GF n) = .ofNat _ 1 from rfl,
      GF.toZMod_ofNat, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  simp only [criteria, decide_eq_true_eq, field, Ne, pow]
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨fun e k h₀ h => not_lt.1 fun lt => e ⟨k, by omega⟩ ?_ h,
    fun e k _ h => by have := e k k.2.1 h; omega⟩))
  exact List.mem_map.2 ⟨⟨k - 1, by omega⟩, List.mem_finRange _, Subtype.ext (by simp; omega)⟩

/-- A test that decides primality. -/
abbrev isPrime (n : ℕ) : Bool := decide n.Prime

private theorem meets {q order h n : ℕ} [NeZero n] (hq : q.Prime) (hn : n.Prime) (e : order = h * n)
    (c : criteria (fun _ => true) q (h * n) h n) : criteria isPrime q order h n := by
  simp_all [criteria]

private theorem meets' {p} [NeZero p] [hp : GF.OddPrime p] (D : Domain (.prime p)) [h : D.Valid]
    (c : criteria (fun _ => true) p (D.h * D.n) D.h D.n) : criteria isPrime p (Nat.card D.Point) D.h D.n :=
  meets hp.prime h.prime h.card c

/-- C.1: the Weierstrass curves meet the criteria. The other curves of 3.2 have the numbers of W-25519 and W-448. -/
theorem criteria_prime :
    criteria isPrime P192.p (Nat.card P192.Point) P192.h P192.n ∧
    criteria isPrime P224.p (Nat.card P224.Point) P224.h P224.n ∧
    criteria isPrime P256.p (Nat.card P256.Point) P256.h P256.n ∧
    criteria isPrime P384.p (Nat.card P384.Point) P384.h P384.n ∧
    criteria isPrime P521.p (Nat.card P521.Point) P521.h P521.n ∧
    criteria isPrime p25519 (Nat.card W25519.Point) W25519.h W25519.n ∧
    criteria isPrime p448 (Nat.card W448.Point) W448.h W448.n ∧
    criteria isPrime secp256k1.p (Nat.card secp256k1.Point) secp256k1.h secp256k1.n :=
  ⟨meets' _ (by decide +kernel), meets' _ (by decide +kernel), meets' _ (by decide +kernel), meets' _ (by decide +kernel), 
   meets' _ (by decide +kernel), meets' _ (by decide +kernel), meets' _ (by decide +kernel), meets' _ (by decide +kernel)⟩

theorem numbers_eq : [(Curve25519.h, Curve25519.n), (Edwards25519.h, Edwards25519.n)] = .replicate 2 (W25519.h, W25519.n) ∧
    [(Curve448.h, Curve448.n), (Edwards448.h, Edwards448.n), (E448.h, E448.n)] = .replicate 3 (W448.h, W448.n) :=
  ⟨rfl, rfl⟩

/-- C.2.2, 2e: so do the twists, whose orders are `4 n₁`. -/
theorem criteria_twist : ∀ c ∈ [(p25519, W25519.h * W25519.n), (p448, W448.h * W448.n)],
    let n₁ := (2 * (c.1 + 1) - c.2) / 4; ∃ _ : NeZero n₁, criteria isPrime c.1 (4 * n₁) 4 n₁ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨by decide +kernel⟩, @meets _ _ _ _ (_) primes25519.1 primes25519.2.2 rfl (by decide +kernel)⟩,
    ⟨⟨by decide +kernel⟩, @meets _ _ _ _ (_) primes448.1 primes448.2.2 rfl (by decide +kernel)⟩⟩

/-! ## C.2.2 -/

private theorem cyclic {G : Type} [AddCommGroup G] [Finite G] {P Q : G} {h n : ℕ} (hP : addOrderOf P = h)
    (hQ : addOrderOf Q = n) (co : h.Coprime n) (c : Nat.card G = h * n) : IsAddCyclic G :=
  isAddCyclic_of_addOrderOf_eq_card (P + Q) (by
    rw [(AddCommute.all P Q).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rwa [hP, hQ]), hP, hQ, c])

theorem cyclic_montgomery : IsAddCyclic Curve25519.Point ∧ IsAddCyclic Curve448.Point := by
  obtain ⟨φ, -⟩ := birational25519
  obtain ⟨ψ, -⟩ := e448_curve448
  obtain ⟨-, _, o, c⟩ := E448.valid
  let R : E448.Point := ⟨(1, 0), show _ = _ by decide +kernel⟩
  exact ⟨φ.isAddCyclic.1 (cyclic (P := edwards25519.eight) (addOrderOf_eq_prime_pow (p := 2) (n := 2)
      (mt (Edwards.Point.nsmul_eq_iff ..).1 (by decide +kernel)) ((Edwards.Point.nsmul_eq_iff ..).2 (by decide +kernel)))
      order_edwards25519.1 (by decide +kernel) order_edwards25519.2),
    ψ.isAddCyclic.1 (cyclic (P := R) (addOrderOf_eq_prime_pow (p := 2) (n := 1)
      (mt (Edwards.Point.two_nsmul_eq_zero R).1 one_ne_zero) ((Edwards.Point.four_nsmul_eq_zero R).2 (mul_zero _)))
      o (by decide +kernel) c)⟩

/-- C.2.2, 2a. -/
theorem not_isSquare_of_cyclic {p} [NeZero p] [GF.OddPrime p] (M : Montgomery (GF p)) [h : M.Smooth] [IsAddCyclic M.Point] :
    ¬IsSquare (M.A ^ 2 - 4) := by
  classical
  rintro ⟨s, hs⟩
  have := h.two
  obtain ⟨r, hr⟩ : ∃ r, r ^ 2 + M.A * r + 1 = 0 := ⟨(s - M.A) / 2, by field_simp; linear_combination -hs⟩
  have r0 : (0 : GF p) ≠ r := by rintro rfl; simp at hr
  have := Fintype.ofFinite M.Point
  let T (u) (e : u * (u ^ 2 + M.A * u + 1) = 0) : M.Point := ⟨some (u, 0), by rw [Montgomery.OnCurve]; linear_combination -e⟩
  have two (u e) : 2 • T u e = 0 := by
    rw [two_nsmul]; exact Subtype.ext (show M.add (some (u, 0)) (some (u, 0)) = none by simp [Montgomery.add])
  have zero {u e} : 0 ≠ T u e := fun e => by cases congrArg Subtype.val e
  have le := (Finset.card_le_card (s := {0, T 0 (by simp), T r (by simp [hr])}) (by simp [Finset.subset_iff, two])).trans
    (IsAddCyclic.card_nsmul_eq_zero_le (α := M.Point) two_pos)
  rw [Finset.card_eq_three.2 ⟨0, T 0 (by simp), T r (by simp [hr]), zero (e := by simp), zero (e := by simp [hr]), fun e => r0 (by cases e; rfl), rfl⟩] at le
  omega

theorem parameters_montgomery : (Curve25519.B = 1 ∧ Curve25519.A.val % 4 = 2 ∧ Curve25519.G.2.val % 2 = 0) ∧
    (Curve448.B = 1 ∧ Curve448.A.val % 4 = 2 ∧ Curve448.G.2.val % 2 = 0) := by decide +kernel

private theorem least {p bits n b : ℕ} [NeZero p] [GF.OddPrime p] {M : Montgomery (GF p)} [M.Smooth] {a24 : GF p}
    (c : p ≤ 2 ^ bits ∧ 4 * a24 = M.A - 2 ∧ n + 1 < 2 ^ bits ∧ n ≠ 2 ∧ ∀ i < b, i ≠ 0 →
      let other (u : GF p) := ladder bits a24 n u = 0 → ladder bits a24 (n + 1) u ≠ u
      other (.ofNat p i) ∧ other (-.ofNat p i))
    {u v : GF p} (h) (o : addOrderOf (⟨some (u, v), h⟩ : M.Point) = n) : b ≤ u.val ∧ b ≤ (-u).val := by
  obtain ⟨P, hP⟩ := Montgomery.Point.equivAffine.surjective ⟨_, h⟩
  have hu : uCoordinate M P = u := by
    have := congrArg Subtype.val hP
    rcases P with _ | ⟨x, y, _⟩
    · exact nomatch this
    · exact congrArg Prod.fst (Option.some.inj (show some (x / M.B, y / M.B ^ 2) = some (u, v) from this))
  have z : n • P = 0 := by rw [← o, ← hP, AddEquiv.addOrderOf_eq, addOrderOf_nsmul_eq_zero]
  have l := ladder_eq c.1 c.2.1 (Nat.lt_of_succ_lt c.2.2.1) P
  have l' := ladder_eq c.1 c.2.1 c.2.2.1 P
  rw [succ_nsmul, z, zero_add, hu] at l'
  rw [z, hu] at l
  have u0 : u ≠ 0 := by
    rintro rfl
    obtain rfl : v = 0 := by simpa [Montgomery.OnCurve, Montgomery.Smooth.B] using h
    exact c.2.2.2.1 (o.symm.trans (addOrderOf_eq_prime (by
      rw [two_nsmul]; exact Subtype.ext (show M.add (some (0, 0)) (some (0, 0)) = none by simp [Montgomery.add]))
      fun e => by cases congrArg Subtype.val e))
  have val {x : GF p} (hx : x ≠ 0) : x.val ≠ 0 := fun e => hx (GF.ext (e.trans (Nat.zero_mod p).symm))
  exact ⟨not_lt.1 fun lt => by simpa [GF.ofNat_val, l, l', uCoordinate] using (c.2.2.2.2 _ lt (val u0)).1,
    not_lt.1 fun lt => by simpa [GF.ofNat_val, l, l', uCoordinate] using (c.2.2.2.2 _ lt (val (neg_ne_zero.2 u0))).2⟩

/-- C.2.2, 3: no point of order `n` has a smaller `|u|` than the base point. -/
theorem least_base25519 {u v} (h) (o : addOrderOf (⟨some (u, v), h⟩ : Curve25519.Point) = Curve25519.n) :
    Curve25519.G.1.val ≤ u.val ∧ Curve25519.G.1.val ≤ (-u).val :=
  least (bits := 255) (a24 := a24_25519) (by decide +kernel) h o

theorem least_base448 {u v} (h) (o : addOrderOf (⟨some (u, v), h⟩ : Curve448.Point) = Curve448.n) :
    Curve448.G.1.val ≤ u.val ∧ Curve448.G.1.val ≤ (-u).val :=
  least (bits := 448) (a24 := a24_448) (by decide +kernel) h o

/-! ## C.3.1 -/

variable {p hdigest : ℕ} [NeZero p] [NeZero hdigest] {HASH : HASH hdigest} {seeds : ℕ → Vector Bool hdigest}
  {choose : (c : GF p) → Option {E : Curve (.prime p) // c * E.b ^ 2 = E.a ^ 3}} {suitable : Curve (.prime p) → Bool}

/-- `c` has fewer bits than `p`. -/
theorem primeC_lt (s) : primeC p HASH s < p := by
  refine (bitStringToInteger_lt _).trans_le (le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.log2_self_le (NeZero.ne p)))
  have := Nat.mul_div_le p.log2 hdigest
  simp only [Nat.add_sub_cancel, Nat.mul_comm _ hdigest]; omega

/-- The seed `s` passes steps 8 to 10 with the curve `E`. -/
def Accepts (HASH : Sp800186.HASH hdigest) (choose : (c : GF p) → Option {E : Curve (.prime p) // c * E.b ^ 2 = E.a ^ 3})
    (suitable : Curve (.prime p) → Bool) (s : Vector Bool hdigest) (E : Curve (.prime p)) : Prop :=
  let c := primeC p HASH s
  c ≠ 0 ∧ (4 * c + 27) mod p ≠ 0 ∧ (choose (.ofNat p c)).map (·.1) = some E ∧ suitable E

/-- The procedure gives the first seed that passes, and ends if there is one. -/
theorem generatePrime_eq_some_iff {i s E} : generatePrime HASH seeds choose suitable i = some (s, E) ↔
    ∃ j ≥ i, s = seeds j ∧ Accepts HASH choose suitable s E ∧
      ∀ k, i ≤ k → k < j → ∀ E', ¬Accepts HASH choose suitable (seeds k) E' := by
  constructor
  · refine generatePrime.partial_correctness HASH seeds choose suitable
      (fun i r => ∃ j ≥ i, r.1 = seeds j ∧ Accepts HASH choose suitable r.1 r.2 ∧
        ∀ k, i ≤ k → k < j → ∀ E', ¬Accepts HASH choose suitable (seeds k) E') ?_ i (s, E)
    intro f ih i r e
    have next (n : ∀ E', ¬Accepts HASH choose suitable (seeds i) E') (e : f (i + 1) = some r) : ∃ j ≥ i, r.1 = seeds j ∧
        Accepts HASH choose suitable r.1 r.2 ∧ ∀ k, i ≤ k → k < j → ∀ E', ¬Accepts HASH choose suitable (seeds k) E' := by
      obtain ⟨j, hj, h₁, h₂, h₃⟩ := ih _ _ e
      exact ⟨j, by omega, h₁, h₂, fun k h h' => h.eq_or_lt.elim (· ▸ n) (h₃ k · h')⟩
    simp only at e
    split at e
    · exact next (by grind [Accepts]) e
    split at e
    · exact next (by grind [Accepts]) e
    split at e
    · cases e; exact ⟨i, le_rfl, rfl, by grind [Accepts], by omega⟩
    · exact next (by grind [Accepts]) e
  · rintro ⟨j, hj, rfl, h, hk⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing i with
    | zero => rw [generatePrime]; grind [Accepts]
    | succ d ih =>
      have := ih (i := i + 1) (by omega) (by rwa [Nat.add_right_comm]) fun k a b => hk k (by omega) (by omega)
      have n := hk i le_rfl (by omega)
      rw [generatePrime, this, Nat.add_right_comm]
      split; · rfl
      split; · rfl
      split
      · exact (n _ ⟨by tauto, by tauto, congrArg _ ‹choose _ = _›, ‹_›⟩).elim
      · rfl

/-- A generated curve is smooth unless `a = b = 0`, and it passes C.3.2 if `a = -3`. -/
theorem Accepts.spec [GF.OddPrime p] {s E} (h : Accepts HASH choose suitable s E) :
    (E.b ≠ 0 → E.Smooth) ∧ (E.a = -3 → verifyPrime HASH E.b s) := by
  obtain ⟨-, h₈, h₉, -⟩ := h
  obtain ⟨⟨E, e⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h₉
  refine ⟨fun hb => ⟨?_⟩, fun ha => decide_eq_true (by rw [ha] at e; linear_combination e)⟩
  have : 4 * GF.ofNat p (primeC p HASH s) + 27 ≠ 0 := fun z => h₈ ((mod_eq_iff ..).2 (by
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, ← CharP.intCast_eq_zero_iff (GF p) p]; push_cast; exact z))
  change 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0
  rw [← e, show ∀ c : GF p, 4 * (c * E.b ^ 2) + 27 * E.b ^ 2 = (4 * c + 27) * E.b ^ 2 from fun _ => by ring]
  exact mul_ne_zero this (pow_ne_zero _ hb)

/-- The seed of P-256 passes with that curve. -/
theorem accepts_P256 : Accepts SHA1 (fun _ => if h : _ then some ⟨P256.toCurve, h⟩ else none) (fun _ => true)
    P256.Seed P256.toCurve := by
  simp only [Accepts, P256.primeC_seed]
  exact ⟨by decide +kernel, by decide +kernel, by rw [dif_yes (by decide +kernel)]; rfl, trivial⟩

end Standards.Sp800186
