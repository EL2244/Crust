import Theorems.Curve.Primality

/-!
Short certificates of primality on elliptic curves, for numbers of thousands of bits. A step `(t, s, a, x, y)` for `N`
leads to `q = (N + 1 - t) / s`. It claims that `P = (x, y)`, on the curve `y² = x³ + a x + b` through it, has `s P ≠ 0`
and `q s P = 0` modulo `N`. Since `s`, `a` and `x` can be small and `t` has half the length of `N`, a step is one and a
half times as long as `N`. The argument is that of `Theorems.Curve.Primality`. The formulas of `Theorems.Curve.Jacobian`
are written again with fewer long products and without type classes, which halves the kernel's time.
-/
namespace Standards.Certificate
noncomputable section

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " %' " => Nat.mod

/-- Evaluates `x` before `k` is entered. -/
def force (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec false (fun x _ => k x) (x +' 1)

def double (m a X Y Z : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  let YY := Y *' Y %' m
  let S := 4 *' X *' YY %' m
  let ZZ := Z *' Z %' m
  let M := (3 *' X *' X +' a *' ZZ *' ZZ) %' m
  force ((M *' M +' 2 *' (m -' S)) %' m) fun X₃ =>
  force ((M *' (S +' (m -' X₃)) +' 8 *' YY *' (m -' YY)) %' m) fun Y₃ =>
  force (2 *' Y *' Z %' m) fun Z₃ => k X₃ Y₃ Z₃

def add (m x y X Y Z : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  let ZZ := Z *' Z %' m
  let H := (x *' ZZ +' (m -' X)) %' m
  let R := (y *' (ZZ *' Z %' m) +' (m -' Y)) %' m
  let HH := H *' H %' m
  let HHH := HH *' H %' m
  let V := X *' HH %' m
  force ((R *' R +' (m -' HHH) +' 2 *' (m -' V)) %' m) fun X₃ =>
  force ((R *' (V +' (m -' X₃)) +' Y *' (m -' HHH)) %' m) fun Y₃ =>
  force (Z *' H %' m) fun Z₃ => k X₃ Y₃ Z₃

/-- Double and add over the bits of `k` below position `i`, with the result passed on to `done`. -/
def loop (m a x y k : ℕ) (done : ℕ → ℕ → ℕ → Bool) (i : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec done (fun i next X Y Z => double m a X Y Z fun X Y Z =>
    Nat.rec (next X Y Z) (fun _ _ => add m x y X Y Z next) (k.shiftRight i %' 2)) i

/-- `k (x, y)` is finite, and its Jacobian coordinates pass `done`. -/
def mul (m a x y k : ℕ) (done : ℕ → ℕ → ℕ → Bool) : Bool :=
  force k fun k => Nat.blt 0 k && loop m a x y k (fun X Y Z => Nat.beq (Z.gcd m) 1 && done X Y Z) k.log2 x y 1

/-- If `q` is prime then so is `N`. The last line checks that `(s q - 1) P = -P`. -/
def step (N q s a x y : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt (4 * N) ((q - 1) * (q - 1)) && Nat.beq (Nat.gcd (2 * y) N) 1 &&
  mul N a x y s (fun _ _ _ => true) &&
  mul N a x y (s * q - 1) fun X Y Z => Nat.beq (x * Z ^ 2 % N) (X % N) && Nat.beq ((y * Z ^ 3 + Y) % N) 0

abbrev Step := ℤ × ℕ × ℕ × ℕ × ℕ

/-- The number to which the steps lead. -/
def last : ℕ → List Step → ℕ
  | N, [] => N
  | N, (t, s, _) :: l => last ((N + 1 - t).toNat / s) l

def check : ℕ → List Step → Bool
  | _, [] => true
  | N, (t, s, a, x, y) :: l =>
    force N fun N => force ((N + 1 - t).toNat / s) fun q => force y fun y => step N q s a x y && check q l

end

private theorem mod_eq (x y : ℕ) : x.mod y = x % y := rfl
theorem force_eq (x : ℕ) (k : ℕ → Bool) : force x k = k x := rfl

section
variable {F : Type} [Field F] [DecidableEq F] {a b : F} {m : ℕ} (hm : (m : F) = 0) (h0 : 0 < m)
include hm h0

omit [DecidableEq F] h0 in
private theorem cast_sub {x : ℕ} (h : x ≤ m) : ((m - x : ℕ) : F) = -x := by rw [Nat.cast_sub h, hm, zero_sub]

theorem double_sound {a' X Y Z : ℕ} (ha : (a' : F) = a) {P : Pt a b} (h : JacRep P X Y Z) :
    ∃ X' Y' Z', JacRep (P + P) X' Y' Z' ∧ X' ≤ m ∧ Y' ≤ m ∧ ∀ k, double m a' X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, ?_, ?_, fun k => rfl⟩
  any_goals exact (Nat.mod_lt _ h0).le
  intro hZ
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mod_eq, cast_sub hm (Nat.mod_lt _ h0).le, cast_mod_of_zero hm,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ha] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := right_ne_zero_of_mul hZ
  have hY0 : (Y : F) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hZ)
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hZ)
  have := (h hZ0).double (l := (3 * (X : F) * X + a * (Z : F) ^ 4) / (2 * Y * Z)) (by positivity) (by field_simp)
  convert this using 1 <;> field_simp <;> ring

theorem add_sound {x y X Y Z : ℕ} {P Q : Pt a b} (h : JacRep P X Y Z) (hX : X ≤ m) (hY : Y ≤ m)
    (hQ : IsAff Q (x : F) (y : F)) :
    ∃ X' Y' Z', JacRep (P + Q) X' Y' Z' ∧ ∀ k, add m x y X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, fun k => rfl⟩
  intro hZ
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mod_eq, cast_sub hm (Nat.mod_lt _ h0).le, cast_mod_of_zero hm,
    cast_sub hm hX, cast_sub hm hY, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := left_ne_zero_of_mul hZ
  have hH := right_ne_zero_of_mul hZ
  generalize hHd : (x : F) * (Z * Z) + -X = H at hH hZ ⊢
  have hX : (X : F) = x * Z ^ 2 - H := by rw [← hHd]; ring
  have := (h hZ0).add hQ (l := ((y : F) * (Z * Z * Z) + -Y) / (Z * H))
    (fun e => hH (by rw [← hHd, ← e]; field_simp; ring)) (by rw [hX]; field_simp; ring)
  convert this using 1 <;> rw [hX] <;> field_simp <;> ring

theorem loop_sound {a' x y k : ℕ} {done} (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F)) :
    ∀ (i X Y Z : ℕ), JacRep ((k >>> i) • P) X Y Z → loop m a' x y k done i X Y Z →
      ∃ X Y Z, JacRep (k • P) X Y Z ∧ done X Y Z
  | 0, X, Y, Z, h, e => ⟨X, Y, Z, h, e⟩
  | i + 1, X, Y, Z, h, e => by
    obtain ⟨X', Y', Z', h', hX, hY, e'⟩ := double_sound hm h0 ha h
    obtain ⟨X'', Y'', Z'', h'', e''⟩ := add_sound hm h0 h' hX hY hP
    change double m a' X Y Z (fun X Y Z => Nat.rec (loop m a' x y k done i X Y Z)
      (fun _ _ => add m x y X Y Z (loop m a' x y k done i)) (k >>> i % 2)) at e
    have : k >>> i = k >>> (i + 1) + k >>> (i + 1) + k >>> i % 2 := by rw [Nat.shiftRight_succ]; omega
    rw [e'] at e
    obtain hb | hb := Nat.mod_two_eq_zero_or_one (k >>> i) <;> rw [hb] at e this
    · exact loop_sound ha hP i _ _ _ (by rwa [this, add_zero, add_nsmul]) e
    · exact loop_sound ha hP i _ _ _ (by rwa [this, add_nsmul, add_nsmul, one_nsmul]) (e'' _ ▸ e)

theorem mul_sound {a' x y k : ℕ} {done} (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F))
    (h : mul m a' x y k done) :
    0 < k ∧ ∃ X Y Z : ℕ, (Z : F) ≠ 0 ∧ IsAff (k • P) ((X : F) / Z ^ 2) ((Y : F) / Z ^ 3) ∧ done X Y Z := by
  simp only [mul, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
  have e : k >>> k.log2 = 1 := by
    have := Nat.log2_self_le h.1.ne'; have := Nat.lt_log2_self (n := k)
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  obtain ⟨X, Y, Z, hr, hd⟩ := loop_sound hm h0 ha hP _ _ _ _ (fun _ => by simpa [e] using hP) h.2
  simp only [Bool.and_eq_true, Nat.beq_eq] at hd
  have hZ := cast_ne_zero_of_gcd hm hd.1
  exact ⟨h.1, X, Y, Z, hZ, hr hZ, hd.2⟩

end

theorem step_sound {N q s a x y : ℕ} (h : step N q s a x y) (hq : q.Prime) : N.Prime := by
  simp only [step, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h4⟩, hy⟩, hs⟩, ho⟩ := h
  by_contra hN
  have := Fact.mk (Nat.minFac_prime h1.ne')
  have hsq := Nat.minFac_sq_le_self (by omega) hN
  have h0 : (N : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.minFac_dvd N)
  obtain ⟨P, hP⟩ : ∃ P : Pt (a : ZMod N.minFac) (y ^ 2 - x ^ 3 - a * x), IsAff P x y :=
    ⟨_, nonsingular_of_two_mul_ne_zero (by ring) (by exact_mod_cast cast_ne_zero_of_gcd h0 hy), rfl⟩
  obtain ⟨-, _, _, _, -, hs, -⟩ := mul_sound h0 (by omega) rfl hP hs
  obtain ⟨hk, X, Y, Z, hZ, ho, e⟩ := mul_sound h0 (by omega) rfl hP ho
  simp only [Bool.and_eq_true, Nat.beq_eq] at e
  have eX := congrArg (Nat.cast : ℕ → ZMod N.minFac) e.1
  have eY := congrArg (Nat.cast : ℕ → ZMod N.minFac) e.2
  simp only [cast_mod_of_zero h0, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero] at eX eY
  rw [← eX, eq_neg_of_add_eq_zero_right eY, mul_div_cancel_right₀ _ (pow_ne_zero _ hZ), neg_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hZ)] at ho
  have hd := prime_dvd_card hq hs.ne_zero (by
    rw [← mul_nsmul, show s * q = s * q - 1 + 1 by omega, succ_nsmul, ho.point_eq hP.neg, neg_add_cancel])
  have hle := (Nat.le_of_dvd Nat.card_pos hd).trans Pt.card_le
  rw [ZMod.card] at hle
  have : (q - 1) * (q - 1) ≤ (2 * N.minFac) * (2 * N.minFac) := Nat.mul_self_le_mul_self (by omega)
  nlinarith

/-- If the steps are accepted and lead to a prime, they start from a prime. -/
theorem check_sound : ∀ {l : List Step} {N : ℕ}, check N l → (last N l).Prime → N.Prime
  | [], _, _, h => h
  | (_, _, _, _, _) :: _, _, h, hq => by
    simp only [check, last, force_eq, Bool.and_eq_true] at h hq
    exact step_sound h.1 (check_sound h.2 hq)

end Standards.Certificate
