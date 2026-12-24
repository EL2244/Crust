import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation
import CircuitMinimization.Basic

/-! # Symmetric encryption for a reduction

The reduction from sums to the hint problem uses the generator as a cipher. Nobody has to be able to encrypt: the coins are advice.
What matters is that, for fixed coins, each bit of a ciphertext depends on one bit of the key or the message, so that hybrid
arguments pass through an encryption for free. A Str is a space of bit strings. -/

noncomputable section
namespace CircuitMinimization.Sums
open Pke
open Pke.Kdm (Str)

/-- Encryption of one message from A under a key of lam bits, secure against size S. -/
structure Encryption (lam S : ℕ) (ε : ℝ) (A : Str) (cost : ℕ) : Type 1 where
  Ct : Str
  Ω : Coins
  enc : Ω → V lam × A → Ct
  dec : V lam × Ct → A
  shift : ∀ ω, IsShift (enc ω)
  correct : ∀ ω k a, dec (k, enc ω (k, a)) = a
  secure : ∀ a a', (law fun p : Ω × V lam => enc p.1 (p.2, a)) ≈[S, cost * ε] law fun p : Ω × V lam => enc p.1 (p.2, a')
  short : len Ct ≤ cost
  circuit : HasCirc dec cost

/-- Encryption for messages of every length, at a cost of t for each bit. All that follows is relative to one such cipher. -/
structure Cipher : Type 1 where
  (lam t S : ℕ)
  ε : ℝ
  on : ∀ A : Str, Encryption lam S ε A (t * (len A + 1))
  local_dec : ∀ A, LocalCirc (on A).dec t
  long_keys : 24 ≤ lam
  lam_le : lam ≤ t
  rarely_guessed : (lam : ℝ) / 2 ^ lam ≤ ε

namespace Cipher
variable (C : Cipher) {α β : Type} [Bits α] [Bits β]

abbrev Key : Type := V C.lam

theorem ε_nonneg : 0 ≤ C.ε := le_trans (by positivity) C.rarely_guessed

/-- The two distributions are indistinguishable, with n times the error of the cipher. -/
def Near (n : ℕ) (μ ν : Law α) : Prop := μ ≈[C.S, n * C.ε] ν

variable {C} {n m : ℕ} {μ ν π : Law α}

theorem Near.mono (h : C.Near n μ ν) (le : n ≤ m) : C.Near m μ ν :=
  Indist.mono h le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) C.ε_nonneg)

theorem Near.of_eq (h : μ = ν) : C.Near n μ ν :=
  (Indist.of_eq h).mono le_rfl (mul_nonneg (Nat.cast_nonneg n) C.ε_nonneg)

theorem Near.symm (h : C.Near n μ ν) : C.Near n ν μ := Indist.symm h

theorem Near.trans (h : C.Near n μ ν) (h' : C.Near m ν π) : C.Near (n + m) μ π :=
  (Indist.trans h h').mono le_rfl (by push_cast; rw [add_mul])

/-- Any random map under which each output bit depends on one input bit keeps two random strings indistinguishable. -/
theorem Near.shift {Ω Ω' Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ] {X : Ω → α}
    {Y : Ω' → α} (h : C.Near n (law X) (law Y)) (Φ : Ξ → α → β) (hΦ : ∀ ξ, IsShift (Φ ξ)) :
    C.Near n (law fun p : Ξ × Ω => Φ p.1 (X p.2)) (law fun p : Ξ × Ω' => Φ p.1 (Y p.2)) :=
  Indist.shift_advice h hΦ

/-- The hybrid argument over independent strings. -/
theorem Near.pi {ι : Type} [Fintype ι] {Ω Ω' : ι → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)]
    [∀ i, Nonempty (Ω' i)] {X : ∀ i, Ω i → α} {Y : ∀ i, Ω' i → α} (h : ∀ i, C.Near n (law (X i)) (law (Y i))) :
    C.Near (Fintype.card ι * n) (law fun (ω : ∀ i, Ω i) i => X i (ω i)) (law fun (ω : ∀ i, Ω' i) i => Y i (ω i)) := by
  classical
  exact (Indist.pi (A := fun _ => α) h).mono le_rfl (by simp [mul_assoc])

end Cipher

theorem affine_of_shift {α β : Type} [Bits α] [Bits β] {f : α → β} (h : IsShift f) : IsAffine f := fun j => by
  obtain ⟨u, hu, c, e⟩ := h j
  rw [funext e]
  exact add_mem (subset_affSpan hu) (const_mem_affSpan c)

/-- The string a if the bit is set, and otherwise nothing. -/
def when {A : Type} [Zero A] (b : F2) (a : A) : A := if b = 1 then a else 0

@[simp] theorem when_one {A : Type} [Zero A] (a : A) : when 1 a = a := ite_eq_left rfl
@[simp] theorem when_zero {A : Type} [Zero A] (a : A) : when 0 a = 0 := ite_eq_right (by decide)

@[fun_prop] theorem isShift_when {α A : Type} [Bits α] [Bits A] [Zero A] {f : α → F2} (a : A) (hf : IsShift f) :
    IsShift fun x => when (f x) a :=
  (IsShift.of_F2 fun b => when b a).comp hf

end CircuitMinimization.Sums
