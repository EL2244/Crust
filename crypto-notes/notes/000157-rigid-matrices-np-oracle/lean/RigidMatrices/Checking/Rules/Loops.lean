import RigidMatrices.Checking.Rules.Ranges

/-!
# Recursion, sums and powers

To run a recursion, a verifier guesses all the intermediate values and checks each step on its own.
-/

noncomputable section

namespace RigidMatrices

open Pairing Data Finset

variable {Γ : Type} [Context Γ] {m : Slack} {T a e n : Γ → ℕ} {D ι : Γ → Type} [∀ γ, Data (D γ)] [∀ γ, Data (ι γ)]

namespace Reads

/-- A recursion of `n` steps on numbers that stay short costs `n` times as much as one step. -/
theorem recursion_nat (s : Γ → ℕ → ℕ) (step : ∀ γ, Fin (n γ) → ℕ → ℕ)
    (next : ∀ γ (i : Fin (n γ)), s γ (i + 1) = step γ i (s γ i))
    {b : ℕ → ℕ → ℕ} (hb : Tame b) (short : ∀ γ B, Below B γ → ∀ i ≤ n γ, s γ i ≤ b (logOrder γ) B)
    (hn : Reads m (fun _ => 0) n) (start : Reads m (fun _ => 0) fun γ => s γ 0)
    (hstep : Reads m (fun x : (Σ γ, Fin (n γ)) × ℕ => T x.1.1) fun x => step x.1.1 x.1.2 x.2) :
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => s γ (n γ) := by
  refine Computes.reads ⟨⟨b, hb, fun γ B fits _ => short γ B fits _ le_rfl⟩, ?_⟩
  have steps := Checks.forall_mul (Γ := (Γ × ℕ) × Table) (T := fun x => T x.1.1) (ι := fun x => Fin (n x.1.1))
    (P := fun x i => x.2.get (i + 1) = step x.1.1 i (x.2.get i)) (.fin (m := m) (by checkable)) (by checkable)
  have ends : Checks m (fun _ => 0) fun x : (Γ × ℕ) × Table => x.2.get 0 = s x.1.1 0 ∧ x.2.get (n x.1.1) = x.1.2 := by
    checkable
  refine Checks.guess (steps.and (ends.mono .const)) hb (fun x B fits eq => ?_) fun x t ⟨steps, first, last⟩ => ?_
  · refine ⟨⟨fun i => s x.1 (min i (n x.1))⟩,
      fun _ => short x.1 B (fun k => (Nat.left_le_pair _ _).trans (fits k)) _ (min_le_right _ _), fun i => ?_,
      by simpa using eq⟩
    simpa only [min_eq_left i.2.le, min_eq_left (Nat.succ_le_of_lt i.2)] using next x.1 i
  · suffices ∀ i ≤ n x.1, t.get i = s x.1 i from (this _ le_rfl).symm.trans last
    intro i
    induction i with
    | zero => exact fun _ => first
    | succ i ih => exact fun lt => (steps ⟨i, lt⟩).trans ((congrArg _ (ih (by omega))).trans (next x.1 ⟨i, lt⟩).symm)

/-- A recursion whose values are words. -/
theorem recursion [∀ γ, Word (D γ)] (s : ∀ γ, ℕ → D γ) (step : ∀ γ, Fin (n γ) → D γ → D γ)
    (next : ∀ γ (i : Fin (n γ)), s γ (i + 1) = step γ i (s γ i)) (hD : Guessable m D) (hn : Reads m (fun _ => 0) n)
    (start : Reads m (fun _ => 0) fun γ => s γ 0)
    (hstep : Reads m (fun x : Σ x : Σ γ, Fin (n γ), D x.1 => T x.1.1) fun x => step x.1.1 x.1.2 x.2) :
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => s γ (n γ) := by
  obtain ⟨b, hb, le⟩ := hD.short
  refine (recursion_nat (T := T) (fun γ i => key (s γ i)) (fun γ i k => Data.read (fun x => step γ i x) (pair k 0))
    (fun γ i => ?_) hb (fun γ B fits _ _ => le γ B fits _ 0) hn (by checkable) (by checkable)).of_read
    fun _ => funext (Word.read_eq _)
  rw [read_pi _ (left_pair _ _).symm, right_pair, next]
  rfl

private theorem sum_lt_succ {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (i : Fin n) :
    (∑ j : Fin n, if j.1 < i + 1 then f j else 0) = (∑ j : Fin n, if j.1 < i then f j else 0) + f i := by
  rw [show f i = ∑ j, if j = i then f j else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp

theorem sum_nat {f : ∀ γ, Fin (n γ) → ℕ} (hn : Reads m (fun _ => 0) n)
    (hf : Reads m (fun x : Σ γ, Fin (n γ) => T x.1) fun x => f x.1 x.2) :
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => ∑ i, f γ i := by
  obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro hn.short hf.short
  refine (recursion_nat (T := T) (fun γ i => ∑ j : Fin (n γ), if j.1 < i then f γ j else 0) (fun γ i k => k + f γ i)
    (fun _ => sum_lt_succ _) (ha.mul (hb.comp (Tame.input.pairBound ha))) (fun γ B fits i _ => ?_) hn
    ((Reads.const (a := 0)).congr (by simp)) (by checkable)).congr (by simp)
  have length : n γ ≤ _ := le γ B fits 0
  have term (j : Fin (n γ)) : f γ j ≤ b (logOrder γ) (pairBound B (a (logOrder γ) B)) :=
    le' ⟨γ, j⟩ _ (fits.prod (y := j) fun _ => j.2.le.trans length) 0
  refine (sum_le_sum (g := fun _ => b (logOrder γ) (pairBound B (a (logOrder γ) B))) fun j _ => ?_).trans ?_
  · split_ifs; exacts [term j, Nat.zero_le _]
  · simpa using Nat.mul_le_mul_right _ length

/-- A sum in a finite monoid, which may be part of the input. -/
theorem sum_of_add [∀ γ, Word (D γ)] [∀ γ, AddCommMonoid (D γ)] {f : ∀ γ, Fin (n γ) → D γ} (hD : Guessable m D)
    (zero : Reads m (fun _ => 0) fun γ => (0 : D γ))
    (add : Reads m (fun _ => 0) fun x : Σ γ, D γ × D γ => x.2.1 + x.2.2)
    (hn : Reads m (fun _ => 0) n) (hf : Reads m (fun x : Σ γ, Fin (n γ) => T x.1) fun x => f x.1 x.2) :
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => ∑ i, f γ i := by
  obtain ⟨table, htable, same⟩ :
      ∃ table : ∀ γ, D γ × D γ → D γ, Reads m (fun _ => 0) table ∧ ∀ γ x y, x + y = table γ (x, y) :=
    ⟨_, lam (f := fun γ (x : D γ × D γ) => x.1 + x.2) (hD.prod hD) add, fun _ _ _ => rfl⟩
  exact (recursion (T := T) (fun γ i => ∑ j : Fin (n γ), if j.1 < i then f γ j else 0) (fun γ i k => table γ (k, f γ i))
    (fun _ _ => (sum_lt_succ _ _).trans (same _ _ _)) hD hn (zero.congr (by simp)) (by checkable)).congr (by simp)

/-- A power whose exponent is polylogarithmic still fits in a word. -/
@[checkable] theorem pow (small : Polylog n) (ha : Reads m T a) (hn : Reads m (fun _ => 0) n) :
    Reads m T fun γ => a γ ^ n γ := by
  suffices Reads m (fun _ => 0) fun x : Γ × ℕ => x.2 ^ n x.1 from (ha.computes.bind (this.free _).computes).reads
  have few : AtMost m (fun _ => 0) fun x : Γ × ℕ => n x.1 := (small.comp Prod.fst).of_polylog
  obtain ⟨c, le⟩ := small
  refine (recursion_nat (Γ := Γ × ℕ) (n := fun x => n x.1) (T := fun _ => 0) (fun x i => x.2 ^ i) (fun x _ k => k * x.2)
    (fun _ _ => rfl) ((Tame.input.add (.const 1)).pow c) (fun x B fits i hi => ?_) (by checkable) (Reads.const (a := 1))
    (by checkable)).mono few.loop
  have base : x.2 ≤ B := (Nat.right_le_pair _ _).trans (fits 0)
  exact (Nat.pow_le_pow_left (by omega) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos B) (hi.trans (by simpa [Slack.base] using le x.1)))

end Reads

/-- A fixed monoid in which a verifier can add up a list. -/
class Summed (M : Type) [AddCommMonoid M] [Data M] : Prop where
  sum {Γ : Type} [Context Γ] {m : Slack} {T n : Γ → ℕ} {f : ∀ γ, Fin (n γ) → M} : Reads m (fun _ => 0) n →
    (Reads m (fun x : Σ γ, Fin (n γ) => T x.1) fun x => f x.1 x.2) →
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => ∑ i, f γ i

variable {M : Type} [AddCommMonoid M] [Data M]

instance : Summed ℕ := ⟨Reads.sum_nat⟩
instance [Word M] [Finite M] : Summed M := ⟨Reads.sum_of_add (D := fun _ => M) .const .const (by checkable)⟩

namespace Reads

variable [Summed M] [∀ γ, Fintype (ι γ)] {f : ∀ γ, ι γ → M}

/-- A sum multiplies the cost by its length. -/
theorem sum_mul (hι : Enumerated m n ι) (hf : Reads m (fun x : Σ γ, ι γ => T x.1) fun x => f x.1 x.2) :
    Reads m (fun γ => n γ * (T γ + 1)) fun γ => ∑ i, f γ i := by
  obtain ⟨hn, nth, onto, hnth⟩ := hι
  exact (Summed.sum (T := T) (f := fun γ i => f γ (nth γ i)) hn (by checkable)).congr fun γ =>
    ((onto γ).sum_comp _).symm

@[checkable] theorem sum_few (hι : Enumerated m n ι) (few : AtMost m (fun _ => 0) n)
    (hf : Reads m (fun x : Σ γ, ι γ => T x.1) fun x => f x.1 x.2) : Reads m T fun γ => ∑ i, f γ i :=
  (sum_mul hι hf).mono few.loop

@[checkable] theorem sum (hι : Enumerated .polylog n ι) (size : HasExponent a n) (le : ∀ γ, a γ ≤ e γ)
    (hf : Reads .polylog (fun x : Σ γ, ι γ => 2 ^ (e x.1 - a x.1)) fun x => f x.1 x.2) :
    Reads .polylog (fun γ => 2 ^ e γ) fun γ => ∑ i, f γ i :=
  (sum_mul (T := fun γ => 2 ^ (e γ - a γ)) hι hf).mono (size.loop le)

end Reads

attribute [checkable] sum_range sum_filter card_filter

end RigidMatrices
