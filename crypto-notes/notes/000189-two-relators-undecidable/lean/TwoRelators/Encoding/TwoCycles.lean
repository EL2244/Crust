import Mathlib

/-!
# Two cycles through one point (Figure 2)

The set `Ω` is the union of a cycle `σ` of length `u` and a cycle `τ` of length `v` that have exactly one point in common.
For an example we take the two axes of `ℤ/u × ℤ/v`.
-/

namespace TwoRelators

open Equiv

variable {Ω : Type} {u v : ℕ} {σ τ : Perm Ω} {o ω : Ω}

/-- `σ` is a `u`-cycle and `τ` is a `v`-cycle. Their supports meet in `o` and cover `Ω`. -/
structure TwoCycles (u v : ℕ) (σ τ : Perm Ω) (o : Ω) : Prop where
  left_order : σ ^ u = 1
  right_order : τ ^ v = 1
  left_returns : ∀ i < u, (σ ^ i) o = o → i = 0
  right_returns : ∀ j < v, (τ ^ j) o = o → j = 0
  meet : ∀ ω ≠ o, σ ω = ω ∨ τ ω = ω
  cover : ∀ ω, (∃ i < u, (σ ^ i) ω = o) ∨ ∃ j < v, (τ ^ j) ω = o

namespace TwoCycles

variable (h : TwoCycles u v σ τ o)
include h

theorem symm : TwoCycles v u τ σ o :=
  ⟨h.right_order, h.left_order, h.right_returns, h.left_returns, fun ω e => (h.meet ω e).symm, fun ω => (h.cover ω).symm⟩

/-- A point reaches `o` at most once in a turn of `σ`. -/
theorem arrives_once {i j : ℕ} (hij : i < j) (hj : j < u) (hi : (σ ^ i) ω = o) : (σ ^ j) ω ≠ o := fun e => by
  have := h.left_returns (j - i) (by omega) <| by
    conv_lhs => rw [← hi, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le, e]
  omega

/-- In a turn of `σ`, the point `o` visits no point twice. -/
theorem visits_once {i j : ℕ} (hij : i < j) (hj : j < u) : (σ ^ i) o ≠ (σ ^ j) o := fun e => by
  have := h.left_returns (j - i) (by omega) <| (σ ^ i).injective <| by
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, e]
  omega

/-- Only `o` lies on both cycles. -/
theorem eq_of_arrives {i j : ℕ} (hi : (σ ^ i) ω = o) (hj : (τ ^ j) ω = o) : ω = o := by
  by_contra e
  obtain fixed | fixed := h.meet ω e
  · exact e (Perm.pow_apply_eq_self_of_apply_eq_self fixed i ▸ hi)
  · exact e (Perm.pow_apply_eq_self_of_apply_eq_self fixed j ▸ hj)

end TwoCycles

theorem exists_twoCycles (u v : ℕ) [NeZero u] [NeZero v] : ∃ (Ω : Type) (σ τ : Perm Ω) (o : Ω), TwoCycles u v σ τ o := by
  let Ω := {p : ZMod u × ZMod v // p.1 = 0 ∨ p.2 = 0}
  let right (i : ZMod u) (p : Ω) : Ω := ⟨(if p.1.2 = 0 then p.1.1 + i else p.1.1, p.1.2), by have := p.2; grind⟩
  let up (j : ZMod v) (p : Ω) : Ω := ⟨(p.1.1, if p.1.1 = 0 then p.1.2 + j else p.1.2), by have := p.2; grind⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm Ω, ⇑σ = right 1 := by
    refine ⟨⟨right 1, right (-1), fun p => ?_, fun p => ?_⟩, rfl⟩ <;> ext <;> by_cases e : p.1.2 = 0 <;> simp [right, e]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm Ω, ⇑τ = up 1 := by
    refine ⟨⟨up 1, up (-1), fun p => ?_, fun p => ?_⟩, rfl⟩ <;> ext <;> by_cases e : p.1.1 = 0 <;> simp [up, e]
  have σ_pow (i : ℕ) (p : Ω) : (σ ^ i) p = right i p := by
    induction i <;> ext <;> by_cases e : p.1.2 = 0 <;> simp [pow_succ', right, add_assoc, *]
  have τ_pow (j : ℕ) (p : Ω) : (τ ^ j) p = up j p := by
    induction j <;> ext <;> by_cases e : p.1.1 = 0 <;> simp [pow_succ', up, add_assoc, *]
  have small {n i : ℕ} (hi : i < n) (e : (i : ZMod n) = 0) : i = 0 :=
    Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff i n).1 e) hi
  refine ⟨Ω, σ, τ, ⟨(0, 0), .inl rfl⟩, Equiv.ext (by simp [σ_pow, right]), Equiv.ext (by simp [τ_pow, up]),
    fun i hi e => small hi (by simpa [σ_pow, right] using congrArg (·.1.1) e),
    fun j hj e => small hj (by simpa [τ_pow, up] using congrArg (·.1.2) e), fun p hp => ?_, fun p => ?_⟩
  · by_cases e : p.1.2 = 0
    · have : p.1.1 ≠ 0 := fun e' => hp (Subtype.ext (Prod.ext e' e))
      exact .inr (by simp [hτ, up, this])
    · exact .inl (by simp [hσ, right, e])
  · obtain e | e := p.2
    · exact .inr ⟨(-p.1.2).val, ZMod.val_lt _, by simp [τ_pow, up, e]⟩
    · exact .inl ⟨(-p.1.1).val, ZMod.val_lt _, by simp [σ_pow, right, e]⟩

end TwoRelators
