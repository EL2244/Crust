import PermutablePRP.Background.Hybrid
import PermutablePRP.Tests
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-!
# An oracle with pseudorandom answers looks like one with uniform answers

An attacker sees few of the answers. So the oracle can be played from a short list of samples, and these are replaced one at
a time.
-/

noncomputable section
namespace PermutablePRP.LazySampling
open Complexity Cryptography Finset Function

variable {C : Tests} {Q R X : Type} [Bits R] {S t m lam : ℕ} {ε : ℝ}

/-- An attacker whose oracle can be played from `t` samples has at most `t` times the advantage against one sample. Here each
answer is a uniform seed together with a pair of seeds. -/
theorem advantage_le [Finite Q] {G : Str lam → Str lam × Str lam} {D : (Q → Str lam × Str lam × Str lam) → ℝ}
    (lazy : C.PlaysLazily D t S) (fooled : C.FooledBy G (S + 12 * (t * lam)) ε) (nonneg : 0 ≤ ε) :
    |(((unif (Str lam)).prod (law G)).iid Q).ex D - (((unif (Str lam)).prod (unif _)).iid Q).ex D| ≤ t * ε := by
  obtain ⟨t', le, D', small, plays⟩ := lazy
  rw [plays, plays]
  refine le_trans (abs_ex_pi_sub_le fun x i => ?_) (mul_le_mul_of_nonneg_right (by simpa using le) nonneg)
  rw [Law.ex_prod, Law.ex_prod]
  refine (unif (Str lam)).abs_ex_sub_le_const fun own => ?_
  have wires : IsProj fun pair : Str lam × Str lam => update x i (own, pair) := by fun_prop
  refine fooled _ (C.mono (C.comp small (wires.hasCirc (s := 0))) ?_)
  have := Nat.mul_le_mul_right lam le
  simp only [len_fun, len_prod, len_F2, Fintype.card_fin, Nat.mul_one, Nat.mul_add]
  omega

/-- A test may be run on the output of a circuit with an oracle. -/
theorem playsLazily [Bits Q] [Finite Q] [Faithful Q] [Bits X] {A : (Q → R) → X → Str m} {D : Str m → ℝ}
    (circuit : HasOracleCirc A t) (test : C.Has D S) (x : X) :
    C.PlaysLazily (fun O => D (A O x)) t (S + 9 * lazySize (len Q) (len R) t + 4 * m) := by
  obtain ⟨t', le, B, small, plays⟩ := circuit.exists_lazy
  let read (v : Idx (Str m) → F2) : Str m := fun i => v ⟨i, ()⟩
  have whole : HasCirc (fun r => read (B (x, r))) (lazySize (len Q) (len R) t) :=
    IsProj.comp_circ (g := read) (by fun_prop) (small.comp_proj (by fun_prop))
  exact ⟨t', le, _, C.mono (C.comp test whole) (by simp), fun μ => congrArg (Law.ex · fun v => D (read v)) (plays μ x)⟩

end PermutablePRP.LazySampling
