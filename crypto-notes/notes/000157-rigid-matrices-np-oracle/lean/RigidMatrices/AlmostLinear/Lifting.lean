import RigidMatrices.AlmostLinear.Verifiable
import RigidMatrices.Decomposition.Rigidity

/-!
# From modulo `p` to modulo `p ^ a`

The prover decomposes matrices only modulo `p`. But if it can write every matrix in some form modulo `p`, it can do so
modulo `p ^ a` with `a` terms. It subtracts what it has, divides by the power of `p` that it has reached, and repeats.
This is the fact that the paper calls (Lifting).
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset

variable {p : ℕ} [Fact p.Prime]

/-! ## One more digit -/

section

variable {m n : Type}

/-- The matrix with the given `a` digits in base `p`. The digits may be larger than `p`. -/
def expansion (p a : ℕ) (digit : ℕ → Matrix m n ℕ) : Matrix m n ℕ := ∑ i ∈ range a, p ^ i • digit i

/-- The first `i` digits give `V` modulo `p ^ i`. -/
def Approximates (p i : ℕ) (digit : ℕ → Matrix m n ℕ) (V : Matrix m n ℕ) : Prop :=
  ∀ u v, V u v % p ^ i = expansion p i digit u v % p ^ i

/-- Modulo `p`, this is `(V - E) / p ^ i`. -/
def shortfall (p i : ℕ) (V E : Matrix m n ℕ) : Matrix m n ℕ := .of fun u v => V u v / p ^ i + (p - 1) * (E u v / p ^ i)

theorem next_digit {i x y d : ℕ} (low : x % p ^ i = y % p ^ i)
    (digit : (x / p ^ i + (p - 1) * (y / p ^ i)) % p = d % p) : x % p ^ (i + 1) = (y + p ^ i * d) % p ^ (i + 1) := by
  have pos := NeZero.pos p
  have cancel : y / p ^ i + (x / p ^ i + (p - 1) * (y / p ^ i)) = x / p ^ i + p * (y / p ^ i) := by
    have := Nat.le_mul_of_pos_left (y / p ^ i) pos
    rw [Nat.sub_one_mul]
    omega
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
    ← Nat.add_mod_mod, ← digit, Nat.add_mod_mod, cancel, Nat.add_mul_mod_self_left, low]

/-- Anything that agrees with the shortfall modulo `p` will do as the next digit. -/
theorem Approximates.succ {D : Type} {value : D → Matrix m n ℕ} {i : ℕ} {d : ℕ → D} {V : Matrix m n ℕ}
    (h : Approximates p i (fun j => value (d j)) V)
    (found : ∃ next, Agrees (reduced p (shortfall p i V (expansion p i fun j => value (d j)))) (value next)) :
    ∃ d : ℕ → D, Approximates p (i + 1) (fun j => value (d j)) V := by
  obtain ⟨next, digit⟩ := found
  have longer : expansion p (i + 1) (fun j => value (Function.update d i next j)) =
      expansion p i (fun j => value (d j)) + p ^ i • value next := by
    rw [expansion, expansion, sum_range_succ, Function.update_self]
    exact congrArg (· + _) (sum_congr rfl fun j lt => by rw [Function.update_of_ne (mem_range.1 lt).ne])
  refine ⟨Function.update d i next, fun u v => ?_⟩
  rw [longer]
  exact next_digit (h u v) (digit u v)

end

/-! ## The prover -/

variable {Γ : Type} [Context Γ] {a n : Γ → ℕ}

/-- The prover decomposes any matrix of order at most `N`, or aborts. -/
theorem decomposes (M : ∀ γ, Square (n γ) (ZMod p)) (le : ∀ γ, n γ ≤ 2 ^ logOrder γ)
    (hn : PolyAccessible n := by checkable) (hM : PolyAccessible M := by checkable) :
    OrAborts (Hard p) fun γ => Decomposable (n γ / 2 ^ logRatio (logOrder γ)) (2 ^ logSparsity (logOrder γ)) (M γ) := by
  have small : PolySize n := AtMost.of_le (b := fun γ : Γ => 2 ^ logOrder γ) (by checkable) n le
  refine (OrAborts.examine M hn small hM).mono fun γ easy => of_not_not fun no => easy ⟨?_, le γ, no⟩
  exact not_le.1 fun tiny => no (.of_card_le (by simpa using tiny))

theorem order_div_ratio (ν : ℕ) : 2 ^ ν / 2 ^ logRatio ν = 2 ^ logRank ν :=
  Nat.pow_div (by have := parameters ν; omega) Nat.two_pos

/-- The prover keeps up an invariant for `n` steps. Before each step, the oracle finds a state that satisfies it. -/
theorem maintains {D : Γ → Type} [∀ γ, Data (D γ)] (n : Γ → ℕ) (Invariant : ∀ γ, ℕ → D γ → Prop)
    (step : OrAborts (Hard p) fun z : Σ x : Σ γ, Fin (n γ), D x.1 =>
      Invariant z.1.1 z.1.2 z.2 → ∃ d, Invariant z.1.1 (z.1.2 + 1) d)
    (inNP : InNP fun z : Σ x : Σ γ, Fin (n γ), D x.1 => Invariant z.1.1 z.1.2 z.2 := by checkable)
    (hD : Guessable .poly D := by checkable) (hn : PolyAccessible n := by checkable)
    (small : PolySize n := by checkable) :
    OrAborts (Hard p) fun γ => (∃ d, Invariant γ 0 d) → ∃ d, Invariant γ (n γ) d :=
  .induction (Q := fun γ i => ∃ d, Invariant γ i d) (.search (by checkable) inNP step) hn small

/-- **Lifting.** Here `D` is the form in which the prover can write any matrix modulo `p`. -/
theorem lifting {w : ℕ → ℕ} {D : ℕ → Type} [∀ ν, Data (D ν)] (value : ∀ ν, D ν → Matrix (Fin (2 ^ ν)) (Fin (w ν)) ℕ)
    (first : OrAborts (Hard p) fun x : Σ ν, Matrix (Fin (2 ^ ν)) (Fin (w ν)) (Fin p) => ∃ d, Agrees x.2 (value x.1 d))
    (blank : ∀ ν, D ν) (V : ∀ γ, Matrix (Fin (2 ^ logOrder γ)) (Fin (w (logOrder γ))) (Fin (p ^ a γ)))
    (hV : PolyAccessible V) (ha : Accessible a) (few : Polylog a) (hw : PolyAccessible w := by checkable)
    (narrow : PolySize w := by checkable) (hD : Guessable .poly D := by checkable)
    (hvalue : PolyAccessible fun x : Σ ν, D ν => value x.1 x.2 := by checkable) :
    OrAborts (Hard p) fun γ => ∃ d : ℕ → D (logOrder γ), Agrees (V γ) (expansion p (a γ) fun i => value _ (d i)) := by
  refine (maintains a (fun γ i (d : ℕ → D (logOrder γ)) => Approximates p i (fun j => value _ (d j)) (naturals (V γ)))
    ?_).mono fun γ lifts => ?_
  · have digit := first.comp (fun z : Σ x : Σ γ, Fin (a γ), ℕ → D (logOrder x.1) => ⟨logOrder z.1.1,
      reduced p (shortfall p z.1.2 (naturals (V z.1.1)) (expansion p z.1.2 fun j => value _ (z.2 j)))⟩)
      (by checkable) fun _ => rfl
    exact digit.mono fun _ found reached => reached.succ found
  · obtain ⟨d, agrees⟩ := lifts ⟨fun _ => blank _, by simp [Approximates, Nat.mod_one]⟩
    exact ⟨d, fun u v => (Nat.mod_eq_of_lt (Fin.is_lt _)).symm.trans (agrees u v)⟩

/-- The prover describes any matrix modulo `p`. -/
theorem describes (V : ∀ γ : Γ, Square (2 ^ logOrder γ) (Fin p)) (hV : PolyAccessible V := by checkable) :
    OrAborts (Hard p) fun γ => ∃ F : Description p (logOrder γ), Agrees (V γ) F.value := by
  refine (decomposes (fun γ => residues p (naturals (V γ))) fun _ => le_rfl).mono fun γ decomposable => ?_
  rw [order_div_ratio] at decomposable
  exact (exists_description decomposable).imp fun _ same => agrees_iff.2 same.symm

/-- The prover writes any matrix modulo `p ^ a` in terms of `a` descriptions. -/
theorem lift_to_descriptions (V : ∀ γ, Square (2 ^ logOrder γ) (Fin (p ^ a γ))) (hV : PolyAccessible V := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    OrAborts (Hard p) fun γ =>
      ∃ F : ℕ → Description p (logOrder γ), Agrees (V γ) (expansion p (a γ) fun i => (F i).value) :=
  lifting (w := fun ν => 2 ^ ν) (D := Description p) (fun _ F => F.value)
    (describes fun x : Σ ν, Square (2 ^ ν) (Fin p) => x.2) (fun _ => ⟨⟨0, 0⟩, 0, 0⟩) V hV ha few

end RigidMatrices.AlmostLinear
