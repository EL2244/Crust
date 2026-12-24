import ShannonKEM.ClassicalSecurity.ManyCiphertexts.AttackerAsTest
/-!
# How the attacker divides her queries among the challenges

If a ciphertext is uniform, she can hit its message only by guessing, and only her queries with its salt
count as guesses. Which salts she uses may depend on her input. So the solver has to be able to test this
as well, in order to show that she treats real and uniform ciphertexts almost alike.
-/
namespace ShannonKEM.Basic
variable {Hard : ℕ → ℕ → ℕ → ℕ → Prop} {P : Shape} {U S T' : ℕ}

/-- The salts of the `n` hash queries of the attacker `Q`. A query is worth `θ` guesses, and carries the
salt of at most `μ` challenges. -/
structure SaltCount (Q : HitTest Hard P U S T') (n : ℕ) (μ θ : ℚ) where
  /-- The probability that her query number `i` carries the salt of challenge `s`. -/
  carries (i : Fin n) (s : Fin S) (N : Fin U → KeyMatrix P) (ct : Fin S → CiphertextMatrix P) : ℚ
  bounded : ∀ i s N ct, 0 ≤ carries i s N ct ∧ carries i s N ct ≤ 1
  /-- A message that is independent of her input can only be guessed. -/
  guess : ∀ m N ct s, (avg fun message => Q.hitChance (Function.update m s message) (· = s) N ct) ≤
    (∑ i, carries i s N ct) * (θ * ((2 : ℚ) ^ P.lm)⁻¹)
  total : ∀ i N ct, ∑ s, carries i s N ct ≤ μ
  canRun : ∀ i s, SolverCanRun Hard P U S T' fun N ct => 1 - carries i s N ct

end ShannonKEM.Basic
