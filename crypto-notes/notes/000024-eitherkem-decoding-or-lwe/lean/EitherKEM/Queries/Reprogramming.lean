import EitherKEM.Hashing.Hiding
import EitherKEM.Queries.Find
import EitherKEM.Queries.Guess
/-!
# Reprogramming at unpredictable inputs (in place of Lemma 10.1)

The paper quotes the bound `Z p / 2` from ShannonKEM. We use its own two lemmas instead, and puncture the run at the
queries that the change affects. The resulting bound, `Usage.notices`, is linear in `p` for a classical attacker. For a
quantum one it has a square root, which the main theorem can afford.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)
variable {I : QuantumInterface} {In Ω : Type}

/-- A program hardly notices a random change to its oracles that affects each fixed query with probability at most
`p`. -/
theorem reprogramming (E : QuantumProgram I In Unit) (x : Bits In) (O : I.Oracles) (μ : Law Ω) (O' : Ω → I.Oracles)
    {p : ℝ} (rare : ∀ k q, μ.pr (fun ω => O' ω k q ≠ O k q) ≤ p) :
    |μ.ex (fun ω => E.accepts (O' ω) x) - E.accepts O x| ≤ (usage E).notices p := by
  let affected ω : QuerySet I := fun k q => O' ω k q ≠ O k q
  have hidden : IsHidden μ affected (fun _ _ => True) p :=
    ⟨affected, fun _ _ => False, fun _ _ _ => (or_iff_left id).symm, rare, fun _ _ inside _ => inside⟩
  have close := one_way_to_hiding E μ (fun _ => O) O' (fun _ => O) affected (fun _ => x)
    (fun _ _ _ => not_not.1) fun _ _ _ _ => rfl
  have measured := hidden.rarely_stops_superposed E O x
  simp only [true_and] at measured
  rw [Law.ex_const] at close
  exact close.trans <| add_le_add (hidden.rarely_stops E O x) <| Real.sqrt_le_sqrt <| by
    linarith [mul_le_mul_of_nonneg_left measured (Nat.cast_nonneg (α := ℝ) (usage E).Δ)]

variable {P : Params} {SecretKey Coins PK CT V : Type} {h d J : ℕ}

/-- A hash oracle and a decapsulation oracle. -/
def twoOracles (H : P.Hash) (D : Bits CT → Bits (V ⊕ Fin P.keyLength)) : (queries P CT V h d).Oracles
  | .hash => H
  | .decaps => D

@[simp] theorem KEM.oracles_eq (K : KEM P SecretKey Coins PK CT V) (H : P.Hash) (σ : SecretKey)
    (challenge : Fin J → Bits CT) : K.oracles (h := h) (d := d) H σ challenge =
      twoOracles H fun ct => if ∃ c, challenge c = ct then 0 else (K.decaps H σ ct).1 ⧺ (K.decaps H σ ct).2 := by
  funext k
  cases k <;> rfl

/-- An attacker on a KEM has the property that `Hashing/Hiding.lean` relies on. -/
theorem observer (E : QuantumProgram (queries P CT V h d) In Unit) (x : Bits In) :
    Observer (usage E) fun H D => E.accepts (twoOracles H D) x where
  isProb _ _ := ⟨E.accepts_nonneg .., E.accepts_le_one ..⟩
  notices μ H D H' D' _ hashes decapsulations :=
    reprogramming E x (twoOracles H D) μ (fun ω => twoOracles (H' ω) (D' ω)) fun
      | .hash => hashes
      | .decaps => decapsulations

end EitherKEM
