import QuantumIdealCipher.Equivalence.Stateless
import QuantumIdealCipher.Equivalence.Words

/-! # Using only some inputs, or only one key

The simulator answers from its private randomness the queries that the construction never makes. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Complexity IdealModel
set_option synthInstance.maxSize 1024

/-- A random function is a random function on the range of `ι`, and an independent one elsewhere. -/
theorem ex_unif_restrict {X X' Y : Type} [Finite X] [DecidableEq X] [Finite X'] [Finite Y] [Nonempty Y] (ι : X' → X)
    (ρ : X → X') (undo : ∀ x, ρ (ι x) = x) (φ : (X → Y) → (X' → Y) → ℝ) :
    (unif (X → Y)).ex (fun F => φ F fun x => F (ι x)) =
      (unif (X' → Y)).ex fun f => (unif (X → Y)).ex fun G => φ (fun x => if ι (ρ x) = x then f (ρ x) else G x) f := by
  let exchange (p : (X' → Y) × (X → Y)) := (fun x => p.2 (ι x), fun x => if ι (ρ x) = x then p.1 (ρ x) else p.2 x)
  have twice : exchange.Involutive := fun p =>
    Prod.ext (by simp [exchange, undo]) (funext fun x => by by_cases used : ι (ρ x) = x <;> simp [exchange, used])
  have same := ex_unif_equiv twice.toPerm fun p => φ p.2 fun x => p.2 (ι x)
  simp only [ex_unif_pair, Law.ex_const, Function.Involutive.coe_toPerm, exchange, undo, ite_true] at same
  exact same.symm

variable (κ ℓ : Polynomial ℕ)

/-- **An ideal cipher gives a random permutation:** fix the key. -/
theorem cipher_yields_permutation : (cipherModel κ).Yields permutationModel := by
  have hκ : PolyTime fun n => κ.eval n := by polytime
  have := permutationModel.plain_withCipher hκ
  have build := Evaluates.query (A := cipherModel κ) fun n (x : Bool × Word n × Word n) => (x.1, 0, x.2)
  have simulate := (Evaluates.query (A := permutationModel.withCipher fun n => κ.eval n)
    fun n (x : Bool × Word (κ.eval n) × Word n × Word n) => ((x.1, x.2.2), x)).map
    fun _ x y => if 0 = x.2.1 then y.1 else y.2
  refine ⟨_, build.computed (B := permutationModel),
    .of_stateless hκ (simulate.computed (B := cipherModel κ)) (.of_forall fun n φ => ?_)⟩
  simp only [idealCipher, randomPermutation, Law.ex_map]
  rw [← ex_unif_equiv (Equiv.funUnique Unit (Equiv.Perm (Word n × Word n)))]
  refine (ex_unif_restrict (fun _ : Unit => 0) (fun _ => ()) (fun _ => rfl) fun (E : _ → Equiv.Perm _) π =>
    φ (fun z => bothWays (E z.2.1) (z.1, z.2.2)) (bothWays (π ()))).trans ?_
  refine Law.ex_congr _ fun π => Law.ex_congr _ fun E => congrArg (φ · _) (funext fun z => ?_)
  by_cases fixed : 0 = z.2.1 <;> simp only [fixed, ite_true, ite_false] <;> rfl

/-! ## Round functions from one long oracle -/

section
variable {a b c : ℕ}

/-- Three words one after another, filled up with zeros. -/
def concatenate (ℓ : ℕ) (x : Word a × Word b × Word c) : Word ℓ :=
  fun j => orZero (Fin.append x.1 (Fin.append x.2.1 x.2.2)) j

def separate (a b c : ℕ) {ℓ : ℕ} (w : Word ℓ) : Word a × Word b × Word c :=
  (fun j => orZero w j, fun j => orZero w (a + j), fun j => orZero w (a + (b + j)))

theorem separate_concatenate {ℓ : ℕ} (long : a + b + c ≤ ℓ) (x : Word a × Word b × Word c) :
    separate a b c (concatenate ℓ x) = x := by
  have bit (j : Fin (a + (b + c))) : orZero (concatenate ℓ x) j = Fin.append x.1 (Fin.append x.2.1 x.2.2) j :=
    (orZero_of_lt _ (by omega)).trans (orZero_of_lt _ j.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext j
  · exact (bit (j.castAdd _)).trans (by simp)
  · exact (bit ((j.castAdd c).natAdd a)).trans (by simp)
  · exact (bit ((j.natAdd b).natAdd a)).trans (by simp)

end

/-- Write the name of the round, the key and the word one after another. -/
theorem oracle_yields_rounds (k : ℕ) (long : ∀ᶠ n in Filter.atTop, κ.eval n + n + k ≤ ℓ.eval n) :
    (oracleModel ℓ).Yields (roundsModel k κ) := by
  have build := Evaluates.query (A := oracleModel ℓ) fun n (x : Word k × Word (κ.eval n) × Word n) => concatenate _ x
  refine ⟨_, build.computed (B := roundsModel k κ), .of_oneQuery (fun n w => separate k (κ.eval n) n w)
    (fun n w asked own => if concatenate _ (separate k (κ.eval n) n w) = w then asked else own) ?_⟩
  exact long.mono fun n long => ex_unif_restrict _ _ (separate_concatenate (by omega))

end QuantumIdealCipher
