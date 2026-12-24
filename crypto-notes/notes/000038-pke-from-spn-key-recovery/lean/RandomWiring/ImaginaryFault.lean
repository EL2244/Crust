import RandomWiring.ImaginaryFault.Candidates
import RandomWiring.ImaginaryFault.Guessing

/-!
# The imaginary fault

This is the idea of the paper (Section 2). Suppose that an attacker could find the key by tampering with the round
constants. Random constants with a fault added are just as random, so the attacker can pick its fault, *declare* the
real constants minus the fault to be the intended ones, and proceed as if it had tampered. Hence the key is not hard to
recover.
-/

noncomputable section
namespace RandomWiring
open Complexity

variable {F : Type} [Words F] {a h : ℕ}

theorem len_state : len (State F a h) = blockLength F a h := by simp [blockLength]

/-! ## Rereading the constants -/

/-- The fault `Δ κ`, designed for the round keys `κ`, changes only the given levels and does not depend on them. -/
structure Rereadable (levels : Finset ℕ) (Δ : RoundKeys F a h → RoundKeys F a h) : Prop where
  eq_zero : ∀ κ ℓ, ℓ ∉ levels → Δ κ ℓ = 0
  blind : DependsOn Δ {ℓ | ℓ ∉ levels}

namespace Rereadable
variable {levels T : Finset ℕ} {Δ Δ' : RoundKeys F a h → RoundKeys F a h}

theorem add (first : Rereadable levels Δ) (second : Rereadable levels Δ') : Rereadable levels fun κ => Δ κ + Δ' κ where
  eq_zero κ ℓ outside := by rw [Pi.add_apply, first.eq_zero κ ℓ outside, second.eq_zero κ ℓ outside, add_zero]
  blind _ _ same := congrArg₂ (· + ·) (first.blind same) (second.blind same)

/-- Random constants with such a fault added have the same distribution as before, whatever the rest `κ` of the round
keys is. -/
theorem map_randomOn (rereadable : Rereadable levels Δ) (random : levels ⊆ T) (fixed κ : RoundKeys F a h) :
    ((randomOn T fixed).map fun c => c + Δ (κ + c)) = randomOn T fixed := by
  let constants (u : T → State F a h) : RoundKeys F a h := Function.updateFinset fixed T u
  let tamper (u : T → State F a h) : T → State F a h := fun ℓ => u ℓ + Δ (κ + constants u) ℓ
  have tampered (u) : constants (tamper u) = constants u + Δ (κ + constants u) := by
    funext ℓ
    by_cases mem : ℓ ∈ T
    · simp [constants, Function.updateFinset, tamper, mem]
    · simp [constants, Function.updateFinset, mem, rereadable.eq_zero _ ℓ fun inside => mem (random inside)]
  have undone : Function.Involutive tamper := fun u => by
    have same_fault : Δ (κ + constants (tamper u)) = Δ (κ + constants u) :=
      rereadable.blind fun ℓ outside => by
        simp only [tampered, Pi.add_apply, rereadable.eq_zero _ ℓ outside, add_zero]
    funext ℓ
    exact (congrArg (fun Δ : RoundKeys F a h => tamper u ℓ + Δ ℓ) same_fault).trans
      (LinearBits.add_add_cancel_right _ _)
  exact (law_map constants _).trans
    ((law_congr tampered).symm.trans (law_comp (law_bijective undone.bijective) constants))

end Rereadable

/-! ## From a fault attack to an attack -/

variable (N : Network F a h) (r : ℕ) (f : ℕ → State F a h → State F a h)

/-- The round keys for the key `k` and the constants `c`. -/
def roundKeys (c : RoundKeys F a h) (k : State F a h) : RoundKeys F a h := (f · k) + c

theorem cipher_add (c Δ : RoundKeys F a h) (k : State F a h) :
    N.cipher r f (c + Δ) k = N.encrypt (roundKeys f c k + Δ) r :=
  congrArg (N.encrypt · r) (add_assoc (f · k) c Δ).symm

/-- The key schedule begins with the key, and a circuit of size `Z ≥ n ^ 2` encrypts. -/
structure Network.Evaluable (Z : ℕ) : Prop where
  first : f 0 = id
  size : ∀ c, HasCirc (fun p : State F a h × State F a h => N.cipher r f c p.1 p.2) Z
  n_pos : 0 < blockLength F a h
  n_le : blockLength F a h ^ 2 ≤ Z

/-- An attack of size `Z` that tampers with the round constants at the given levels. Its fault and its circuit may be
designed for the round keys `κ`, as long as the design can be guessed. The circuit knows the intended constants `c`,
sees only the faulty cipher, and finds the key except with probability `δ`. -/
structure FaultAttack (levels : Finset ℕ) (Z : ℕ) (δ : ℝ) where
  Coins : Type
  coins : Law Coins
  fault : (κ : RoundKeys F a h) → Coins → RoundKeys F a h
  circuit : (κ : RoundKeys F a h) → Coins → (c : RoundKeys F a h) → (State F a h → State F a h) → State F a h
  guessable : Guessable Z fun κ => (fault κ, circuit κ)
  rereadable : ∀ ω, Rereadable levels (fault · ω)
  size : ∀ κ ω c, HasCirc (circuit κ ω c) Z
  succeeds : ∀ c k, let κ := roundKeys f c k
    (coins.pr fun ω => circuit κ ω c (N.encrypt (κ + fault κ ω) r) ≠ k) ≤ δ

variable {N r f}

/-- **A fault attack needs no fault.** If the constants that it would tamper with are random, then for all but a
fraction `δ / ε` of them, some circuit recovers all but a fraction `ε` of the keys from the honest cipher. -/
theorem FaultAttack.rarely_hard {levels T : Finset ℕ} {Z₀ Z : ℕ} {δ ε : ℝ} (A : FaultAttack N r f levels Z δ)
    (cipher : N.Evaluable r f Z₀) (le : Z₀ ≤ Z) (random : levels ⊆ T) (fixed : RoundKeys F a h)
    (keys : Law (State F a h)) (ε_pos : 0 < ε) :
    ((randomOn T fixed).pr fun c => KeyRecoveryHard (N.cipher r f c) keys (11 * Z ^ 3) (1 - ε)) ≤ δ / ε := by
  obtain ⟨guesses, few, right⟩ := A.guessable
  -- For each guess, undo the fault on paper and run the circuit. This gives a list of candidates for the key.
  let Missed (c ω k) : Prop := ¬∃ κ ∈ guesses, A.circuit κ ω (c + A.fault κ ω) (N.cipher r f c k) = k
  -- The real constants may as well be faulty ones. Then the candidate for the right guess comes from a real fault
  -- attack.
  have rarely_missed (k) : (A.coins.ex fun ω => (randomOn T fixed).pr (Missed · ω k)) ≤ δ := by
    have reread (ω) : (randomOn T fixed).pr (Missed · ω k) =
        (randomOn T fixed).pr fun c => Missed (c + A.fault (roundKeys f c k) ω) ω k :=
      (congrArg (·.pr (Missed · ω k)) ((A.rereadable ω).map_randomOn random fixed (f · k))).symm
    rw [Law.ex_congr _ reread]
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun c => le_trans (Law.pr_mono _ ?_) (A.succeeds c k))
    intro ω missed found
    obtain ⟨κ, mem, same⟩ := right (roundKeys f c k)
    obtain ⟨same_fault, same_circuit⟩ := Prod.mk.inj same
    have undone (Δ : RoundKeys F a h) : c + Δ + Δ = c := funext fun ℓ => LinearBits.add_add_cancel_right (c ℓ) (Δ ℓ)
    exact missed ⟨κ, mem, by rwa [same_fault, same_circuit, undone, cipher_add]⟩
  -- If key recovery is hard, then the list often misses the key, since a circuit can pick the key from the list.
  have often_missed (c) (hard : KeyRecoveryHard (N.cipher r f c) keys (11 * Z ^ 3) (1 - ε)) (ω) :
      ε ≤ keys.pr (Missed c ω) := by
    obtain ⟨B, size, finds⟩ := exists_selector (N.cipher r f c) (Z := Z) (by rw [len_state]; exact cipher.n_pos)
      (by rw [len_state]; exact cipher.n_le.trans le)
      (fun x => ((cipher.size c).comp_proj (f := fun k => (k, x)) (by fun_prop)).mono le) guesses
      (fun κ => A.circuit κ ω (c + A.fault κ ω)) fun κ => A.size κ ω _
    have := (Law.pr_mono keys finds).trans (hard B (size.mono ((Nat.mul_le_mul_right _ few).trans_eq (by ring))))
    rw [Law.pr_not]
    linarith
  have mean : ((randomOn T fixed).ex fun c => A.coins.ex fun ω => keys.pr (Missed c ω)) ≤ δ := by
    rw [Law.ex_comm]
    refine le_of_eq_of_le ?_ (Law.ex_le_const keys rarely_missed)
    exact (Law.ex_congr _ fun ω => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)
  calc _ ≤ (randomOn T fixed).pr fun c => ε ≤ A.coins.ex fun ω => keys.pr (Missed c ω) :=
        Law.pr_mono _ fun c hard => Law.const_le_ex _ (often_missed c hard)
    _ ≤ _ := Law.pr_ge_le _ (fun c => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) ε_pos
    _ ≤ δ / ε := by gcongr

end RandomWiring
