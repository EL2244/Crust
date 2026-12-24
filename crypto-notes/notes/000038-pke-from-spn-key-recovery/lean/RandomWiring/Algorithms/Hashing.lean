import RandomWiring.Algorithms.Parities
import RandomWiring.Algorithms.Solver

/-!
# Hashed ciphertexts are hints

Suppose that the fault is switched on and off by a uniform function `ψ`. For a right guess the ciphertexts are
fault-free. For a wrong guess each ciphertext is one of two strings, and `ψ` decides which, so a random parity of `n`
such ciphertexts is almost certainly a uniform bit. Each bit of each hint is such a parity, at `n` points of its own.
Unlike the paper, we use the same parity for all of them.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring.WithSolver
open Complexity Cryptography Matrix

variable {F X Q J : Type} [Words F] [Bits X] {μ l n : ℕ}

/-- The bits of all hints: the number of a list of hints, an index, a guess, and a place in the hint. -/
abbrev Slot (F J Q : Type) [Words F] (l : ℕ) : Type := J × Q × F × Fin (width F) × Fin l

/-- The plaintexts, or the ciphertexts, behind one list of hints. -/
abbrev Sample (F X Q : Type) [Words F] (l n : ℕ) : Type := Q → F → Fin (width F) → Fin l → Fin n → X

/-- The entries of the family `y` that list number `j` uses. -/
def sample (point : Slot F J Q l × Fin n → Str μ) (y : Q → F → Str μ → X) (j : J) : Sample F X Q l n :=
  fun q b i k t => y q b (point ((j, q, b, i, k), t))

/-- The hints that the parity `θ` makes of a sample of ciphertexts. -/
def pads (θ : Fin n → Idx X → F2) (y : Sample F X Q l n) : Q → F → Pad F l :=
  fun q b i k => ∑ t, θ t ⬝ᵥ bits (y q b i k t)

theorem size_pads [Fintype Q] {Y : Type} [Bits Y] (θ : Fin n → Idx X → F2) {y : Y → Sample F X Q l n} {T : ℕ}
    (small : ∀ q b i k t, HasCirc (fun z => y z q b i k t) T) :
    HasCirc (fun z => pads θ (y z)) (len (Q → F → Pad F l) * (n * (len X + T + 1))) := by
  refine (HasCirc.pi_const fun q => HasCirc.pi_const fun b => HasCirc.pi_const fun i => HasCirc.pi_const fun k =>
    HasCirc.sum Finset.univ fun t _ =>
      (hasCirc_const_dotProduct (θ t) IsProj.id.bits).comp (small q b i k t)).mono (le_of_eq ?_)
  simp only [len_fun, len_F2, Finset.card_univ, Fintype.card_fin, card_idx]
  ring

variable [AddCommGroup X] [LinearBits X]

/-- What the attacker sees: the fault adds `Γ` to the fault-free ciphertexts wherever it is switched on. -/
def seen (clean Γ : Q → F → Str μ → X) (ψ : Str μ → F2) : Q → F → Str μ → X :=
  fun q b p => clean q b p + if ψ p = 1 then Γ q b p else 0

variable (point : Slot F J Q l × Fin n → Str μ) (Γ : Q → F → Str μ → X)

/-- For each point of a slot, whether switching the fault on there flips the parity. -/
def flips (θ : Fin n → Idx X → F2) (s : Slot F J Q l) (t : Fin n) : F2 :=
  θ t ⬝ᵥ bits (Γ s.2.1 s.2.2.1 (point (s, t)))

theorem pads_seen (θ : Fin n → Idx X → F2) (clean : Q → F → Str μ → X) (ψ : Str μ → F2) (j q b i k) :
    pads θ (sample point (seen clean Γ ψ) j) q b i k = pads θ (sample point clean j) q b i k +
      flips point Γ θ (j, q, b, i, k) ⬝ᵥ fun t => ψ (point ((j, q, b, i, k), t)) := by
  have one (r : Idx X → F2) (y γ : X) (c : F2) :
      r ⬝ᵥ bits (y + if c = 1 then γ else 0) = r ⬝ᵥ bits y + r ⬝ᵥ bits γ * c := by
    rcases F2.eq_zero_or_one c with rfl | rfl
    · simp
    · rw [ite_eq_left rfl, mul_one, ← dotProduct_add]
      exact congrArg _ (map_add (bitsEquiv X) y γ)
  simp only [pads, sample, seen, one, Finset.sum_add_distrib]
  rfl

/-- A random parity rarely misses `n` faults that all show. -/
theorem pr_flips_eq_zero {s : Slot F J Q l} (shows : ∀ p, Γ s.2.1 s.2.2.1 p ≠ 0) :
    ((unif (Fin n → Idx X → F2)).pr fun θ => flips point Γ θ s = 0) = 1 / 2 ^ n :=
  (pr_parities_eq_zero fun t => (bitsEquiv X).map_ne_zero_iff.2 (shows (point (s, t)))).trans (by rw [Fintype.card_fin])

/-- If the parity notices the fault in every slot of a wrong guess, then for a uniform switch the hashed ciphertexts are
hints with uniform noise. -/
theorem exists_noise [Finite J] [Finite Q] (distinct : Function.Injective point) (clean : Q → F → Str μ → X) {V : Q → F}
    (right : ∀ q p, Γ q (V q) p = 0) {θ : Fin n → Idx X → F2}
    (wrong : ∀ s : Slot F J Q l, s.2.2.1 ≠ V s.2.1 → flips point Γ θ s ≠ 0) (pos : 0 < n) :
    ∃ noise : (Str μ → F2) → J → Q → F → Pad F l, law noise = unif _ ∧ ∀ ψ j,
      pads θ (sample point (seen clean Γ ψ) j) =
        wordHints V (fun q => pads θ (sample point clean j) q (V q)) (noise ψ j) := by
  -- The noise for the right guesses is not used, and any parity of the switch will do for it.
  let parity (s : Slot F J Q l) : Fin n → F2 := if s.2.2.1 = V s.2.1 then 1 else flips point Γ θ s
  have nonzero (s : Slot F J Q l) : parity s ≠ 0 := by
    by_cases guess : s.2.2.1 = V s.2.1
    · exact fun zero => by simpa [parity, guess] using congrFun zero ⟨0, pos⟩
    · simpa only [parity, ite_eq_right guess] using wrong s guess
  let arrange : (Slot F J Q l → F2) ≃ (J → Q → F → Pad F l) :=
    ⟨fun c j q b i k => c (j, q, b, i, k), fun c s => c s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
      fun _ => rfl, fun _ => rfl⟩
  have uniform := law_trans (law_trans (law_disjoint_parities distinct nonzero) (law_bijective arrange.bijective))
    (law_add_left fun j => pads θ (sample point clean j))
  refine ⟨_, uniform, fun ψ j => ?_⟩
  funext q b i k
  rw [pads_seen]
  by_cases guess : b = V q
  · have silent : flips point Γ θ (j, q, V q, i, k) = 0 :=
      funext fun t => by simp [flips, right, dotProduct, bits, bit_zero]
    simp [wordHints, guess, silent]
  · simp [wordHints, guess, arrange, parity]

end RandomWiring.WithSolver
