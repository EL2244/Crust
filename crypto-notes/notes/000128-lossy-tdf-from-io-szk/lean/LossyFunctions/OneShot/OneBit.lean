import LossyFunctions.OneShot.Statements
import LossyFunctions.OneShot.Scheme
import LossyFunctions.OneShot.Signer
import LossyFunctions.Cycle.Compile
import Shared.Cryptography.ZeroKnowledge.Completeness

/-!
# The scheme for one bit

The reference string of `Scheme` and the quantum circuits of `Signer` are put together.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Filter Function

variable {M : QuantumModel} {O : PerfectObfuscator} {P : PermutableFamily} {G : ∀ k, Str k → Str k × Str k}

@[ptime] theorem ptime_nameLength {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) :
    PTime e fun a => nameLength (n a) := by
  unfold nameLength clawLength
  ptime

theorem efficient_schemeTable (P : PermutableFamily) (hG : Efficient G) :
    Efficient fun p : ℕ × ℕ × ℕ => uncurry (schemeTable P G p.1 p.2.1) := by
  unfold schemeTable reference programs table Orthogonal pointOf Coset.value Coset.syndrome pad unpad readCoset Fin.tail
  efficient [ptime_ggm hG, called (show PTime enc clawLength by unfold clawLength; ptime)]

/-- If the program is compiled and its obfuscation is unforgeable, then it is the reference string of a one-shot
signature. -/
theorem exists_scheme (S : Sizes) {C : ∀ n, Keys (S.k n) → Gates _ _ (S.size n)} (hC : Efficient C)
    (computes : ∀ n key, (C n key).run = widen (S.size n) (schemeTable P G n (S.k n) key))
    (fits : ∀ n, nameLength n + (n + (n + 1)) + (n + (n + 1) + 1) ≤ S.size n)
    (secure : Polynomially fun n T ε => ∀ A : Forger O n _, M.Runs A T → forges (C n) A ≤ ε) :
    ∃ E : ℕ → OneShotScheme 1, IsOneShotSignature E M := by
  have hk := S.k_polyTime.ptime
  have hsize := S.size_polyTime.ptime
  refine exists_of_reference (N := fun n => nameLength n) (by ptime)
    (fun n => (unif _).bind fun key => (O.scheme (S.size n)).obf (C n key)) (fun n => O.run (S.size n) _ _)
    (by efficient [O.efficient.obf.call, hC.call]) (by unfold PerfectObfuscator.run; efficient [O.efficient.eval.call₂])
    (fun n r mem => ?_) (by simpa only [Law.ex_bind, forges] using secure)
  obtain ⟨key, -, drawn⟩ := Law.mem_support_bind.1 mem
  rw [O.run_of_mem_support (computes n key) ((Nat.le_add_right _ _).trans (fits n)) (fits n) drawn]
  exact wellFormed_reference _ _ _

/-- **One-shot signatures for one bit,** from an obfuscator, a permutable family, a generator and a hard problem. -/
theorem exists_one_bit (hO : O.SecureAgainst M) (hP : P.SecureAgainst M) (generator : M.GeneratorExists)
    (hard : M.SZKHard) : ∃ E : ℕ → OneShotScheme 1, IsOneShotSignature E M := by
  obtain ⟨⟨G, fast, hG⟩, B, inSZK, hard⟩ := And.intro generator hard
  -- The sizes are large enough for the program to compile, to fit and to be secure.
  have compiles := Sizes.eventually_compile (K := Keys) (fun n k _ => schemeTable P G n k)
    (efficient_schemeTable P fast) (by ptime) (by ptime) (by ptime)
  have fits := Sizes.eventually_le (f := fun p => nameLength p.1 + (p.1 + (p.1 + 1)) + (p.1 + (p.1 + 1) + 1))
    (PTime.pbound (by ptime))
  obtain ⟨d, compiles, fits, secure⟩ :=
    (compiles.and (fits.and (eventually_unforgeable hO hP fast hG inSZK.polarizable hard))).exists
  obtain ⟨S, exceeds⟩ := Sizes.exists_exceed d
  obtain ⟨C, hC, computes⟩ := compiles S exceeds (fun _ => 0) (by ptime) Nat.zero_le
  exact exists_scheme S hC computes (fun n => fits S exceeds n 0 n.zero_le) fun c =>
    (secure S exceeds c).mono fun n h A => h (C n) A (computes n)

end LossyFunctions.OneShot
