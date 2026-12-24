import Foundations.Bridge.PolySize
import Foundations.Math.Loss
import Foundations.Notions.Kdm
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Machine.Circuit
import Foundations.Prob.Stream
import Foundations.Machines
import Foundations.Extra

/-! # Stretching a generator in polynomial time

Lemma 12.27 with running times. A polynomial-time generator with one bit of stretch is iterated once for each output
bit. -/

open scoped Classical

noncomputable section

namespace Pke.Generator

open Filter Unif Notions Crypto
open scoped Crypto.PolyBd

section Stream
variable {α : Type} {e : α → Unif.Tree} {K Y : α → Type} [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))]
  [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)] [∀ a, Finite (K a)] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (Idx (Y a))] [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] [∀ a, Finite (Y a)]
  (hK : PSpace e K) (hY : PSpace e Y) {step : ∀ a, K a → K a × F2} (time : PTime (ext e K) fun p => step p.1 p.2)
include hK hY time

/-- A polynomial-time generator with one bit of stretch gives one with values in any space of strings of polynomial
length. The losses in size and in advantage are bounded by a polynomial T. -/
theorem exists_stretched_generator : ∃ pad : ∀ a, K a → Y a, (PTime (ext e K) fun p => pad p.1 p.2) ∧ ∃ T, PBound e T ∧
    ∀ a s ε, Pseudorandom (s + T a) ε (step a) → Pseudorandom s (T a * ε) (pad a) := by
  obtain ⟨T, hT, circ⟩ := time.hasCirc hK (hK.prod (.const F2))
  obtain ⟨L, φ, hL, hφ⟩ := hY.exists_rename
  refine ⟨fun a k => (φ a).symm (stream (step a) (L a) k), hφ.symm.ptime ?_, fun a => L a * (T a + 1),
    hL.pbound.mul (hT.add (.const 1)), fun a s ε secure => ?_⟩
  · have bounded := hK.bounded
    unfold stream
    ptime
  · refine ((secure.stream (circ a) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (T a).le_succ) s)).map_proj
      (hφ.isRenaming _).proj_symm (law_bijective (φ _).symm.bijective)).mono le_rfl
      (mul_le_mul_of_nonneg_right ?_ secure.nonneg)
    exact_mod_cast Nat.le_mul_of_pos_right _ (T a).succ_pos

end Stream

end Pke.Generator
