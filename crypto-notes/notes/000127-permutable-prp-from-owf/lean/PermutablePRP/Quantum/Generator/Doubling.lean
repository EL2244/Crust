import PermutablePRP.Quantum.Generator.Fooling
import PermutablePRP.Tests
import Shared.Cryptography.OneWay.Flatten
import Shared.Cryptography.Pseudorandom.Generators

/-! # A generator that gains one bit gives one that doubles its seed, against any class of tests -/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Filter

variable {C : Tests} {L : Level} [L.IsStandard]

section
variable {X : Type} [Bits X] [Finite X] [Nonempty X] {μ : Law X} {S T : ℕ} {ε δ : ℝ}

/-- `μ` looks uniform to every circuit of size `S` that is followed by a test of size `S`. -/
def LooksUniform (C : Tests) (μ : Law X) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (Y : Type) [Bits Y] (D : Y → ℝ), len Y ≤ S → C.Has D S → Fools D S ε μ (unif X)

theorem LooksUniform.mono (h : LooksUniform C μ S ε) (hS : T ≤ S) (hε : ε ≤ δ) : LooksUniform C μ T δ :=
  fun Y _ D short small => (h Y D (short.trans hS) (C.mono small hS)).mono hS hε

end

/-- The generator is run at a smaller security parameter, so that its state fits into `n` bits, and iterated `2 n` times. -/
theorem exists_doubling_of_step {a : ℕ → ℕ} {step : ∀ n, Str (a n) → Str (a n) × F2} (ha : PTime enc a) (eff : Efficient step)
    (secure : L fun n => LooksUniform C (law (step n))) :
    ∃ G : ∀ n, Str n → Str n × Str n, Efficient G ∧ L fun n => C.FooledBy (G n) := by
  obtain ⟨c, hc, circ⟩ := eff.polySize.exists_ptime
  obtain ⟨k, d, hk, fits⟩ := exists_smaller_parameter ha.pbound
  obtain ⟨m, join, -, hm, -, split, wires⟩ := exists_flattening (fun n => Str n × Str n) (by ptime)
  let state (n : ℕ) (x : Str n) : Str (a (k n)) := fun p => if h : p.val < n then x ⟨p, h⟩ else 0
  refine ⟨fun n x => (join n).symm (stream (step (k n)) (m n) (state n x)), ?_, ?_⟩
  · have length : PTime enc fun n => a (k n) := ha.pull k hk
    have time : PTime (ext enc fun n => Str (a (k n))) fun p => step (k p.1) p.2 := eff.call hk.weaken PTime.var
    refine efficient_iff.2 (split.call PTime.self.weaken ?_)
    unfold stream
    simp only [state]
    ptime
  have size : PTime enc fun n => c (k n) := hc.pull k hk
  refine Level.of_reduces (Level.comp secure (by monotonic) (fits.mono fun _ h => h.2)) <|
    .of_polynomial_loss (fun n S => S + 2 * n + m n * c (k n)) (fun n _ => m n)
      (fits.mono fun n fits S ε _ h D small => ?_) (by ptime)
  have uniform : law (state n) = unif _ :=
    (congrArg law (funext fun _ => funext fun p => dite_eq_left _)).trans (law_restrict (Fin.castLE_injective fits.1))
  have long := (h _ D (by simp; omega) (C.mono small (by omega))).stream (s' := 0) (m := m n) (circ _) (by omega)
  rw [law_comp uniform fun z => (join n).symm (stream (step (k n)) (m n) z)]
  exact long.rearrange (wires n).2 (join n).symm.bijective _ IsProj.id.hasCirc

variable {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, AddCommGroup (X n)]
  [∀ n, LinearBits (X n)] [∀ n, Finite (X n)] [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
  [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)]

/-- The same for a generator between any spaces of bit strings. -/
theorem exists_doubling {G : ∀ n, X n → Y n} (eff : Efficient G) (secure : L fun n => LooksUniform C (law (G n)))
    (longer : ∀ n, len (Y n) = len (X n) + 1) (hX : PSpace enc X) (hY : PSpace enc Y) :
    ∃ G : ∀ n, Str n → Str n × Str n, Efficient G ∧ L fun n => C.FooledBy (G n) := by
  obtain ⟨a, φ, ha, length, -, read, -⟩ := exists_flattening X hX
  obtain ⟨b, ψ, hb, -, write, -, wires⟩ := exists_flattening Y hY
  obtain rfl : b = fun n => a n + 1 := funext fun n => by rw [ha, hb, longer]
  let split (n : ℕ) (y : Str (a n + 1)) : Str (a n) × F2 := (fun p => y p.succ, y ⟨0, Nat.succ_pos _⟩)
  have splits : Efficient split := by simp only [split]; efficient
  refine exists_doubling_of_step (step := fun n z => split n (ψ n (G n ((φ n).symm z)))) length
    (efficient_iff.2 <| splits.call PTime.self.weaken <| write.call PTime.self.weaken <|
      eff.call PTime.self.weaken (efficient_iff.1 read))
    (Level.imp secure (by monotonic) (.of_forall fun n S ε h Z _ D short small => ?_))
  rw [law_equiv (φ n).symm fun x => split n (ψ n (G n x))]
  exact ((h Z D short small).rearrange (wires n).1 (ψ n).bijective).rearrange (g := split n) (by unfold split; fun_prop)
    ((Fin.consEquiv fun _ => F2).symm.trans (Equiv.prodComm _ _)).bijective

end PermutablePRP.BlackBox
