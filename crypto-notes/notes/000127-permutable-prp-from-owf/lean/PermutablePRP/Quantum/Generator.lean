import PermutablePRP.Quantum.Generator.Doubling
import PermutablePRP.Quantum.Generator.Reduction
import PermutablePRP.Quantum.Tests
import Shared.Cryptography.OneWay.Stretch

/-!
# One-way functions give generators, also against quantum attackers

The paper cites this fact in Section 6. It holds because the reduction of Håstad, Impagliazzo, Levin and Luby uses its attacker
as a black box: it runs the attacker several times, independently and on classical inputs. The generator is that of the shared
library, whose proof is about Boolean circuits. The files in `Generator/` follow that proof for an arbitrary randomized test,
and only the present file is about quantum circuits.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Shared Shared.Quantum BlackBox

variable {gates : Set QGate} {advice : Advice}

namespace BlackBox
variable {Y : Type} [Bits Y] {D : Y → Law F2} {n m S t : ℕ} {f : Str n → Str m} {ε : ℝ}

/-- The size of a quantum circuit from `m` bits to `n` bits that consults a test of size `S` at most `t` times. -/
def quantumSize (n m S t : ℕ) : ℕ := t * (5 * S + 9 * t + 8 * m + 2) + 11 * t + 2 * n

/-- An algorithm that consults a quantum circuit is a quantum circuit. Each run has its own copy of the advice. -/
theorem Consults.hasQCirc (universal : Universal gates) {A : Law (Str m → Str n)} (h : Consults D A t) (short : len Y ≤ S)
    (small : HasQCirc gates advice D S) : HasQCirc gates advice (fun v => A.map (· v)) (quantumSize n m S t) := by
  obtain ⟨I, _, ask, combine, few, asks, combines, eq⟩ := h
  have run (i : I) : HasQCirc gates advice (fun v => D (ask i v)) (5 * S + 9 * t) :=
    (small.comp universal.contains (asks i)).mono (by omega)
  refine (((HasQCirc.pi universal.contains run).map universal.contains combines).congr eq).mono ?_
  have := Nat.mul_le_mul_right (5 * S + 9 * t + 8 * m + 2) few
  simp only [quantumSize, len_fun, len_F2, Fintype.card_fin, mul_one]
  omega

/-- So a function that is one-way for quantum circuits withstands such algorithms. -/
theorem withstands_of_oneWay (universal : Universal gates)
    (hard : QOneWayFamily gates advice (.pure ()) (fun _ => f) (quantumSize n m S t) ε) (short : len Y ≤ S)
    (small : HasQCirc gates advice D S) : Withstands f D t ε := fun A hA => (A.ex_comm _ _).trans_le <|
  hard _ ((hA.hasQCirc universal short small).restrict (Prod.snd (α := Unit)) Sum.inr Sum.inr_injective fun _ _ => rfl)

/-- The generator that gains one bit is as secure as the one-way function, up to a polynomial loss. -/
theorem reduces_generator (universal : Universal gates) {m : ℕ → ℕ} (hm : PolyBounded m) (f : ∀ n, Str n → Str (m n)) :
    Reduces (fun n => QOneWayFamily gates advice (.pure ()) fun _ => f n)
      fun n => LooksUniform (.quantum universal advice) (law (Hill.generator (f n))) := by
  refine .of_size_and_loss (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
    (fun n S => quantumSize n (m n) S (inverterSize n (m n) S)) (fun n => Hill.loss n (m n)) (.of_forall ?_)
    fun n S hn hS => ?_
  · rintro n S pos ε - enough hard Y _ _ short ⟨D, small, rfl⟩
    exact (withstands_of_oneWay universal hard short small).fools_generator pos enough
  · have hm := hm.comp hn
    have copies : PolyBounded fun i => Hill.copies (n i) := by unfold Hill.copies; fun_prop
    have height : PolyBounded fun i => Hill.height (n i) := by unfold Hill.height; fun_prop
    have inverter : PolyBounded fun i => inverterSize (n i) (m (n i)) (S i) := by
      simp only [inverterSize, glSize, Hill.accuracy, Hill.columns, Hill.yield]
      fun_prop
    simp only [quantumSize, Hill.loss, Hill.margin, Hill.accuracy, Hill.columns]
    fun_prop

end BlackBox

/-- **Håstad, Impagliazzo, Levin and Luby, against quantum circuits.** -/
theorem PostQuantumOneWayFunctionExists.exists_generator {L : Level} [L.IsStandard] (universal : Universal gates)
    (h : PostQuantumOneWayFunctionExists gates advice L) :
    ∃ G : ∀ n, Str n → Str n × Str n, Efficient G ∧ L fun n => (Tests.quantum universal advice).FooledBy (G n) := by
  obtain ⟨m, f, hf, oneWay⟩ := h
  have hm : PTime enc m := hf.length (x := fun _ _ => 0) (by ptime)
  have copies := Hill.ptime_copies
  have yield := Hill.ptime_yield
  have columns := Hill.ptime_columns
  exact exists_doubling (G := fun n => Hill.generator (f n)) (Hill.efficient_staircase hm hf columns copies yield)
    (Level.of_reduces oneWay (reduces_generator universal (polyBounded_of_pbound hm.pbound) f))
    (fun n => Hill.len_output n (m n)) (by ptime) (by ptime)

end PermutablePRP
