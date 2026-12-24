import StatelessSigner.QuantumForgeryBound
import StatelessSigner.CorruptedDerivedSeeds
import StatelessSigner.ParameterSet
/-! The sets with compressing chains: 30 trees, steps of s bytes. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 600
namespace HashSigs.Steps
open ConcreteParams Cover QuantumForgery RandomFunctionGame
def parts (o : By 40) : By 8 × By 30 := (fun i => o ⟨i, by omega⟩, fun i => o ⟨8 + i, by omega⟩)
noncomputable def par : Par Word (By 40) (By 40) (By 16) :=
  { ConcreteParams.par with
    k := 30
    tr := id
    dig := fun o i => o ⟨i, by omega⟩
    idx := fun D => finFunctionFinEquiv (parts D).1
    lf := fun D i => if h : i < 30 then (parts D).2 ⟨i, h⟩ else 0
    idx_lt := fun D => (finFunctionFinEquiv (parts D).1).2.trans_le (by decide +kernel)
    lf_lt := fun D i => by split_ifs; exact Fin.is_lt _; exact Nat.two_pow_pos _ }
/-- Keep n bytes, pad with zeros. -/
def mask (n : ℕ) (x : By 40) : By 40 := fun i => if i.1 < n then x i else 0
end HashSigs.Steps
