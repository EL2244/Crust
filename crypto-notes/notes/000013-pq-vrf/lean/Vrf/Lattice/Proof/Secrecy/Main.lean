import Vrf.Lattice.Proof.Secrecy.Rows
import Vrf.Lattice.Proof.Secrecy.Coins
import Vrf.Lattice.Proof.Secrecy.Fresh
import Vrf.Lattice.Proof.Secrecy.Aborted
import Vrf.Lattice.Proof.Secrecy.Tries
import Vrf.Lattice.Proof.Secrecy.Simulated
import Vrf.Lattice.Proof.Secrecy.Keys
import Vrf.Lattice.Proof.Secrecy.Enter
import Vrf.Lattice.Proof.Secrecy.Outputs
import Vrf.Lattice.Proof.Unpred.Main
/-! # Theorem 4 -/
namespace Vrf.Lattice.Secrecy
theorem hops : Hops := ⟨coins, fresh, aborted, tries_le, simulated, keys, enter, mixed, leave, outputs⟩
theorem reached_of (rates : Rates) : Moduli fun S _ root last => Reached S root last := rows hops Unpred.Main.lemma7 rates
theorem wide_of (rates : Rates) : WideModuli fun S _ root last => ReachedWith S (Common.gauss 3.2) root last :=
  wideRows hops Unpred.Main.lemma7 rates
end Vrf.Lattice.Secrecy
