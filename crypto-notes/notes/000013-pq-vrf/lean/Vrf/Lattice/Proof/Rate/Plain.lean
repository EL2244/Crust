import Vrf.Lattice.Proof.Rate.Plain.C1
import Vrf.Lattice.Proof.Rate.Plain.M1
import Vrf.Lattice.Proof.Rate.Plain.C3
import Vrf.Lattice.Proof.Rate.Plain.M3
import Vrf.Lattice.Proof.Rate.Plain.C5
import Vrf.Lattice.Proof.Rate.Plain.M5
/-! # The numbers of c and z -/
namespace Vrf.Lattice.Rate
theorem plainSets : PlainSets :=
  ⟨⟨meets_c1, meets_z1, mean_c1, mean_z1, ⟨_, var_c1⟩, ⟨_, var_z1⟩, tail_c1⟩,
    ⟨meets_c3, meets_z3, mean_c3, mean_z3, ⟨_, var_c3⟩, ⟨_, var_z3⟩, tail_c3⟩,
    ⟨meets_c5, meets_z5, mean_c5, mean_z5, ⟨_, var_c5⟩, ⟨_, var_z5⟩, tail_c5⟩⟩
/-- The set of section 9 has the laws of category 1. -/
theorem plain_tight : Plain tight 0.9196 0.9995 3.3685 0.986 7.3 1.022 78 0.0046 :=
  ⟨meets_c1, meets_z1, mean_c1, mean_z1, ⟨_, var_c1⟩, ⟨_, var_z1⟩, tail_c1⟩
end Vrf.Lattice.Rate
