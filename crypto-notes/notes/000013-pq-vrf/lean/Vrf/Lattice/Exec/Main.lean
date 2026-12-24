import Vrf.Lattice.Exec.Proof.Prove
import Vrf.Lattice.Exec.Proof.Rule
import Vrf.Lattice.Exec.Proof.Shake
import Vrf.Lattice.Exec.Witness.Answers
import Vrf.Lattice.Proof.Tables
/-! # The executable forms compute the model -/
namespace Vrf.Lattice.Exec
theorem keygen_computes : Keygen := keygen
theorem evaluate_computes : Evaluate := evaluate_eq
theorem verify_computes : Verify := verify_eq
theorem prove_computes : Prove := prove_eq
theorem rule_is_precise : RulePrecise := rule_precise
theorem shake_is_served : ShakeServes := shake_serves
theorem runs {P H shake T} (hs : Serves P H fun x i => shake x i) (hT : T.Ok P) (hc : 0 < P.coin) : Runs P H shake T :=
  ⟨rule_precise P hc, hT.1 ▸ verify_eq P _ _ hs, fun seed k h => let ⟨k', e, hk⟩ := keygen P _ _ hs seed k h
    ⟨k', e, hk.2.2.2.2.symm, evaluate_eq P _ _ hs k k' hk, prove_eq P _ _ hs T hT k k' hk _⟩⟩
theorem tables_are_listed : Listed := lists
theorem replay : Replay := let ⟨a, b, c, d⟩ := lists; ⟨runs (shake_serves _).1.1 a (by decide), runs (shake_serves _).2.1 b (by decide),
  runs (shake_serves _).2.1 c (by decide), runs (shake_serves _).1.1 d (by decide)⟩
theorem all_return : Returns := returns
theorem streams_last : Lasting := lasting
theorem premises_hold : Answers := answers
end Vrf.Lattice.Exec
