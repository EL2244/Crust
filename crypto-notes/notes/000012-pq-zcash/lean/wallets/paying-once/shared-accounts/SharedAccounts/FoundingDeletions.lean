import SharedAccounts.FoundingScenes
/-! Deletion runs on the toy node, in the kernel. -/
namespace LedgerRules.Safe.SetupScenes
set_option maxRecDepth 100000
/-- DELETIONS: (attack, check deleted). With every check on the attack is refused (0); without that one a payment is mined and lost to the honest pair (2). -/
def dels : List (Nat × Nat) := [(143, 143), (144, 144), (146, 146), (147, 147), (148, 148), (149, 149), (151, 151), (152, 152), (223, 223), (222, 223), (143, 221)]
theorem del_runs : out 0 0 = 1 ∧ dels.all (fun a => out 0 a.1 == 0 && out a.2 a.1 == 2) = true := by decide +kernel
/-- thieves' keys alone take the note (143, 151); one seed fills two places (145); never on the honest scene; 150 guards only the seed note's value; a junk wrap is refused by the reader -/
theorem del_more : (scene 143 143).any (·.take [1, 2] false) = true ∧ (scene 151 151).any (·.take [0, 1] false) = true ∧
    (scene 145 145).any (·.take [0, 1] true) = true ∧ out 0 145 = 0 ∧ (scene 0 0).all (fun s => !s.take [1, 2] false && !s.take [0, 1] true && s.take [0, 2] true) = true ∧
    out 0 150 = 0 ∧ out 150 150 = 1 ∧ out 0 1147 = 0 ∧ out 149 1147 = 0 := by decide +kernel
/-- a second founding on one label and name, or a member's false seal, is mined (four bodies) and strands nothing -/
theorem again : [7, 8].all (fun a => out 0 a == 1 && (scene 0 a).any fun s => (s.ch.flatMap (·.flatten)).length == 4 &&
    ((s.ch.flatMap (·.flatten)).filter fun b => (LedgerRules.ChainCircuits.opn o 2 xm (LedgerRules.ChainCircuits.findKey o 11) b.1.toHd).isSome).length == 2) = true := by decide +kernel
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.SetupScenes.del_runs
#print axioms LedgerRules.Safe.SetupScenes.del_more
#print axioms LedgerRules.Safe.SetupScenes.again
