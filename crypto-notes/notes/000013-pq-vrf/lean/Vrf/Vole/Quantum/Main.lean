import Vrf.Vole.Quantum.Proof.Ciphered
import Vrf.Select.Main
/-! # Adaptive soundness against quantum queries, and a pinned value -/
namespace Vrf.Vole
theorem chained_holds : Chained := chained_of Select.digests Select.digestsShared
/-- Any public-coin proof with lucky sets. -/
theorem adaptive : Running ∧ Chained := ⟨running_holds, chained_holds⟩
/-- The same where an ideal primitive gives the leaves. -/
theorem adaptiveIdeal : RunningIdeal ∧ ChainedIdeal := ⟨runningIdeal, chainedIdeal_of Select.digests Select.digestsShared⟩
/-- The bounds for each ending. -/
theorem cipherEndLeaves : CipherEndLeaves := cipherEndLeaves_of adaptiveIdeal.2
theorem wholeEndQuantum : WholeEndQuantum ∧ WholeEndQuantumBits :=
  ⟨wholeEndQuantum_of chained_holds, wholeEndQuantumBits_of (wholeEndQuantum_of chained_holds)⟩
theorem leanEndQuantum : LeanEndQuantum ∧ LongEndQuantum ∧ LeanEndQuantumAt ∧ GrindsOnce :=
  ⟨leanEndQuantum_of chained_holds, longEndQuantum_of chained_holds, leanEndQuantumAt_of (leanEndQuantum_of chained_holds), grindsOnce⟩
theorem endGames : EndPlainQuantum ∧ EndToSystem ∧ EndPinnedBy := ⟨endPlainQuantum, endToSystem, endPinnedBy⟩
/-- The plain ending. -/
theorem cipherLeaves : CipherLeaves := fun S R z N NO Tops A κ B _ _ _ _ _ _ _ T e leaf sa co ε D key part b b' cut r n =>
  cipherEndLeaves S R z N NO Tops A κ B T e leaf sa co .plain ε D key part b b' cut r n trivial
theorem wholeQuantum : WholeQuantum ∧ WholeQuantumAt :=
  have H : WholeQuantum := fun F ε D => wholeEndQuantum.1 F .plain ε D trivial; ⟨H, wholeQuantumAt_of H⟩
theorem wholeQuantumBits : WholeQuantumBits := fun F b g D P hg gr =>
  have := wholeEndQuantum.2 F .plain b g D trivial P hg gr; ⟨this.1, this.2.1⟩
theorem leanQuantum : LeanQuantum ∧ LongQuantum ∧ LeanQuantumAt := ⟨fun F ε D x => leanEndQuantum.1 F .plain ε D x trivial,
  fun F ε D => leanEndQuantum.2.1 F .plain ε D trivial, fun F b D => leanEndQuantum.2.2.1 F .plain b D trivial⟩
theorem pinnedValue : Pinned ∧ ToSystem := ⟨pinned, toSystem⟩
theorem pinnedSound : PinnedBy := pinnedBy
theorem leanSystemAt : LeanSystemAt := fun F b P hg hh gr flat bo room y hy sh m G RG E a B q d h tab c => by
  have := (toSystem _ _ _ _ _ F.S F.R F.ops F.faker _ F.co.once F.t _ _ _ G RG E a B q d h (fixed_dooms (S := F.S) flat m _ bo) tab c).2 _
    ((leanQuantum.2.2 F b _ P hg hh gr y hy sh).2 room)
  rwa [flat.more] at this
end Vrf.Vole
