import MerklePuzzles.Definitions.Construction
import MerklePuzzles.Models.Reading

/-! # The messages of Merkle's protocol are easy to write and to read -/

noncomputable section
namespace MerklePuzzles.Readable

variable [Scale] [Model] {J X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)]
  {m : ℕ → ℕ} {a b : ℝ}

instance [Param m] : Readable (fun N => Fin (m N)) 0 := by
  have same (N) (v : Fin (m N)) : binaryDigits ⟨v, Nat.lt_succ_of_lt v.2⟩ = wires v :=
    funext fun _ => (Vector.getElem_ofFn ..).symm
  refine ⟨KnownLength.infer (m := fun N => (m N).size), ?_, ?_⟩
  · exact (Local.binaryDigits (m := m) (v := fun N (v : Fin (m N)) => ⟨v, Nat.lt_succ_of_lt v.2⟩)
      (by locality)).of_eq same
  · refine (Local.ofBits (m := m) (Local.spelling (X := fun N => Fin (m N)))).recode
      fun N ⟨v⟩ => congrArg Words.single ?_
    rw [← same, ofBits_binaryDigits]

/-- A type that is written by way of another. -/
theorem through (h : Readable X a) (f : ∀ N, Y N → X N) (g : ∀ N, X N → Y N) (inverse : ∀ N y, g N (f N y) = y)
    (hf : Local f := by locality) (hg : Local g := by locality) :
    @Readable _ _ Y _ (fun N => ⟨_, fun y => Written.write (f N y)⟩) a :=
  let _ (N : ℕ) : Written (Y N) := ⟨_, fun y => Written.write (f N y)⟩
  have read : Local fun N (y : Spelled (Y N)) => f N y.val :=
    h.read.comp (f := fun N (y : Spelled (Y N)) => ⟨f N y.val⟩) (Local.id.recode fun _ _ => rfl)
  ⟨h.known, h.write.comp hf, (hg.comp read).of_eq fun N y => inverse N y.val⟩

instance [Param m] [∀ N, NeZero (m N)] : Readable (fun N => ZMod (m N)) 0 :=
  through (X := fun N => Fin (count (ZMod (m N)))) inferInstance (fun _ z => number z) (fun _ i => number.symm i)
    fun _ => number.symm_apply_apply

instance (priority := low) [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [Count J b] [Readable X a] :
    Readable (fun N => J N → X N) (b + a) :=
  through (X := fun N => Fin (count (J N)) → X N) inferInstance (fun _ table i => table (number.symm i))
    (fun _ array j => array (number j)) fun _ _ => by simp

end MerklePuzzles.Readable
