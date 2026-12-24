import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Classes.OracleClasses

/-! # If P = NP, then witnesses can be found -/

noncomputable section
namespace NashFromLpn
open Complexity

/-- Suppose that short witnesses always exist and are easy to check. An oracle for SAT finds the code of one, bit by bit, and if
P = NP then no oracle is needed. -/
theorem exists_witness_finder (collapse : P = NP) {α : Type} {e : α → Tree} {W : α → Type} [∀ a, Coded (W a)]
    {Good : ∀ a, W a → Prop} (recognized : Recognized e W) (short : Bounded e W) (check : PDec (ext e W) fun p => Good p.1 p.2)
    (total : ∀ a, ∃ w, Good a w) : ∃ find : ∀ a, W a, PTime e find ∧ ∀ a, Good a (find a) := by
  classical
  obtain ⟨b, hb, le⟩ := short
  obtain ⟨n, hn, le'⟩ := hb.exists_ptime
  obtain ⟨code, search, first⟩ := hardFor_NP_SAT.exists_first hn
    (q := fun a s => (ofPrefix (W a) s).map (fun w => decide (Good a w)) = some true) (PDec.pIn (by ptime))
  have sat : PDec enc (· ∈ SAT) :=
    ((mem_P_iff.1 (collapse ▸ SAT_mem_NP)).pdec.pull encode PTime.self.encode).congr fun _ => encode_injective.mem_set_image.symm
  have found (a : α) : ∃ w, ofPrefix (W a) (code a) = some w ∧ Good a w := by
    obtain ⟨w, good⟩ := total a
    have fits : (encode w).length ≤ n a := (codeLength_eq w).trans_le ((le a w).trans (le' a))
    simpa using ((first a).2 (encode w ++ List.replicate (n a - (encode w).length) false) (by simp; omega) (by simpa)).1
  choose find read good using found
  have efficient : PTime e code := search.ptime (.decide (sat.pull _ PTime.var))
  exact ⟨find, .of_some ((PTime.ofPrefix recognized efficient).congr fun a => (read a).symm), good⟩

end NashFromLpn
