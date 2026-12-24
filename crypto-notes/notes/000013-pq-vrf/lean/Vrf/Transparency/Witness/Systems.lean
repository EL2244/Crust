import Vrf.Transparency.Main.AesSystem
/-! Witnesses for the directories' systems: the premises hold together, and each shape has true statements that are served. -/
noncomputable section
namespace Vrf.Transparency.Witness
open Vrf.Vole Vrf.Math Nets Alternating
/-- The constraints fit ref.py's two parameter sets. -/
theorem fits (c t : ℕ) (long : Bool) {X : Type} (P : Block.Padding X Block) :
    (asconKeys (padded 8 9 106 c t).G.K Unit long).Exact ((padded 8 9 106 c t).dm + 1) ∧
    (Aes.keys (padded 14 10 109 c t).G.K Unit P).Exact ((padded 14 10 109 c t).dm + 1) :=
  ⟨(asconExact _ _ _).1, Aes.exact _ _ _ P⟩
/-- For any two keys and any inputs, each job of the Ascon directory has a true statement that is not refused. -/
theorem served (c t ν D : ℕ) (long : Bool) (o) (k k' : KeyBit long → ZMod 2) (u : ℕ → F320) (i) :
    let j := (asconRotation (padded 8 9 106 c t).G.K Unit long).jobs (ν := ν) o D i
    ∃ s : (j.live _).St, (labelling (E (long := long))).rel (j.claim s.1) (k, if i.isSome then k else k') := by
  obtain ⟨h, e⟩ := (asconExact (padded 8 9 106 c t).G.K Unit long).2
  let p (b : Bool) (k : KeyBit long → ZMod 2) : Pub Unit F320 := ⟨b, (), E k (h + 1), h + 1, 1, 0⟩
  have live : ∀ b k k', (asconKeys (padded 8 9 106 c t).G.K Unit long).fill (p b k) k' ≠ 0 := fun b k k' z => by
    simpa [p] using e _ _ z
  rcases i with _ | n
  · refine ⟨⟨⟨((p false k, p true k'), fun i => (label E ⟨false, k, 1, 0⟩ (u i), label E ⟨true, k', 1, 0⟩ (u i))), 0, rfl, rfl⟩,
      fun b => by cases b <;> exact live _ _⟩, rfl, rfl, ⟨0, rfl, rfl⟩, List.forall_mem_ofFn_iff.2 fun i => ⟨u i, rfl, rfl⟩⟩
  · exact ⟨⟨(p false k, fun i => (u i, label E ⟨false, k, 1, 0⟩ (u i))), fun _ => live _ _⟩, rfl, rfl,
      List.forall_mem_ofFn_iff.2 fun _ => rfl⟩
/-- At shards of `2^18` rows, `2^64` queries and `2^30` checks, the error of extraction for one shape is below `2^-62`. -/
theorem figure (c t : ℕ) : extErr (padded 8 9 106 c t) (25 * 18 + 608) (2 ^ 64) 0 (2 ^ 30) ≤ 1 / 2 ^ 62 := by
  simp only [extErr, (paddedSized c t).2.2]; norm_num
end Vrf.Transparency.Witness
