import Vrf.Transparency.Main.AesSystem
/-! # Each job of the anchored and of the AES directory has a true statement that is not refused -/
noncomputable section
namespace Vrf.Transparency.Witness
open Vrf.Vole Vrf.Math Nets Alternating
theorem served_anchored (c t ν ν' D : ℕ) (long : Bool) (o o') (k k' : KeyBit long → ZMod 2) (i) :
    let j := anchoredJobs (padded 8 9 106 c t).G.K Unit long (ν := ν) (ν' := ν') o o' D i
    ∃ s : (j.live _).St, (cipher long).rel (j.claim s.1) (k, if i = .inr true then k' else k) := by
  obtain ⟨h, e⟩ := (asconExact (padded 8 9 106 c t).G.K Unit long).2
  let p (k : KeyBit long → ZMod 2) : Pub Unit F320 := ⟨false, (), E k (h + 1), h + 1, 1, 0⟩
  have live : ∀ k k', (asconKeys (padded 8 9 106 c t).G.K Unit long).fill (p k) k' ≠ 0 := fun k k' z => by
    simpa [p] using e _ _ z
  let C := cipher long
  rcases i with n | _ | _
  · exact ⟨⟨(p k, fun _ => (0, label E ⟨false, k, 1, 0⟩ 0)), fun _ => live _⟩, rfl, rfl, List.forall_mem_ofFn_iff.2 fun _ => rfl⟩
  · exact ⟨⟨(p k, fun _ => ⟨C.E k ((p k).α * (0 + C.E (C.r k 0) 0) + (p k).β), C.E (C.r k 0) 0, 0, 0, 0, 0⟩), fun _ => live _⟩, rfl, rfl,
      List.forall_mem_ofFn_iff.2 fun _ => by unfold Anchored.Cipher.anchorOk; exact ⟨by simp only [C], by simp only [C]⟩⟩
  · let a (s : Fin 160 → ZMod 2) : Anchored.CarryRow F320 (Fin 160 → ZMod 2) := ⟨0, C.E (C.r k 0) 0, 0, 0, 0, 0, 0, 1, s, true, true, true⟩
    exact ⟨⟨((p k, p k'), 0, fun _ => a (C.G 0 (C.given k (a 0)) + C.G 0 (C.taken k (a 0)) + C.short (C.E k' 0 + C.E k' 1))),
      fun b => by cases b <;> exact live _⟩, rfl, rfl, List.forall_mem_ofFn_iff.2 fun _ => ⟨rfl, rfl⟩⟩
theorem served_aes (c t ν D : ℕ) {X : Type} (P : Block.Padding X Block) (o) (k k' : BitVec 128) (u : ℕ → Block) (i) :
    let j := (aesRotate (padded 14 10 109 c t).G.K Unit P).jobs (ν := ν) o D i
    ∃ s : (j.live _).St, (Block.labelling aesPerm P).rel (j.claim s.1) (k, if i.isSome then k else k') := by
  let p (k : BitVec 128) : Block.Pub Unit Block := ⟨(), aesPerm k (P.r₀ + 0), aesPerm k (P.r₁ + 0), 0⟩
  rcases i with _ | n
  · exact ⟨⟨⟨((p k, p k'), fun i => (blockLabel aesPerm ⟨k, 0⟩ (u i), blockLabel aesPerm ⟨k', 0⟩ (u i))), 0, trivial, trivial⟩,
      fun _ => Aes.live _ _ _ P _⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨0, trivial, trivial⟩, List.forall_mem_ofFn_iff.2 fun i => ⟨u i, rfl, rfl⟩⟩
  · exact ⟨⟨(p k, fun i => (u i, blockLabel aesPerm ⟨k, 0⟩ (u i))), fun _ => Aes.live _ _ _ P _⟩, ⟨rfl, rfl⟩, rfl,
      List.forall_mem_ofFn_iff.2 fun _ => rfl⟩
end Vrf.Transparency.Witness
