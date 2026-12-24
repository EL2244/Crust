import Hiding.Proofs.ReleaseReads
import Planted.KernelFacts
/-! The gap between modes 1 and 2. Mode 1 is mode 2 with unopened leaves hashed under salts that mode 2 never reads (s is free there). -/
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.PlantedCases
attribute [local irreducible] H frame Lot.co in
theorem gap12 {α Fl} {B : Prover Fl} {c fl} {J : List Grp} (L : Lot) (s l) (e : List Str → Q α) (h : let op := B.places (Lot.co B fl ((J.map (·.x)).headD default) L.ans)[6]!
    ∀ z ∈ J.zipIdx, let j := Fin.ofNat 8 z.2; ∀ p, (p ∈ op → s j (.ofNat _ p) = L.salt j (.ofNat _ p)) ∧
      (p < 65536 → p ∉ op → (l j (.ofNat _ p)).1 = H (frame 28 0 ((L.salt j (.ofNat _ p)).1 ++ (B.core c fl z.1 (L.sy j)).1 p)))) :
    release B 1 c fl L J e = release B 2 c fl {L with salt := s, leaf := l} J e := by
  have a : ∀ x G, relG B 1 fl x L e G = relG B 2 fl x L e G ∧ relG B 2 fl x {L with salt := s, leaf := l} e G = relG B 2 fl x L e G := fun x G => by
    simp only [relG, Nat.reduceLT, Nat.lt_irrefl, if_false, and_self]
  have k : ∀ {κ nx po m m' cs cs'} {lv lv' : Nat → Str}, (∀ p < 65536, lv p = lv' p) → let a := gpOf κ nx po lv m cs; let b := gpOf κ nx po lv' m' cs'
      a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 := fun u => by
    rename_i κ nx po m _ cs _ lv lv'
    have : gpOf κ nx po lv m cs = gpOf κ nx po lv' m cs := by unfold gpOf; rw [Array.map_congr_left (xs := Array.range 65536) fun p o => u p (Array.mem_range.1 o)]
    rw [this]; exact gp_same rfl
  rw [release_gp, release_gp, (a ..).1, (a ..).2]
  refine relG_congr L e fun z m => ⟨k fun p u => (if_pos (.inl one_lt_two)).trans ?_, fun p o => congrArg (fun t : Wd 32 => t.1 ++ _) ((h z m p).1 o).symm, fun _ => rfl⟩
  by_cases o : p ∈ B.places (Lot.co B fl ((J.map (·.x)).headD default) L.ans)[6]!
  · exact (congrArg (fun t : Wd 32 => H (frame 28 0 (t.1 ++ _))) ((h z m p).1 o).symm).trans (if_pos (.inr o)).symm
  · exact ((h z m p).2 u o).symm.trans (if_neg (·.elim (by decide) o)).symm
fast sheaf
/-- The top call of round 0 has the form that Shadow names, on three words and the nonce 77. -/
theorem sheaf_top : let c := [H [], H [1], H [2]]; sheaf 0 77 c 2 0 = frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + 77) ((sheaf 0 0 c 2 0).take 128) := by fast_decide
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.gap12
