import Authority.Main
import Authority.Whole
import Planted.KernelAes
open ByteValidator
namespace ModeMeanings
theorem ty : ByteValidator.Spend ByteValidator.theW ∧ ByteValidator.LevelGaps ByteValidator.theW := ByteValidator.spends
theorem wdSame : (inferInstance : Fintype (Wd 64)) = (inferInstanceAs (Fintype (List.Vector Byte 64)) : Fintype (Wd 64)) := Subsingleton.elim _ _
theorem cardW (n : Nat) : Fintype.card (Wd n) = 256 ^ n := (card_vector (α := Byte) n).trans (by simp)
instance (n : Nat) : Nonempty (Wd n) := ⟨⟨ByteValidator.zero n, by simp [ByteValidator.zero]⟩⟩
instance : Nonempty Luck := ⟨⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty⟩⟩
theorem meanOne {Ω : Type} [Fintype Ω] [Nonempty Ω] : mean (fun _ : Ω => (1 : ℝ)) = 1 := by simp [mean]
/-- the space of every mode is not empty: the sure event has chance 1 -/
theorem prOne {W U} (X : World W U) (n : Nat) : X.pr n (fun _ _ => True) = 1 := by
  unfold World.pr World.avg; simp only [ite_true]; exact @meanOne _ (_) inferInstance
theorem dev (fl : Files Lib) : theW.dev fl = fl.x.ap.dev ∧ theW.hm fl = fl.x.ap.hm := ⟨rfl, rfl⟩
theorem run (c fl r g bs) : theW.run c fl r g bs = ((mkV theN).run c fl r g bs).filter fun _ => txTest c fl g bs := rfl
set_option maxRecDepth 100000 in
theorem same : theW.pass = theV.pass ∧ theW.keep = theV.keep ∧ theW.ze = theV.ze ∧ theW.wt = theV.wt ∧ theW.tf = theV.tf ∧ theW.om = theV.om := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- mode 0 reads Luck only in the unshown shade -/
theorem luck0 {α U} (D hm z tn Y) (L L' : Luck) (h : L.key' = L'.key') (q : Req U) (e : List Str → Q α) : press D 0 hm z tn Y L q e = press D 0 hm z tn Y L' q e := by
  simp [press, h]
/-- from mode 5 on z and tn are not read -/
theorem blind {α U} (D hm z tn z' tn' Y) (L : Luck) (q : Req U) (e : List Str → Q α) : press D 5 hm z tn Y L q e = press D 6 hm z' tn' Y L q e := by
  simp [press]
theorem fips : aes ((List.range 32).map (Fin.ofNat 256)) ((List.range 16).map fun i => Fin.ofNat 256 (17 * i)) =
  [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89] := by
  fast_decide
theorem roleTk : role "tk" = [112,113,32,108,111,103,103,101,100,32,71,32,116,107] ++ List.replicate 26 32 ∧ role "q a" = rQa ∧ (role "q a").length = 40 := by decide +kernel
theorem absDef (x : ℝ) : |x| = max x (-x) := rfl
theorem zfDef (n s) : zf n s = s ++ zero (n - s.length) := rfl
theorem sum3 (f : Nat → F) : ByteValidator.sum 3 f = f 0 + f 1 + f 2 := by simp [sum_eq, Finset.sum_range_succ]
theorem boolLe : (Finset.univ.filter fun a : Bool => a ≤ false) = {false} ∧ (Finset.univ.filter fun a : Bool => a ≤ true) = Finset.univ := by decide
end ModeMeanings
#print axioms ModeMeanings.ty
#print axioms ModeMeanings.prOne
#print axioms ModeMeanings.fips
#print axioms ModeMeanings.blind
#print axioms ModeMeanings.roleTk
#print axioms ModeMeanings.same
#print axioms ModeMeanings.luck0
