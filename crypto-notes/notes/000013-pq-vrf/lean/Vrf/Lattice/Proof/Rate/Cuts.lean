import Vrf.Lattice.Proof.Rate.Cuts.Mean
/-! # The calls of Cut: the numbers of categories 1, 3 and 5 -/
namespace Vrf.Lattice.Rate
open CutSums
theorem cuts_cat1_L1 : Cuts cat1 cat1.L1 0.4977 0.971 3.8e-6 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat1) (M := cat1.L1) 37700 6 1024 512 388 8824687 273468473189 34917251621498391 29
    (m := 0.4977) (s := 0.971) (f := 3.8e-6) (by decide +kernel)
theorem cuts_cat1_L2 : Cuts cat1 cat1.L2 0.0765 0.146 4.5e-7 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat1) (M := cat1.L2) 146450 12 8192 8192 765 4477394 537353881292 66913005209649949 43
    (m := 0.0765) (s := 0.146) (f := 4.5e-7) (by decide +kernel)
theorem cuts_cat3_L1 : Cuts cat3 cat3.L1 0.865 1.67 5.8e-6 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat3) (M := cat3.L1) 37196 6 512 512 385 8884273 271619588114 34331912034309932 26
    (m := 0.865) (s := 1.67) (f := 5.8e-6) (by decide +kernel)
theorem cuts_cat3_L2 : Cuts cat3 cat3.L2 0.0525 0.097 2.2e-7 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat3) (M := cat3.L2) 431036 21 32768 8192 1313 2609836 921019054944 111194951957847058 51
    (m := 0.0525) (s := 0.097) (f := 2.2e-7) (by decide +kernel)
theorem cuts_cat5_L1 : Cuts cat5 cat5.L1 0.3875 0.799 5.5e-6 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat5) (M := cat5.L1) 91500 9 2048 2048 604 5664472 425741830803 57471009699884295 84
    (m := 0.3875) (s := 0.799) (f := 5.5e-6) (by decide +kernel)
theorem cuts_cat5_L2 : Cuts cat5 cat5.L2 0.0346 0.068 2.9e-7 := by
  simpa only [Rat.cast_ofScientific] using cuts_of (P := cat5) (M := cat5.L2) 662460 25 32768 131072 1627 2105185 1141238134374 146371860048890424 130
    (m := 0.0346) (s := 0.068) (f := 2.9e-7) (by decide +kernel)
theorem cutSets : CutSets :=
  ⟨⟨cuts_cat1_L1, cuts_cat1_L2⟩, ⟨cuts_cat3_L1, cuts_cat3_L2⟩, cuts_cat5_L1, cuts_cat5_L2⟩
end Vrf.Lattice.Rate
