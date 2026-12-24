import ShapeGroundBits
import FlatShapeOne
import FlatShapeTwo
import FlatShapeThree
import FlatShapeFour
import FlatShapeFive
import FlatShapeSix
import FlatShapeSeven
import FlatShapeEight
import FlatShapeNine
import FlatShapeTen
import FlatShapeEleven
import FlatShapeTwelve
import FlatShapeThirteen
import FlatShapeFourteen
import FlatShapeFifteen
import FastBlockTerms
import PinClassesFromCoins
import FlatShapeSeventeen
import FlatShapeEighteen
import FlatShapeNineteen
import FlatShapeTwentyOne
import FlatShapeTwentyTwo
import FlatShapeTwentyThree
import FlatShapeTwentyFour
import FlatShapeTwentyFive
import FlatShapeTwentySix
import FlatShapeTwentySeven
import FlatShapeTwentyEight
import FlatShapeTwentyNine
import FlatShapeThirty
import FlatShapeThirtyOne
import FlatShapeThirtyTwo
import FlatShapeThirtyThree
import FlatShapeThirtyFour
import FlatShapeThirtyFive
import FlatShapeThirtySix

/-! The 34 one-tree shapes, closed.  J = the parameter n of Shape; q strata, jx of them with 2^(d+1) points and the rest with 2^d; p pins; agreement a;
gq ground bits at the queries; mu = 2^m. -/
open Finset Module
namespace SampledLists.BuiltInstances
open Pt
variable {F K G Row Z I X U ι : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 F]
  [Algebra Z2 K] [Algebra F K] [IsScalarTower Z2 F K] [Fintype G] [DecidableEq G] [Fintype Row]
  [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype I] [Fintype U] [DecidableEq U] [Fintype ι]
  [DecidableEq ι] {l hc r lh : ℕ}
/-- J 4 q 10 jx 9 d 16 p 66 a 640 gq 23 m 4 -/
theorem flat_j4_q10_p66 (S : Shape F K G Row Z I (Fin r) X U l hc 4 4) (ka : Basis (Fin 4) F K) (A : Fin 10 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 80) (hι : Fintype.card ι = 1245184)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 66 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 66 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 640 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 109))
      fun (ω : Fin 66 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 109) = 23 :=
  ⟨top_iid S ka A r4 (w := 20) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeOne.row hv, by decide +kernel⟩
#print axioms flat_j4_q10_p66
/-- J 4 q 11 jx 0 d 16 p 59 a 621 gq 20 m 4 -/
theorem flat_j4_q11_p59 (S : Shape F K G Row Z I (Fin r) X U l hc 4 4) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 108) (hι : Fintype.card ι = 720896)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 0 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 59 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 59 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 621 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 112))
      fun (ω : Fin 59 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 112) = 20 :=
  ⟨top_iid S ka A r4 (w := 27) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwo.row hv, by decide +kernel⟩
#print axioms flat_j4_q11_p59
/-- J 4 q 11 jx 9 d 15 p 61 a 583 gq 21 m 4 -/
theorem flat_j4_q11_p61 (S : Shape F K G Row Z I (Fin r) X U l hc 4 4) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 80) (hι : Fintype.card ι = 655360)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 16 else 2 ^ 15) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 61 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 61 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 583 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 111))
      fun (ω : Fin 61 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 111) = 21 :=
  ⟨top_iid S ka A r4 (w := 20) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThree.row hv, by decide +kernel⟩
#print axioms flat_j4_q11_p61
/-- J 5 q 10 jx 2 d 17 p 81 a 788 gq 23 m 4 -/
theorem flat_j5_q10_p81 (S : Shape F K G Row Z I (Fin r) X U l hc 4 5) (ka : Basis (Fin 4) F K) (A : Fin 10 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 88) (hι : Fintype.card ι = 1572864)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 2 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 81 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 81 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 788 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 109))
      fun (ω : Fin 81 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 109) = 23 :=
  ⟨top_iid S ka A r4 (w := 22) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeFour.row hv, by decide +kernel⟩
#print axioms flat_j5_q10_p81
/-- J 5 q 11 jx 2 d 16 p 78 a 704 gq 20 m 4 -/
theorem flat_j5_q11_p78 (S : Shape F K G Row Z I (Fin r) X U l hc 4 5) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 84) (hι : Fintype.card ι = 851968)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 2 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 78 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 78 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 704 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 112))
      fun (ω : Fin 78 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 112) = 20 :=
  ⟨top_iid S ka A r4 (w := 21) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeFive.row hv, by decide +kernel⟩
#print axioms flat_j5_q11_p78
/-- J 5 q 13 jx 5 d 14 p 59 a 672 gq 19 m 4 -/
theorem flat_j5_q13_p59 (S : Shape F K G Row Z I (Fin r) X U l hc 4 5) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 68) (hι : Fintype.card ι = 294912)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 5 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 59 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 59 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 672 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 59 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 17) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeSix.row hv, by decide +kernel⟩
#print axioms flat_j5_q13_p59
/-- J 6 q 13 jx 9 d 14 p 70 a 789 gq 18 m 4 -/
theorem flat_j6_q13_p70 (S : Shape F K G Row Z I (Fin r) X U l hc 4 6) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 72) (hι : Fintype.card ι = 360448)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 70 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 70 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 789 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 114))
      fun (ω : Fin 70 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 114) = 18 :=
  ⟨top_iid S ka A r4 (w := 18) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeSeven.row hv, by decide +kernel⟩
#print axioms flat_j6_q13_p70
/-- J 9 q 11 jx 9 d 16 p 118 a 1322 gq 23 m 4 -/
theorem flat_j9_q11_p118 (S : Shape F K G Row Z I (Fin r) X U l hc 4 9) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 128) (hι : Fintype.card ι = 1310720)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 118 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 118 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1322 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 109))
      fun (ω : Fin 118 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 109) = 23 :=
  ⟨top_iid S ka A r4 (w := 32) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeEight.row hv, by decide +kernel⟩
#print axioms flat_j9_q11_p118
/-- J 11 q 13 jx 4 d 15 p 117 a 1418 gq 21 m 4 -/
theorem flat_j11_q13_p117 (S : Shape F K G Row Z I (Fin r) X U l hc 4 11) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 104) (hι : Fintype.card ι = 557056)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 4 then 2 ^ 16 else 2 ^ 15) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 117 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 117 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1418 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 111))
      fun (ω : Fin 117 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 111) = 21 :=
  ⟨top_iid S ka A r4 (w := 26) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeNine.row hv, by decide +kernel⟩
#print axioms flat_j11_q13_p117
/-- J 11 q 13 jx 5 d 15 p 119 a 1418 gq 20 m 4 -/
theorem flat_j11_q13_p119 (S : Shape F K G Row Z I (Fin r) X U l hc 4 11) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 104) (hι : Fintype.card ι = 589824)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 5 then 2 ^ 16 else 2 ^ 15) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 119 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 119 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1418 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 112))
      fun (ω : Fin 119 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 112) = 20 :=
  ⟨top_iid S ka A r4 (w := 26) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTen.row hv, by decide +kernel⟩
#print axioms flat_j11_q13_p119
/-- J 11 q 15 jx 0 d 14 p 103 a 1267 gq 18 m 4 -/
theorem flat_j11_q15_p103 (S : Shape F K G Row Z I (Fin r) X U l hc 4 11) (ka : Basis (Fin 4) F K) (A : Fin 15 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 104) (hι : Fintype.card ι = 245760)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 0 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 103 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 103 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1267 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 114))
      fun (ω : Fin 103 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 114) = 18 :=
  ⟨top_iid S ka A r4 (w := 26) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeEleven.row hv, by decide +kernel⟩
#print axioms flat_j11_q15_p103
/-- J 12 q 11 jx 3 d 17 p 160 a 1700 gq 22 m 4 -/
theorem flat_j12_q11_p160 (S : Shape F K G Row Z I (Fin r) X U l hc 4 12) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 148) (hι : Fintype.card ι = 1835008)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 3 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 160 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 160 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1700 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 160 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 37) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwelve.row hv, by decide +kernel⟩
#print axioms flat_j12_q11_p160
/-- J 13 q 13 jx 9 d 15 p 141 a 1664 gq 19 m 4 -/
theorem flat_j13_q13_p141 (S : Shape F K G Row Z I (Fin r) X U l hc 4 13) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 136) (hι : Fintype.card ι = 720896)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 16 else 2 ^ 15) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 141 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 141 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1664 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 141 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 34) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirteen.row hv, by decide +kernel⟩
#print axioms flat_j13_q13_p141
/-- J 16 q 11 jx 8 d 17 p 209 a 2330 gq 22 m 4 -/
theorem flat_j16_q11_p209 (S : Shape F K G Row Z I (Fin r) X U l hc 4 16) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 2490368)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 8 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 209 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 209 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2330 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 209 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeFourteen.row hv, by decide +kernel⟩
#print axioms flat_j16_q11_p209
/-- J 16 q 11 jx 9 d 17 p 206 a 2481 gq 22 m 4 -/
theorem flat_j16_q11_p206 (S : Shape F K G Row Z I (Fin r) X U l hc 4 16) (ka : Basis (Fin 4) F K) (A : Fin 11 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 2621440)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 206 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 206 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2481 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 206 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeFifteen.row hv, by decide +kernel⟩
#print axioms flat_j16_q11_p206
/-- J 16 q 12 jx 7 d 16 p 188 a 2050 gq 22 m 4 -/
theorem flat_j16_q12_p188 (S : Shape F K G Row Z I (Fin r) X U l hc 4 16) (ka : Basis (Fin 4) F K) (A : Fin 12 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 1245184)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 7 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 188 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 188 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2050 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 188 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeSeventeen.row hv, by decide +kernel⟩
#print axioms flat_j16_q12_p188
/-- J 8 q 17 jx 7 d 13 p 135 a 1704 gq 17 m 5 -/
theorem flat_j8_q17_p135 (S : Shape F K G Row Z I (Fin r) X U l hc 5 8) (ka : Basis (Fin 4) F K) (A : Fin 17 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 112) (hι : Fintype.card ι = 196608)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 7 then 2 ^ 14 else 2 ^ 13) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 135 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 135 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 1704 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 115))
      fun (ω : Fin 135 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 115) = 17 :=
  ⟨top_iid S ka A r4 (w := 28) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeEighteen.row hv, by decide +kernel⟩
#print axioms flat_j8_q17_p135
/-- J 9 q 12 jx 11 d 16 p 201 a 2582 gq 22 m 5 -/
theorem flat_j9_q12_p201 (S : Shape F K G Row Z I (Fin r) X U l hc 5 9) (ka : Basis (Fin 4) F K) (A : Fin 12 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 176) (hι : Fintype.card ι = 1507328)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 11 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 201 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 201 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2582 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 201 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 44) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeNineteen.row hv, by decide +kernel⟩
#print axioms flat_j9_q12_p201
/-- J 10 q 15 jx 11 d 14 p 181 a 2309 gq 20 m 5 -/
theorem flat_j10_q15_p181 (S : Shape F K G Row Z I (Fin r) X U l hc 5 10) (ka : Basis (Fin 4) F K) (A : Fin 15 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 160) (hι : Fintype.card ι = 425984)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 11 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 181 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 181 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2309 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 112))
      fun (ω : Fin 181 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 112) = 20 :=
  ⟨top_iid S ka A r4 (w := 40) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyOne.row hv, by decide +kernel⟩
#print axioms flat_j10_q15_p181
/-- J 10 q 15 jx 12 d 14 p 183 a 2309 gq 19 m 5 -/
theorem flat_j10_q15_p183 (S : Shape F K G Row Z I (Fin r) X U l hc 5 10) (ka : Basis (Fin 4) F K) (A : Fin 15 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 160) (hι : Fintype.card ι = 442368)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 12 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 183 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 183 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2309 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 183 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 40) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyTwo.row hv, by decide +kernel⟩
#print axioms flat_j10_q15_p183
/-- J 11 q 12 jx 0 d 17 p 245 a 2898 gq 23 m 5 -/
theorem flat_j11_q12_p245 (S : Shape F K G Row Z I (Fin r) X U l hc 5 11) (ka : Basis (Fin 4) F K) (A : Fin 12 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 244) (hι : Fintype.card ι = 1572864)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 0 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 245 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 245 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2898 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 109))
      fun (ω : Fin 245 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 109) = 23 :=
  ⟨top_iid S ka A r4 (w := 61) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyThree.row hv, by decide +kernel⟩
#print axioms flat_j11_q12_p245
/-- J 11 q 12 jx 0 d 17 p 297 a 2582 gq 21 m 5 -/
theorem flat_j11_q12_p297 (S : Shape F K G Row Z I (Fin r) X U l hc 5 11) (ka : Basis (Fin 4) F K) (A : Fin 12 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 232) (hι : Fintype.card ι = 1572864)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 0 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 297 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 297 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2582 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 111))
      fun (ω : Fin 297 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 111) = 21 :=
  ⟨top_iid S ka A r4 (w := 58) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyFour.row hv, by decide +kernel⟩
#print axioms flat_j11_q12_p297
/-- J 11 q 12 jx 1 d 17 p 242 a 3071 gq 23 m 5 -/
theorem flat_j11_q12_p242 (S : Shape F K G Row Z I (Fin r) X U l hc 5 11) (ka : Basis (Fin 4) F K) (A : Fin 12 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 232) (hι : Fintype.card ι = 1703936)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 1 then 2 ^ 18 else 2 ^ 17) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 242 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 242 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 3071 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 109))
      fun (ω : Fin 242 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 109) = 23 :=
  ⟨top_iid S ka A r4 (w := 58) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyFive.row hv, by decide +kernel⟩
#print axioms flat_j11_q12_p242
/-- J 12 q 13 jx 5 d 16 p 242 a 3154 gq 22 m 5 -/
theorem flat_j12_q13_p242 (S : Shape F K G Row Z I (Fin r) X U l hc 5 12) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 232) (hι : Fintype.card ι = 1179648)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 5 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 242 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 242 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 3154 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 242 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 58) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentySix.row hv, by decide +kernel⟩
#print axioms flat_j12_q13_p242
/-- J 12 q 16 jx 6 d 14 p 217 a 2543 gq 19 m 5 -/
theorem flat_j12_q16_p217 (S : Shape F K G Row Z I (Fin r) X U l hc 5 12) (ka : Basis (Fin 4) F K) (A : Fin 16 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 232) (hι : Fintype.card ι = 360448)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 6 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 217 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 217 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2543 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 217 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 58) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentySeven.row hv, by decide +kernel⟩
#print axioms flat_j12_q16_p217
/-- J 12 q 20 jx 13 d 12 p 175 a 2388 gq 17 m 5 -/
theorem flat_j12_q20_p175 (S : Shape F K G Row Z I (Fin r) X U l hc 5 12) (ka : Basis (Fin 4) F K) (A : Fin 20 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 132) (hι : Fintype.card ι = 135168)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 13 then 2 ^ 13 else 2 ^ 12) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 175 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 175 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2388 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 115))
      fun (ω : Fin 175 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 115) = 17 :=
  ⟨top_iid S ka A r4 (w := 33) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyEight.row hv, by decide +kernel⟩
#print axioms flat_j12_q20_p175
/-- J 13 q 16 jx 9 d 14 p 225 a 2896 gq 19 m 5 -/
theorem flat_j13_q16_p225 (S : Shape F K G Row Z I (Fin r) X U l hc 5 13) (ka : Basis (Fin 4) F K) (A : Fin 16 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 409600)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 225 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 225 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2896 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 225 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeTwentyNine.row hv, by decide +kernel⟩
#print axioms flat_j13_q16_p225
/-- J 13 q 16 jx 9 d 14 p 234 a 2773 gq 18 m 5 -/
theorem flat_j13_q16_p234 (S : Shape F K G Row Z I (Fin r) X U l hc 5 13) (ka : Basis (Fin 4) F K) (A : Fin 16 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 409600)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 9 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 234 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 234 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2773 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 114))
      fun (ω : Fin 234 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 114) = 18 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirty.row hv, by decide +kernel⟩
#print axioms flat_j13_q16_p234
/-- J 13 q 21 jx 7 d 12 p 191 a 2434 gq 17 m 5 -/
theorem flat_j13_q21_p191 (S : Shape F K G Row Z I (Fin r) X U l hc 5 13) (ka : Basis (Fin 4) F K) (A : Fin 21 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 114688)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 7 then 2 ^ 13 else 2 ^ 12) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 191 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 191 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2434 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 115))
      fun (ω : Fin 191 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 115) = 17 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtyOne.row hv, by decide +kernel⟩
#print axioms flat_j13_q21_p191
/-- J 14 q 16 jx 10 d 14 p 242 a 3024 gq 19 m 5 -/
theorem flat_j14_q16_p242 (S : Shape F K G Row Z I (Fin r) X U l hc 5 14) (ka : Basis (Fin 4) F K) (A : Fin 16 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 196) (hι : Fintype.card ι = 425984)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 10 then 2 ^ 15 else 2 ^ 14) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 242 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 242 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 3024 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 242 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 49) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtyTwo.row hv, by decide +kernel⟩
#print axioms flat_j14_q16_p242
/-- J 35 q 14 jx 1 d 16 p 342 a 3956 gq 21 m 4 -/
theorem flat_j35_q14_p342 (S : Shape F K G Row Z I (Fin r) X U l hc 4 35) (ka : Basis (Fin 4) F K) (A : Fin 14 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 328) (hι : Fintype.card ι = 983040)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 1 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 342 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 342 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 3956 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 111))
      fun (ω : Fin 342 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 111) = 21 :=
  ⟨top_iid S ka A r4 (w := 82) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtyThree.row hv, by decide +kernel⟩
#print axioms flat_j35_q14_p342
/-- J 18 q 13 jx 12 d 16 p 360 a 4581 gq 22 m 5 -/
theorem flat_j18_q13_p360 (S : Shape F K G Row Z I (Fin r) X U l hc 5 18) (ka : Basis (Fin 4) F K) (A : Fin 13 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 292) (hι : Fintype.card ι = 1638400)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 12 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 360 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 360 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 4581 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 110))
      fun (ω : Fin 360 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 110) = 22 :=
  ⟨top_iid S ka A r4 (w := 73) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtyFour.row hv, by decide +kernel⟩
#print axioms flat_j18_q13_p360
/-- J 18 q 14 jx 2 d 16 p 342 a 4156 gq 21 m 5 -/
theorem flat_j18_q14_p342 (S : Shape F K G Row Z I (Fin r) X U l hc 5 18) (ka : Basis (Fin 4) F K) (A : Fin 14 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 292) (hι : Fintype.card ι = 1048576)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 2 then 2 ^ 17 else 2 ^ 16) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 342 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 342 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 4156 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 111))
      fun (ω : Fin 342 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 111) = 21 :=
  ⟨top_iid S ka A r4 (w := 73) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtyFive.row hv, by decide +kernel⟩
#print axioms flat_j18_q14_p342
/-- J 25 q 21 jx 4 d 13 p 343 a 4710 gq 19 m 5 -/
theorem flat_j25_q21_p343 (S : Shape F K G Row Z I (Fin r) X U l hc 5 25) (ka : Basis (Fin 4) F K) (A : Fin 21 → Finset F)
    (r4 : Rows4 r lh) (hr : r ≤ 232) (hι : Fintype.card ι = 204800)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hN : ∀ s, (A s).card = if s.1 < 4 then 2 ^ 14 else 2 ^ 13) (Nn : Type)
    {t v} (hv : SRVal id [grindL Nn True gb (widen True (Fin 343 → K × K) (fl ι S ka A r4
      (fun (ω : Fin 343 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 4710 (1 / 2 ^ 132) (1 / 2 ^ 125) (1 / 2 ^ 113))
      fun (ω : Fin 343 → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * (1 / 2 ^ 132) ∧ gb (1 / 2 ^ 113) = 19 :=
  ⟨top_iid S ka A r4 (w := 58) (by norm_num) (by norm_num) hr hι hA (by simp only [hN]; decide +kernel) gb
    (by positivity) (by decide +kernel) Nn SampledLists.FlatShapeThirtySix.row hv, by decide +kernel⟩
#print axioms flat_j25_q21_p343
end SampledLists.BuiltInstances
