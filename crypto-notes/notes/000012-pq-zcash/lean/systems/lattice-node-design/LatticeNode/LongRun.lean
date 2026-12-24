import Mathlib.Tactic.IntervalCases
import LatticeNode.TableHash
import LatticeNode.Main
/-! A longer run over the design's field, at E = 4096 and G = 128, whose derivations use every rule that can
make progress. Two co-payers spend a note of epoch 0 and a note of epoch 1 in a version of epoch 4, mined
while epoch 3 is still open. The hash is a table that holds only the calls of this run. -/
namespace LatticeNode.LongRun
open Polynomial Finset Table

/-- the sighash of the payment -/
def sh : Fp := 5000
def kdP : Fp := 2001
def kdR : Fp := 2002
def knP : Fp := 2003
def knR : Fp := 2004
def krP : Fp := 2005
def krR : Fp := 2006
def akP : Fp := 2007
def akQ : Fp := 2008
def akR : Fp := 2009
def owP : Fp := 2010
def owR : Fp := 2011
def pkP : Fp := 2012
def pkR : Fp := 2013
def psA : Fp := 2014
def psX : Fp := 2015
def psY : Fp := 2016
def psB : Fp := 2017
def psZ : Fp := 2018
def cmA : Fp := 1435
def cmX : Fp := 71
def cmY : Fp := 25911
def cmB : Fp := 2019
def cmZ : Fp := 2020
def mkA : Fp := 2021
def mkB : Fp := 2022
def nA0 : Fp := 3001
def nA1 : Fp := 3110
def nA2 : Fp := 3218
def nA4 : Fp := 2023
def nA5 : Fp := 2024
def nB1 : Fp := 3103
def nB2 : Fp := 3221
def nB4 : Fp := 2025
def nB5 : Fp := 2026
def th : Fp := 2027
def aA : Fp := 2028
def aB : Fp := 2029
def pad : Fp := 2030
def cmO : Fp := 2031
def aO : Fp := 2032
def fo : Fp := 2033
def aF : Fp := 2034
def cmF : Fp := 2035
def D1 : Fp := 2036
def D2 : Fp := 2037
def msg1 : Fp := 2038
def msg2 : Fp := 2039
def scope : Fp := 2040
def tag : Fp := 2041
def dA : Fp := 2042
def dB : Fp := 2043
def dO : Fp := 2044
def rf : Fp := 2045
def rb : Fp := 2046
def nmA : Fp := 2047
def nmB : Fp := 2048
def nmC : Fp := 2049
def nmD : Fp := 2050
def nmE : Fp := 2051
def n1 : Fp := 2052
def nLo : Fp := 2053
def nHi : Fp := 2054
def z : Fp := 2055
def rz : Fp := 2056
def rA : Fp := 2057
def rAB : Fp := 2058
def rC : Fp := 2059
def rD : Fp := 2060
def tr0 : Fp := 2061
def tr1 : Fp := 2062
def sub2 : Fp := 2063
def tr2 : Fp := 2064
def op0 : Fp := 2065
def op1 : Fp := 2066
def op2 : Fp := 2067
def cA : Fp := 2068
def cB : Fp := 2069
def cC : Fp := 2070
def cD : Fp := 2071
def Tg : Fp := 2072
def T0 : Fp := 2073
def lf0 : Fp := 2074
def T1 : Fp := 2075
def lf1 : Fp := 2076
def T2 : Fp := 2077
def lf2 : Fp := 2078
def T3 : Fp := 2079
def b0 : Fp := 2080
def b1 : Fp := 2081
def b2 : Fp := 2082
def b3 : Fp := 2083
def b4 : Fp := 2084
def b5 : Fp := 2085
def b6 : Fp := 2086
def b7 : Fp := 2087
def chA : Fp := 2088
def chA' : Fp := 2089
def chB : Fp := 2090
def dA0 : Fp := 2101
def rE : Fp := 2102
def b8 : Fp := 2103
def mkF : Fp := 2104
def nF4 : Fp := 2105
def nF5 : Fp := 2106
def aC : Fp := 2107
def dC : Fp := 2108

/-- Tags x 0, x 1, x 2, x 4 and x 5 are names, the empty leaf, the scope word, the first anchor and the words
T before epoch 0. -/
def tbl : List Row := [
  (.kd, [11], kdP),
  (.kd, [12], kdR),
  (.kn, [kdP, 0, 0, 0], knP),
  (.kn, [kdR, 0, 0, 0], knR),
  (.kn, [knP, 0, 0, 0], krP),
  (.kn, [knR, 0, 0, 0], krR),
  (.pol, [1, 1, krP, 7], akP),
  (.pol, [1, 1, krP, 8], akQ),
  (.pol, [1, 1, krR, 9], akR),
  (.ow, [akP, 21], owP),
  (.ow, [akR, 22], owR),
  (.pk, [owP, 23], pkP),
  (.pk, [owR, 24], pkR),
  (.mint, [0], psA),
  (.mint, [1], psX),
  (.mint, [2], psY),
  (.mint, [3], psB),
  (.mint, [4], psZ),
  (.cm, [31, pkP, 700, psA], cmA),
  (.cm, [32, 99, 10, psX], cmX),
  (.cm, [33, 99, 20, psY], cmY),
  (.cm, [34, pkR, 500, psB], cmB),
  (.cm, [35, 99, 30, psZ], cmZ),
  (.mk, [54, 21, cmA, 0], mkA),
  (.mk, [58, 22, cmB, 1], mkB),
  (.nf 0, [mkA, 0], nA0),
  (.nf 1, [mkA, 0], nA1),
  (.nf 2, [mkA, 0], nA2),
  (.nf 0, [mkA, 4], nA4),
  (.nf 1, [mkA, 4], nA5),
  (.nf 1, [mkB, 0], nB1),
  (.nf 2, [mkB, 0], nB2),
  (.nf 0, [mkB, 4], nB4),
  (.nf 1, [mkB, 4], nB5),
  (.th, [41, 16575], th),
  (.sp, [th, mkA, akP, 700], aA),
  (.sp, [th, mkB, akR, 500], aB),
  (.pad, [42, akQ], pad),
  (.cm, [36, 98, 900, pad], cmO),
  (.ou, [42, cmO, akQ, 900], aO),
  (.fo, [37, pkP, 2, 16575], fo),
  (.fs, [43, fo, akQ, 300], aF),
  (.cm, [37, pkP, 299, aF], cmF),
  (.D, [0, aA, aB, aO], D1),
  (.D, [D1, aF, 0, 0], D2),
  (.msg, [sh, 13, 0, 0], msg1),
  (.msg, [sh, 2, 0, 0], msg2),
  (.x 2, [sh, 0, 0], scope),
  (.ed, [44, 77, scope], tag),
  (.dg, [aA, nA4, nA5, 16447], dA),
  (.dg, [aB, nB4, nB5, 16447], dB),
  (.dg, [aO, cmO, pad, 16447], dO),
  (.fee, [aF, 1, cmF, 16447], rf),
  (.bd, [sh, D2, 0, 4], rb),
  (.x 0, [cmA, cmX], nmA),
  (.x 0, [cmY], nmB),
  (.x 0, [cmB, cmZ], nmC),
  (.x 0, [cmX], nmD),
  (.x 0, [nA4, nB4, cmO, cmF], nmE),
  (.x 0, [], n1),
  (.x 0, [cmA], nLo),
  (.x 0, [cmX, cmY], nHi),
  (.x 1, [0], z),
  (.node, [z, z, z, z], rz),
  (.node, [nmA, z, z, z], rA),
  (.node, [nmA, nmB, z, z], rAB),
  (.node, [nmC, z, z, z], rC),
  (.node, [nmD, z, z, z], rD),
  (.node, [n1, nLo, nHi, n1], tr0),
  (.node, [nmC, nmC, z, z], tr1),
  (.node, [nmD, nmD, nmD, nmD], sub2),
  (.node, [z, z, z, sub2], tr2),
  (.op, [0], op0),
  (.op, [1], op1),
  (.op, [2], op2),
  (.st, [op0, 0, nmA, 61], cA),
  (.st, [cA, 0, nmB, 62], cB),
  (.st, [op1, 1, nmC, 63], cC),
  (.st, [op2, 2, nmD, 64], cD),
  (.x 5, [-2], Tg),
  (.x 5, [-1], T0),
  (.leaf, [71, rAB], lf0),
  (.ec, [T0, 0, cB, lf0], T1),
  (.leaf, [72, rC], lf1),
  (.ec, [T1, 1, cC, lf1], T2),
  (.leaf, [73, rD], lf2),
  (.ec, [T2, 2, cD, lf2], T3),
  (.x 4, [], b0),
  (.ep, [b0, 0, T0, Tg, rz, rz, rz, 80], b1),
  (.ep, [b1, 0, T0, Tg, rz, rA, rz, 81], b2),
  (.ep, [b2, 1, T1, T0, rAB, rz, rz, 82], b3),
  (.ep, [b3, 2, T2, T1, rC, rz, rz, 83], b4),
  (.ep, [b4, 3, T3, T2, rD, rz, rz, 84], b5),
  (.ep, [b5, 3, T3, T2, rD, rz, rz, 85], b6),
  (.ep, [b6, 3, T3, T2, rD, rz, rz, 86], b7),
  (.ch, [nA0, nA1, 0, 0], chA),
  (.ch, [0, 0, nA2, 0], chA'),
  (.ch, [0, nB1, nB2, 0], chB),
  (.dg, [aA, nA0, nA1, 191], dA0),
  (.node, [nmE, z, z, z], rE),
  (.ep, [b7, 3, T3, T2, rD, rz, rE, 87], b8),
  (.mk, [60, 21, cmF, 4], mkF),
  (.nf 0, [mkF, 4], nF4),
  (.nf 1, [mkF, 4], nF5),
  (.sp, [th, mkF, akP, 299], aC),
  (.dg, [aC, nF4, nF5, 16511], dC)]
theorem outputs_distinct : (tbl.map (·.2.2)).Nodup := by decide +kernel

/-- One device signs the mask {0, 2, 3} under two accounts, and the other signs the mask {1}. -/
noncomputable def E : Env Fp := env tbl outputs_distinct
  fun _ d a m => (d, a, m) ∈ [(kdP, akP, msg1), (kdP, akQ, msg1), (kdR, akR, msg2)]

instance (t x y) : Decidable (E.Hs t x y) := inferInstanceAs (Decidable (Call tbl t x y))
instance (a e y) : Decidable (E.Nf a e y) := inferInstanceAs (Decidable (E.Hs _ _ _))
instance (a o) : Decidable (E.Opens a o) := inferInstanceAs (Decidable (E.Hs _ _ _))
instance (k i k' i') : Decidable (Lt2 k i k' i') := by unfold Lt2; infer_instance
theorem named {l nm} (h : Call tbl (.x 0) l nm := by decide +kernel) : E.Named nm (lin l) := ⟨l, h, rfl⟩
theorem hyp : Hyp E 5 := Table.hyp
theorem z_dead : Dead E z := dead (l := [0]) (by decide +kernel)

/-! ### The chain -/
theorem vt {p a b r} (h : E.Hs .node [a, b, z, z] r) (ha : a = z ∨ p a ∧ ∃ l, Call tbl (.x 0) l a)
    (hb : b = z ∨ p b ∧ ∃ l, Call tbl (.x 0) l b) : VT E p r :=
  .node h fun c hc => by
    have one : ∀ a, (a = z ∨ p a ∧ ∃ l, Call tbl (.x 0) l a) → VT E p a := by
      rintro _ (rfl | ⟨a, l, b⟩)
      exacts [.dead z_dead.1 z_dead.2, .leaf a (named b)]
    obtain rfl | rfl | rfl : c = a ∨ c = b ∨ c = z := by simpa using hc
    exacts [one _ ha, one _ hb, one _ (Or.inl rfl)]
theorem vt_empty {p} : VT E p rz := vt (by decide +kernel) (Or.inl rfl) (Or.inl rfl)

def roots (i : Nat) (r : Fp) (j : Nat) : Fp := if j = i then r else rz
def tick : Nat → Tick Fp
  | 0 => .ep 0 (roots 0 rz) 80
  | 1 => .st 0 nmA 61 [cmA, cmX]
  | 2 => .ep 0 (roots 1 rA) 81
  | 3 => .st 0 nmB 62 [cmY]
  | 4 => .ep 1 (roots 0 rAB) 82
  | 5 => .st 1 nmC 63 [cmB, cmZ]
  | 6 => .ep 2 (roots 0 rC) 83
  | 7 => .st 2 nmD 64 [cmX]
  | 8 => .ep 3 (roots 0 rD) 84
  | 9 => .ep 3 (roots 0 rD) 85
  | 10 => .ep 3 (roots 0 rD) 86
  | 11 => .st 4 nmE 65 [nA4, nB4, cmO, cmF]
  | _ => .ep 3 ([rD, rz, rE].getD · 0) 87
def side : Nat → Nat → Fp
  | 0, k => if k ≤ 1 then op0 else if k ≤ 3 then cA else cB
  | 1, k => if k ≤ 5 then op1 else cC
  | 2, k => if k ≤ 7 then op2 else cD
  | _, _ => 0
theorem T0_gen (l) : ¬ E.Hs .ec l T0 := no_row (by decide +kernel) l
theorem vtA {p : Fp → Prop} (a : p nmA) : VT E p rA :=
  vt (by decide +kernel) (Or.inr ⟨a, [cmA, cmX], by decide +kernel⟩) (Or.inl rfl)
theorem vtAB {p : Fp → Prop} (a : p nmA) (b : p nmB) : VT E p rAB :=
  vt (by decide +kernel) (Or.inr ⟨a, [cmA, cmX], by decide +kernel⟩) (Or.inr ⟨b, [cmY], by decide +kernel⟩)
theorem vtC {p : Fp → Prop} (a : p nmC) : VT E p rC :=
  vt (by decide +kernel) (Or.inr ⟨a, [cmB, cmZ], by decide +kernel⟩) (Or.inl rfl)
theorem vtD {p : Fp → Prop} (a : p nmD) : VT E p rD :=
  vt (by decide +kernel) (Or.inr ⟨a, [cmX], by decide +kernel⟩) (Or.inl rfl)
theorem vtE {p : Fp → Prop} (a : p nmE) : VT E p rE :=
  vt (by decide +kernel) (Or.inr ⟨a, [nA4, nB4, cmO, cmF], by decide +kernel⟩) (Or.inl rfl)

noncomputable def K : Chain E where
  len := 13
  tick := tick
  anc := fun k => [b0, b1, b1, b2, b2, b3, b3, b4, b4, b5, b6, b7, b7].getD k b8
  side := side
  T := fun j => [T0, T1, T2].getD j T3
  Tg := Tg
  cl := fun k j => j < 3 ∧ k = 2 * j + 4
  gen := no_row (by decide +kernel)
  genT := no_row (by decide +kernel)
  linkS := by
    intro k e nm lh c hk ht
    interval_cases k <;> cases ht <;> exact ⟨rfl, by norm_num, named⟩
  linkE := by
    intro k n r w hk ht
    have cl : ∀ k i, i < 4 → 2 * i + 2 ≤ k ∨ i = 0 → (∀ l, ¬ E.Hs .ec l ([T0, T1, T2].getD i T3)) ∨
        ∃ k' j', k' ≤ k ∧ i = j' + 1 ∧ j' < 3 ∧ k' = 2 * j' + 4 := by
      rintro k (_ | j) a b
      · exact Or.inl T0_gen
      · exact Or.inr ⟨_, j, by omega, rfl, by omega, rfl⟩
    interval_cases k <;> cases ht <;>
      refine ⟨by decide +kernel, fun i hi => cl _ i (by omega) (by omega), fun i hi => ?_⟩ <;>
      interval_cases i <;> first
        | exact vt_empty
        | exact vtA ⟨1, 0, _, _, by norm_num, rfl, rfl⟩
        | exact vtAB ⟨1, 0, _, _, by norm_num, rfl, rfl⟩ ⟨3, 0, _, _, by norm_num, rfl, rfl⟩
        | exact vtC ⟨5, 1, _, _, by norm_num, rfl, rfl⟩
        | exact vtD ⟨7, 2, _, _, by norm_num, rfl, rfl⟩
        | exact vtE ⟨11, 4, _, _, by norm_num, rfl, rfl⟩
  close := by
    rintro k j ⟨hj, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    interval_cases j
    · exact ⟨⟨lf0, 71, rAB, by decide +kernel, by decide +kernel,
        vtAB ⟨1, _, _, by norm_num, rfl⟩ ⟨3, _, _, by norm_num, rfl⟩⟩, by decide +kernel⟩
    · exact ⟨⟨lf1, 72, rC, by decide +kernel, by decide +kernel, vtC ⟨5, _, _, by norm_num, rfl⟩⟩,
        by decide +kernel⟩
    · exact ⟨⟨lf2, 73, rD, by decide +kernel, by decide +kernel, vtD ⟨7, _, _, by norm_num, rfl⟩⟩,
        by decide +kernel⟩
  sideS := by
    rintro b j k nm lh c ⟨hj, rfl⟩ hk ht
    interval_cases k <;> cases ht <;> first | omega | exact ⟨by norm_num, by decide +kernel⟩
  sideK := by
    intro j k hk ht
    rcases j with _ | _ | _ | j <;> interval_cases k <;> first | rfl | exact absurd rfl (ht _ _ _)
  order := by
    rintro k (_ | j) ⟨hj, rfl⟩
    · exact Or.inl T0_gen
    · exact Or.inr ⟨_, j, by omega, rfl, by omega, rfl⟩

/-! ### Epoch 0, at offset 9. Its two chunks are routed to depth 2 by the norm identities:
cmA + 9 = 38², cmA + 10 = 5·17², cmX + 9 = 5·4², cmX + 10 = 9², cmY + 9 = 5·72², cmY + 10 = 161². -/
macro "norm_identity" : tactic => `(tactic| (simp only [lin, mul, cmA, cmX, cmY, List.map, List.prod_cons,
  List.prod_nil, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, map_add, map_neg,
  map_ofNat, map_one, map_zero] <;> ring))
theorem colA : Col E 5 0 9 op0 cA 0 0 (lin [cmA, cmX]) := .ingest (lh := 61) (named (nm := nmA)) (by decide +kernel)
theorem colB : Col E 5 0 9 cA cB 0 0 (lin [cmY]) := .ingest (lh := 62) (named (nm := nmB)) (by decide +kernel)
/-- each chunk is split by itself, and the sides of class 0 are multiplied -/
theorem low : Col E 5 0 9 op0 cB 1 0 (lin [cmA]) := by
  have a := colA.split (S := lin [cmA]) 0 false (by simp) (by norm_num)
    (Or.inr ⟨lin [cmX], by norm_identity, Or.inl ⟨-5, C 20, 1, by decide +kernel, by norm_identity⟩⟩)
  have b := colB.split (S := 1) 0 false (by simp) (by norm_num)
    (Or.inr ⟨lin [cmY], one_mul _, Or.inr ⟨C 360, C (-5), by norm_identity⟩⟩)
  simpa using (a.emptyOf.merge a).merge b
/-- the chunks are multiplied first, and then split -/
theorem high : Col E 5 0 9 op0 cB 1 1 (lin [cmX, cmY]) := by
  have a := (Col.empty.merge colA).adv (lh := 62) (b' := cB) (named (l := [cmY]) (nm := nmB)) (by decide +kernel)
  simpa using a.split (S := lin [cmX, cmY]) 0 true (by simp) (by norm_num)
    (Or.inr ⟨lin [cmA], by norm_identity, Or.inl ⟨-1, C 38, 1, by decide +kernel, by norm_identity⟩⟩)
theorem tree0 : Tree E 5 0 T0 T1 9 0 0 tr0 0 := by
  have a : Tree E 5 0 T0 T1 9 1 0 n1 nLo := .store (bh := lf0) (S0 := lin []) (S1 := lin [cmA]) 1 low (by simp)
    (by norm_num) (Or.inr ⟨lin [cmA], by norm_identity, Or.inl ⟨-5, C 85, 1, by decide +kernel, by norm_identity⟩⟩)
    (Or.inl rfl) named named (by decide +kernel) (by decide +kernel) ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩
  have b : Tree E 5 0 T0 T1 9 1 1 nHi n1 := .store (bh := lf0) (S0 := lin [cmX, cmY]) (S1 := lin []) 1 high
    (by simp) (by norm_num) (Or.inl rfl) (Or.inr ⟨lin [cmX, cmY], by norm_identity,
      Or.inl ⟨1, C 1449 + (X + C 10), C 170, one_ne_zero, by norm_identity⟩⟩)
    named named (by decide +kernel) (by decide +kernel) ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩
  simpa using Tree.join2 (X := tr0) (Y := 0) 0 0 a b (by simp) (by norm_num) (by norm_num) (by simp) (by simp)
    ⟨by simp, fun _ => by decide +kernel⟩

/-! ### Epochs 1 and 2, at offset 0: trees with one side only -/
theorem tree1 : Tree E 5 1 T1 T2 0 0 0 tr1 0 := by
  have c : Col E 5 1 0 op1 cC 0 0 (lin [cmB, cmZ]) := .ingest (lh := 63) (named (nm := nmC)) (by decide +kernel)
  have a : Tree E 5 1 T1 T2 0 _ _ nmC nmC := .store (bh := lf1) 1
    (c.split 0 false (by simp) (by norm_num) (Or.inl rfl)) (by simp) (by norm_num) (Or.inl rfl) (Or.inl rfl)
    named named (by decide +kernel) (by decide +kernel) ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩
  simpa using Tree.joinL (X := tr1) (Y := 0) 0 0 z_dead a (by simp) (by norm_num) (by norm_num) (by simp)
    ⟨by simp, fun _ => by decide +kernel⟩
theorem tree2 : Tree E 5 2 T2 T3 0 0 0 tr2 0 := by
  have c : Col E 5 2 0 op2 cD 0 0 (lin [cmX]) := .ingest (lh := 64) (named (nm := nmD)) (by decide +kernel)
  have a : Tree E 5 2 T2 T3 0 _ _ sub2 0 := .store (bh := lf2) (n0 := nmD) (n1 := nmD) 2
    ((c.split 0 true (by simp) (by norm_num) (Or.inl rfl)).split 1 true (by simp) (by norm_num) (Or.inl rfl))
    (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) named named (by decide +kernel) (by decide +kernel)
    ⟨by simp, fun _ => by decide +kernel⟩
  have b := Tree.joinH (X := z) (Y := sub2) 1 1 z_dead a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩
  simpa using Tree.joinH (X := tr2) (Y := 0) 0 0 z_dead b (by simp) (by norm_num) (by norm_num) (by simp)
    ⟨by simp, fun _ => by decide +kernel⟩

/-- the classes β of x at offset R, shown by the square roots s -/
theorem classes {x R : Fp} (β : List Bool) (s : List Fp)
    (h : ∀ i < β.length, s.getD i 0 * s.getD i 0 * (x + R + (i : Fp)) = mul 5 (β.getD i false)) :
    Mt 5 x R (β.getD · false) β.length := fun i hi => ⟨_, h i hi⟩

theorem exclA0 : Excl E 5 0 T0 T1 nA0 :=
  ⟨9, 0, tr0, 0, _, 2, nHi, _, tree0, .down (c0 := n1) (c1 := nLo) (c2 := nHi) (c3 := n1) (by decide +kernel) .stop,
    named (l := [cmX, cmY]), classes [true, false]
      [27625212108413542300848385923116032181530158802426326594760801134603509443876,
       8965519633634602817972448969553388165735226839997188840362765484109192319103] (by decide +kernel),
    fun e => absurd (lin_root.mp e) (by decide +kernel)⟩
theorem excl1 {e x b} (he : e = 1) (m : Mt 5 x 0 ([false, b].getD · false) 2) (hx : x ∉ [cmB, cmZ]) :
    Excl E 5 e T1 T2 x :=
  he ▸ ⟨0, 0, tr1, 0, _, 2, nmC, _, tree1, .down (c0 := nmC) (c1 := nmC) (c2 := z) (c3 := z) (by decide +kernel)
    (by cases b <;> exact .stop), named (l := [cmB, cmZ]), m, fun e => hx (lin_root.mp e)⟩
theorem excl2 {e x b b'} (he : e = 2) (m : Mt 5 x 0 ([true, true, b, b'].getD · false) 4) (hx : x ∉ [cmX]) :
    Excl E 5 e T2 T3 x :=
  he ▸ ⟨0, 0, tr2, 0, _, 4, nmD, _, tree2, .down (c0 := z) (c1 := z) (c2 := z) (c3 := sub2) (by decide +kernel)
    (.down (X := sub2) (c0 := nmD) (c1 := nmD) (c2 := nmD) (c3 := nmD) (by decide +kernel)
      (by cases b <;> cases b' <;> exact .stop)), named (l := [cmX]), m, fun e => hx (lin_root.mp e)⟩

/-! ### The two notes. The first is shown in a bucket and synced by two segments. The second is shown in a
chunk and synced by one. -/
def noteA : Note Fp := ⟨31, 21, akP, 23, psA, owP, pkP, cmA, mkA, 700, 0⟩
def noteB : Note Fp := ⟨34, 22, akR, 24, psB, owR, pkR, cmB, mkB, 500, 1⟩
theorem syncA : NoteD E 5 cmA mkA 0 true (0 + 1 + 1 + 1) T3 0 0 0 [] := by
  have s1 := (Seg.init exclA0).ext (excl1 (x := nA1) (by norm_num) (classes [false, false]
    [15822341707341338357917537490404595698041021768987664020979470002332259051372,
     9464516048487608351956665860407258973975150330732525070191550240475141774112] (by decide +kernel))
    (by decide +kernel))
  have s2 := Seg.init (excl2 (e := 0 + 1 + 1) (x := nA2) (by norm_num) (classes [true, true, false, true]
    [17422461340688352872767243384409847421503897353659915707563694084939709357100,
     23201704386275454425136508162814502750683932439892242324831170483301147335580,
     27775324404213287325608747095443843439491846162885451237096679156146715298845,
     21742316032183769900400884585104457534651402344110999695544375306187153969891] (by decide +kernel))
    (by decide +kernel))
  have i : Incl E 5 0 T1 cmA := Or.inl ⟨T0, 9, 0, tr0, 0, ([false, true].getD · false), 2, nLo, _, tree0,
    .down (c0 := n1) (c1 := nLo) (c2 := nHi) (c3 := n1) (by decide +kernel) .stop, named (l := [cmA]),
    lin_root.mpr (by simp)⟩
  have a := (((NoteD.old (mk := mkA) (tch := chA) 0 s1 i (by simp) (by norm_num) (by decide +kernel)).link 0
    (by simp) (by norm_num)).link 1 (by simp) (by norm_num)).fin (by decide +kernel)
  exact ((a.start (tch := chA') 2 s2 (by norm_num) (by norm_num) (by decide +kernel)).link 2 (by norm_num)
    (by norm_num)).fin (by decide +kernel)
theorem syncB : NoteD E 5 cmB mkB 1 true (1 + 1 + 1) T3 0 0 0 [] := by
  have s := (Seg.init (excl1 (x := nB1) rfl (classes [false, true]
    [11665789525260996953364725684748271658693084074553343149346157903094397221864,
     3967930331640083745741931783045721052722749498702770768055565503211421952305] (by decide +kernel))
    (by decide +kernel))).ext (excl2 (x := nB2) (by norm_num) (classes [true, true, true, false]
    [21742316032183769900400884585104457534651402344110999695544375306187153969891,
     16058524877243958086733805550741455705562608332961335327811939130648091512929,
     16109744053226709530505292722929406269794488011321911951440365497280886863963,
     26787831636417779547997785986742285539920913291849163666590408254393994954493] (by decide +kernel))
    (by decide +kernel))
  have i : Incl E 5 1 T2 cmB := Or.inr ⟨T1, cC, lf1, 72, rC, nmC, _, by decide +kernel, by decide +kernel,
    .down (l := [nmC, z, z, z]) (c := nmC) (by decide +kernel) (by simp) .stop, named (l := [cmB, cmZ]),
    lin_root.mpr (by simp)⟩
  exact (((NoteD.old (mk := mkB) (tch := chB) 1 s i (by simp) (by norm_num) (by decide +kernel)).link 1
    (by simp) (by norm_num)).link 2 (by norm_num) (by norm_num)).fin (by decide +kernel)

theorem spendA : OldSpend E 5 b5 dA := by
  refine ⟨0, _, T3, T3, T2, b4, 3, _, _, 16447, _, 4, 0, _, [rD, rz, rz, 84], noteA,
    ⟨aA, nA4, nA5, 16575, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, syncA, ?_, Or.inl rfl,
    ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem spendB : OldSpend E 5 b5 dB := by
  refine ⟨1, _, T3, T3, T2, b4, 3, _, _, 16447, _, 3, 0, _, [rD, rz, rz, 84], noteB,
    ⟨aB, nB4, nB5, 16575, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, syncB, ?_, Or.inl rfl,
    ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem out : FreeStep E dO := by
  refine .out ⟨aO, cmO, pad, 16447, akQ, 900, ?_, 42, 42, 36, 98, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem fee : FreeStep E rf := by
  refine .fee ⟨aF, cmF, 16447, akQ, 1, 2, 300, ?_, 43, 37, pkP, fo, ⟨128, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-! ### The bundle root, from two parts and one pair pad -/
def L (i : Nat) : Fp := [aA, aB, aO, aF].getD i 0
def opn (i : Nat) : Opn Fp :=
  [⟨.sp, th, mkA, akP, 700⟩, ⟨.sp, th, mkB, akR, 500⟩, ⟨.ou, 42, cmO, akQ, 900⟩].getD i ⟨.fs, 43, fo, akQ, 300⟩
theorem dch : E.DCh 0 L 2 D2 := .succ (d := D1) (.succ .zero (by decide +kernel)) (by decide +kernel)
theorem sig {ak m kr kn kd uw} (h1 : E.Hs .pol [1, 1, kr, uw] ak) (h2 : E.Hs .kn [kn, 0, 0, 0] kr)
    (h3 : E.Hs .kn [kd, 0, 0, 0] kn) (h4 : kd ≠ 0) (h5 : E.Sig 1 kd ak m) : E.SigStep ak m 1 0 :=
  ⟨1, kr, uw, kd, by norm_num, h1, h4, ⟨_, _, h2, h3, rfl⟩, h5⟩
theorem ok1 : E.OKd msg1 [akP] akQ 0 1 := by
  have a := Env.OKd.start (l := []) (sig (ak := akP) (m := msg1) (kr := krP) (kn := knP) (kd := kdP) (uw := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) List.mem_cons_self) (by simp)
  rw [sub_self] at a
  simpa using a.next (l' := [akP]) (sig (ak := akQ) (kr := krP) (kn := knP) (kd := kdP) (uw := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
theorem ok2 : E.OKd msg2 [] akR 0 1 := by
  simpa using Env.OKd.start (l := []) (sig (ak := akR) (m := msg2) (kr := krR) (kn := knR) (kd := kdR) (uw := 9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by simp)
theorem part {msg l ak mask cnt val} (b : Nat → Bool) (ok : E.OKd msg l ak 0 1) (hm : E.Hs .msg [sh, mask, 0, 0] msg)
    (ho : ∀ i < 6, b i = true → E.Opens (L i) (opn i) ∧ (opn i).au ≠ 0 ∧ ((opn i).au = ak ∨ (opn i).au ∈ l))
    (h : mask = ∑ i ∈ range 6, bitF (b i) * 2^i ∧ cnt = ∑ i ∈ range 6, bitF (b i) ∧
      val = ∑ i ∈ range 6, bitF (b i) * (opn i).val) : E.PC sh ((4 : Nat) : Fp) D2 mask cnt val := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine .fin (k := 2) (pw := 64) (dl := 2) (L := L) (b := b) (o := opn) ok hm ?_ (by norm_num) (by norm_num)
    (by norm_num)
  convert ((Env.PO.zero (E := E) (L := L) (b := b) (o := opn)
    (ok := fun au => au ≠ 0 ∧ (au = ak ∨ au ∈ l))).link (d' := D1) (by decide +kernel)
    fun r hr => ho (3 * 0 + r) (by omega)).link (d' := D2) (by decide +kernel)
    fun r hr => ho (3 * (0 + 1) + r) (by omega) using 1 <;>
  simp -failIfUnchanged only [sum_range_succ, sum_range_zero] <;> ring
theorem bundle : FreeStep E rb := by
  have sc : E.Hs (.x 2) [sh, 0, 0] scope := by decide +kernel
  have e1 : E.Ends scope {(tag, 77)} := fun x hx => by
    rw [Multiset.mem_singleton.1 hx]; exact ⟨44, by decide +kernel⟩
  have e0 : E.Ends scope 0 := fun x hx => by simp at hx
  have p1 := Env.PP.leaf (pd := true) sc (part (mask := 13) (cnt := 3) (val := -500) (· ∈ [0, 2, 3]) ok1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) e0 e1 ⟨rfl, rfl⟩
  have p2 := Env.PP.leaf (pd := true) sc (part (mask := 2) (cnt := 1) (val := 500) (· = 1) ok2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) e1 e0 ⟨rfl, rfl⟩
  have p3 := (p1.two (c := 4) (pd := true) p2 (by norm_num) (by norm_num) e0 e0 ⟨rfl, rfl⟩).one (pd := false)
    (lo := 1) (hi := X - C tag) e0 e0 (by simp [OutP, eff, tagP, prodR])
  refine .close (n := 4) (D := D2) (val := 0) (lo := 1) (hi := X - C tag) (by norm_num) ?_ sc (by decide +kernel)
  convert p3 using 1 <;> norm_num [padS]

/-! ### The stamp. The actions are proved at b5, lifted to b6 before the flush and to b7 after it. The bundle
root is cut out of an anchored stamp, and the fee root is kept by an unmerge. -/
theorem stamp : Stamp E 5 b7 (lin [dA, dB, dO] * ((X - C rb) * lin [rf])) := by
  have t56 : E.Hs .ep [b5, 3, T3, T2, rD, rz, rz, 85] b6 := by decide +kernel
  have t67 : E.Hs .ep [b6, 3, T3, T2, rD, rz, rz, 86] b7 := by decide +kernel
  have a1 : Acts E 5 b5 [dA] := .base fun r hr =>
    List.mem_singleton.1 hr ▸ Or.inr (Or.inr ⟨by decide +kernel, Or.inl spendA⟩)
  have a2 : Acts E 5 b5 [dA, dB, dO] := a1.ext (by simp) fun r hr => by
    obtain rfl | rfl | rfl : r = dA ∨ r = dB ∨ r = dO := by simpa using hr
    exacts [Or.inr (Or.inl List.mem_cons_self), Or.inr (Or.inr (Or.inr ⟨by decide +kernel, Or.inl spendB⟩)),
      Or.inr (Or.inr (Or.inl out))]
  have a3 := a2.lift (e := b6) ⟨_, _, (Stretch.base.tick t56).thin (one_dvd _), by simp⟩ (by decide +kernel)
  have s1 := Stamp.flush (l := [dA, dB, dO]) a3 fun r hr =>
    ⟨hr, fun e => (by decide +kernel : 0 ∉ [dA, dB, dO]) (e ▸ hr)⟩
  have s2 := s1.lift (e := b7) ⟨b5, X - C b6, (Stretch.base.tick t56).stretchJoin (Stretch.base.tick t67)
    (Dvd.intro_left _ rfl |>.mul_right _), by simp⟩ (by decide +kernel)
  have f : Stamp E 5 b5 (lin [rf, rb]) := .free fun r hr => by
    rcases List.mem_pair.mp hr with rfl | rfl
    exacts [fee, bundle]
  have u1 := f.unanchor (r := rb) (l := [sh, D2, 0, 4]) (lin_root.mpr (by simp)) (Or.inl rfl) (by decide +kernel)
  have u2 := (f.unmerge (S3 := lin [rf]) (lin_append [rf] [rb])).lift (e := b7) (K.lifts (P := 9) (P' := 11)
    (by norm_num) (by decide)) (by decide +kernel)
  exact s2.merge (u1.merge (a := b7) u2 (by simp) (by simp)) (by simp) (by simp)
theorem covers {r} (hr : r ∈ [dA, dB, dO] ∨ r = rb ∨ r = rf := by simp) : K.Covers 5 11 r :=
  ⟨b7, _, stamp, ⟨by decide, rfl⟩, by
    simpa only [eval_mul, mul_eq_zero, lin_root, eval_sub, eval_X, eval_C, sub_eq_zero, List.mem_singleton]⟩

/-! ### New notes of open epochs: the first note could have been spent in epoch 0, and the change can be spent
in epoch 4 while epoch 3 is open. -/
def noteF : Note Fp := ⟨37, 21, akP, 23, aF, owP, pkP, cmF, mkF, 299, 4⟩
theorem covers_new {a r P} (h : NewSpend E a r) (ha : a ≠ 0) (hr : r ≠ 0) (hP : K.At a P) : K.Covers 5 P r :=
  ⟨a, _, .flush (l := [r]) (.base (rs := [r]) fun _ m => List.mem_singleton.1 m ▸ Or.inr (Or.inr ⟨ha, Or.inr h⟩))
    fun _ m => ⟨m, List.mem_singleton.1 m ▸ hr⟩, hP, lin_root.mpr List.mem_cons_self⟩
theorem early : K.Covers 5 3 dA0 := by
  refine covers_new (a := b2) ⟨0, b1, 0, T0, Tg, 81, nmA, roots 1 rA, _, 191, 1, noteA,
    ⟨aA, nA0, nA1, 16575, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, named (l := [cmA, cmX]),
    lin_root.mpr List.mem_cons_self, ?_, ?_, ?_, .down (l := [nmA, z, z, z]) (c := nmA) ?_ (by simp) .stop,
    Or.inl ?_⟩ ?_ ?_ ⟨by decide, rfl⟩ <;> decide +kernel
theorem ahead : K.Covers 5 13 dC := by
  refine covers_new (a := b8) ⟨4, b7, 3, T3, T2, 87, nmE, ([rD, rz, rE].getD · 0), _, 16511, 2, noteF,
    ⟨aC, nF4, nF5, 16575, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    named (l := [nA4, nB4, cmO, cmF]), lin_root.mpr (by simp [noteF]), ?_, ?_, ?_,
    .down (l := [nmE, z, z, z]) (c := nmE) ?_ (by simp) .stop, Or.inl ?_⟩ ?_ ?_ ⟨by decide, rfl⟩ <;> decide +kernel

/-! ### The ledger. The model does not tie a mint to its height, so the commitment cmX can be minted again
at height 8192, the first at which the window has released it. -/
def mint (cm : Fp) (v : Int) (t : Nat) : Bun Fp := ⟨true, 0, L, L, L, cm, 0, 0, t, t, -v⟩
def pay : Bun Fp := ⟨false, 3, L, fun i => [nA4, nB4, cmO].getD i 0, fun i => [nA5, nB5, pad].getD i 0,
  cmF, sh, 1, 16447, 16380, 0⟩
def B (k : Nat) : Bun Fp := [mint cmA 700 100, mint cmX 10 100, mint cmY 20 200, mint cmB 500 4200,
  mint cmZ 30 4200, mint cmX 10 8192].getD k pay
theorem B_n (k) : (B k).n ≤ 3 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [B, mint, pay]
set_option synthInstance.maxSize 4000 in
theorem fwd_fresh : ∀ k < 7, ∀ i < 4, ∀ k' < 7, ∀ i' < 4, i ≤ (B k).n → i' ≤ (B k').n → Lt2 k i k' i' →
    (B k').t < ((B k).x / 4096 + 2) * 4096 →
    (B k').base i' ≠ (B k).fwd i ∧ (B k').fwd i' ≠ (B k).fwd i := by decide +kernel
set_option synthInstance.maxSize 1000 in
theorem bw_fresh : ∀ k < 7, ∀ i < 4, ∀ k' < 7, ∀ i' < 4, i < (B k).n → i' < (B k').n →
    (B k').tg1 i' ≠ (B k).tg0 i := by decide +kernel

noncomputable def A : Accepted K 5 where
  N := 7
  B := B
  G := 128
  Anc := fun k P => k = 6 ∧ P = 11
  G_le := by decide
  n_le := by decide +kernel
  x_lt := by decide +kernel
  live := by decide +kernel
  mono := fun k k' a b => (by decide +kernel : ∀ k' < 7, ∀ k < 7, k ≤ k' → (B k).t ≤ (B k').t) k' b k (by omega) a
  fee_le := by decide +kernel
  vbal_le := by decide +kernel
  rootD := fun k i hk hi => by
    interval_cases k
    iterate 6 cases hi
    have : i < 3 := hi
    interval_cases i
    · exact ⟨dA, 11, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
    · exact ⟨dB, 11, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
    · exact ⟨dO, 11, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
  rootF := fun k hk hm => by
    interval_cases k
    iterate 6 cases hm
    exact ⟨rf, 11, by decide +kernel, covers⟩
  rootB := fun k hk hm => by
    interval_cases k
    iterate 6 cases hm
    exact ⟨D2, rb, 11, dch, by decide +kernel, covers⟩
  mintOK := fun k hk hm => by
    interval_cases k
    · refine ⟨rfl, 31, pkP, psA, [0], 700, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 32, 99, psX, [1], 10, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 33, 99, psY, [2], 20, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 34, pkR, psB, [3], 500, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 35, 99, psZ, [4], 30, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 32, 99, psX, [1], 10, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · cases hm
  fwdW := fun k i k' i' hk hi hi' c w => fwd_fresh k (by unfold Lt2 at c; omega)
      i (by have := B_n k; omega) k' hk i' (by have := B_n k'; omega) hi hi' c w
  baseW := fun k i k' i' hk hi hi' c _ => bw_fresh k (by unfold Lt2 at c; omega)
      i (by have := B_n k; omega) k' hk i' (by have := B_n k'; omega) hi hi'

def occ : Nat → List (Nat × Nat)
  | 1 => [(0, 0), (1, 0)] | 3 => [(2, 0)] | 5 => [(3, 0), (4, 0)] | 7 => [(5, 0)]
  | 11 => [(6, 0), (6, 1), (6, 2), (6, 3)] | _ => []
noncomputable def φ : Filing K (A.ledger hyp) where
  occ := occ
  cont := by
    intro q j nm lh c hq ht
    have : q < 13 := hq
    show c = (occ q).map (fun o => (B o.1).base o.2) ∧ (occ q).Nodup ∧
      ∀ o ∈ occ q, o.1 < 7 ∧ o.2 ≤ (B o.1).n ∧ (B o.1).x / 4096 = j
    interval_cases q <;> cases ht <;> decide +kernel
  once := fun q q' o a b c d =>
    (by decide +kernel : ∀ q < 13, ∀ q' < 13, ∀ o ∈ occ q, o ∈ occ q' → q = q') q a q' b o c d
  all := by
    intro k i hk hi
    have hk : k < 7 := hk
    have hi : i ≤ (B k).n := hi
    interval_cases k
    on_goal 7 =>
      have : i ≤ 3 := hi
      exact ⟨11, _, _, _, by decide, rfl, by interval_cases i <;> decide⟩
    all_goals obtain rfl : i = 0 := Nat.le_zero.1 hi
    exacts [⟨1, _, _, _, by decide, rfl, by decide⟩, ⟨1, _, _, _, by decide, rfl, by decide⟩,
      ⟨3, _, _, _, by decide, rfl, by decide⟩, ⟨5, _, _, _, by decide, rfl, by decide⟩,
      ⟨5, _, _, _, by decide, rfl, by decide⟩, ⟨7, _, _, _, by decide, rfl, by decide⟩]
  before := by
    rintro k P q o _ ⟨rfl, rfl⟩ hq _ ho
    exact (by decide : ∀ q < 11, ∀ o ∈ occ q, o.1 < 6) q hq o ho

/-- The run is accepted and recorded. Its first block hashes two different words T. One commitment is
recorded in epochs 0 and 2. The payment spends notes of epochs 0 and 1, under two accounts, in epoch 4.
Spends of new notes are derivable from the open epochs' trees. -/
theorem long_run : Nonempty (Filing K (A.ledger hyp)) ∧ A.N = 7 ∧ K.Tg ≠ K.T 0 ∧ (∃ r w, K.tick 0 = .ep 0 r w) ∧
    ((A.B 1).base 0 = (A.B 5).base 0 ∧ (A.B 1).x / 4096 = 0 ∧ (A.B 5).t = 2 * 4096) ∧
    ((A.B 6).x / 4096 = 4 ∧ (A.B 6).t / 4096 = 3) ∧
    (E.NoteOK noteA ∧ noteA.cm = (A.B 0).base 0 ∧ noteA.e0 = 0 ∧ E.Nf noteA.mky 4 ((A.B 6).base 0)) ∧
    (E.NoteOK noteB ∧ noteB.cm = (A.B 3).base 0 ∧ noteB.e0 = 1 ∧ E.Nf noteB.mky 4 ((A.B 6).base 1)) ∧
    noteA.ak ≠ noteB.ak ∧ (E.Hs .dg [aA, nA0, nA1, 191] dA0 ∧ K.Covers 5 3 dA0) ∧
    (E.Hs .dg [aC, nF4, nF5, 16511] dC ∧ K.Covers 5 13 dC) :=
  ⟨⟨φ⟩, rfl, by decide +kernel, ⟨_, _, rfl⟩, by decide +kernel, by decide +kernel,
    by unfold Env.NoteOK; decide +kernel, by unfold Env.NoteOK; decide +kernel, by decide +kernel,
    ⟨by decide +kernel, early⟩, by decide +kernel, ahead⟩

end LatticeNode.LongRun
#print axioms LatticeNode.LongRun.long_run
