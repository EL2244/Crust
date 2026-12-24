import Mathlib.Tactic.IntervalCases
import LatticeNode.TableHash
import LatticeNode.Sighash
/-! The hypotheses of the ledger theorems hold together over the design's field, at E = 4096, G = 128 and
routing constant 5. Three notes are minted, and the reference payment (5 + 4 in, 6 out, change 2.99, fee 0.01)
spends one old note and one new note of a 2-of-3 account with one leaked key. The old note's epoch is split
into two buckets by the norm identities. The hash is a table of the calls that this run makes. -/
namespace LatticeNode.Pasta
open Polynomial Finset Table

/-- the sighash of the payment -/
def sh : Fp := 5000
def kd0 : Fp := 1001
def kd1 : Fp := 1002
def kd2 : Fp := 1003
def kn0 : Fp := 1004
def knz : Fp := 1005
def kr : Fp := 1006
def ak : Fp := 1007
def ow : Fp := 1008
def pk : Fp := 1009
def psX : Fp := 1010
def ps1 : Fp := 1011
def ps2 : Fp := 1012
def cmX : Fp := 1991
def cm1 : Fp := 2016
def cm2 : Fp := 1013
def mk1 : Fp := 1014
def mk2 : Fp := 1015
def nf10 : Fp := 3016
def nf12 : Fp := 1016
def nf13 : Fp := 1017
def nf22 : Fp := 1018
def nf23 : Fp := 1019
def th : Fp := 1020
def a1 : Fp := 1021
def a2 : Fp := 1022
def pad : Fp := 1023
def cmB : Fp := 1024
def a3 : Fp := 1025
def fo : Fp := 1026
def aF : Fp := 1027
def cmF : Fp := 1028
def D1 : Fp := 1029
def D2 : Fp := 1030
def msg : Fp := 1031
def d1 : Fp := 1032
def d2 : Fp := 1033
def d3 : Fp := 1034
def rf : Fp := 1035
def rb : Fp := 1036
def nmA : Fp := 1037
def nmB : Fp := 1038
def nmC : Fp := 1039
def n0 : Fp := 1040
def n1 : Fp := 1041
def z : Fp := 1042
def rA : Fp := 1043
def rB : Fp := 1044
def rz : Fp := 1045
def tr : Fp := 1046
def op0 : Fp := 1047
def op1 : Fp := 1048
def c0 : Fp := 1049
def c1 : Fp := 1050
def T0 : Fp := 1051
def lf0 : Fp := 1052
def T1 : Fp := 1053
def lf1 : Fp := 1054
def T2 : Fp := 1055
def anc0 : Fp := 1056
def anc1 : Fp := 1057
def anc2 : Fp := 1058
def tch : Fp := 1059

/-- tag, input, output. Tags x 0, x 1, x 4 and x 5 are names, the empty leaf, the first anchor and the first T. -/
def tbl : List Row := [
  (.kd, [11], kd0),
  (.kd, [12], kd1),
  (.kd, [13], kd2),
  (.kn, [kd0, kd1, kd2, 0], kn0),
  (.kn, [0, 0, 0, 0], knz),
  (.kn, [kn0, knz, knz, knz], kr),
  (.pol, [1, 2, kr, 7], ak),
  (.ow, [ak, 21], ow),
  (.pk, [ow, 22], pk),
  (.mint, [0], psX),
  (.mint, [1], ps1),
  (.mint, [2], ps2),
  (.cm, [31, 99, 100, psX], cmX),
  (.cm, [32, pk, 500, ps1], cm1),
  (.cm, [33, pk, 400, ps2], cm2),
  (.mk, [54, 21, cm1, 0], mk1),
  (.mk, [55, 21, cm2, 1], mk2),
  (.nf 0, [mk1, 0], nf10),
  (.nf 2, [mk1, 0], nf12),
  (.nf 3, [mk1, 0], nf13),
  (.nf 2, [mk2, 0], nf22),
  (.nf 3, [mk2, 0], nf23),
  (.th, [41, 8383], th),
  (.sp, [th, mk1, ak, 500], a1),
  (.sp, [th, mk2, ak, 400], a2),
  (.pad, [42, ak], pad),
  (.cm, [34, 98, 600, pad], cmB),
  (.ou, [42, cmB, ak, 600], a3),
  (.fo, [35, pk, 2, 8383], fo),
  (.fs, [43, fo, ak, 300], aF),
  (.cm, [35, pk, 299, aF], cmF),
  (.D, [0, a1, a2, a3], D1),
  (.D, [D1, aF, 0, 0], D2),
  (.msg, [sh, 15, 0, 0], msg),
  (.dg, [a1, nf12, nf13, 8255], d1),
  (.dg, [a2, nf22, nf23, 8255], d2),
  (.dg, [a3, cmB, pad, 8255], d3),
  (.fee, [aF, 1, cmF, 8255], rf),
  (.bd, [sh, D2, 0, 4], rb),
  (.x 0, [cmX, cm1], nmA),
  (.x 0, [cm2], nmB),
  (.x 0, [nf12, nf22, cmB, cmF], nmC),
  (.x 0, [cm1], n0),
  (.x 0, [cmX], n1),
  (.x 1, [0], z),
  (.node, [nmA, z, z, z], rA),
  (.node, [nmB, z, z, z], rB),
  (.node, [z, z, z, z], rz),
  (.node, [n0, n0, n1, n1], tr),
  (.op, [0], op0),
  (.op, [1], op1),
  (.st, [op0, 0, nmA, 61], c0),
  (.st, [op1, 1, nmB, 62], c1),
  (.x 5, [], T0),
  (.leaf, [71, rA], lf0),
  (.ec, [T0, 0, c0, lf0], T1),
  (.leaf, [72, rB], lf1),
  (.ec, [T1, 1, c1, lf1], T2),
  (.x 4, [], anc0),
  (.ep, [anc0, 1, T1, T0, rA, rz, rz, 81], anc1),
  (.ep, [anc1, 2, T2, T1, rB, rz, rz, 82], anc2),
  (.ch, [nf10, 0, 0, 0], tch)]

theorem outputs_distinct : (tbl.map (·.2.2)).Nodup := by decide +kernel

/-- Valid signatures: anything under the leaked key, and the one message that member 0 signed. -/
def Ver (key : List Fp) (m : Fp) : Prop := key = [13] ∨ (key = [11] ∧ m = msg)

noncomputable def E : Env Fp := env tbl outputs_distinct fun _ d _ m => ∃ key, Call tbl .kd key d ∧ Ver key m

instance (t x y) : Decidable (E.Hs t x y) := inferInstanceAs (Decidable (Call tbl t x y))
instance (a e y) : Decidable (E.Nf a e y) := inferInstanceAs (Decidable (E.Hs _ _ _))
instance (a o) : Decidable (E.Opens a o) := inferInstanceAs (Decidable (E.Hs _ _ _))
instance (k i k' i') : Decidable (Lt2 k i k' i') := by unfold Lt2; infer_instance
theorem named {l nm} (h : Call tbl (.x 0) l nm := by decide +kernel) : E.Named nm (lin l) := ⟨l, h, rfl⟩

theorem hyp : Hyp E 5 := Table.hyp
theorem z_dead : Dead E z := dead (l := [0]) (by decide +kernel)
theorem vt_empty {p} : VT E p rz := .node (l := [z, z, z, z]) (by decide +kernel) fun c hc => by
  obtain rfl : c = z := by simpa using hc
  exact .dead z_dead.1 z_dead.2
theorem vt_one {p nm r l} (h : E.Hs .node [nm, z, z, z] r) (hp : p nm) (hn : E.Named nm (lin l)) : VT E p r :=
  .node h fun c hc => by
    obtain rfl | rfl : c = nm ∨ c = z := by simpa using hc
    · exact .leaf hp hn
    · exact .dead z_dead.1 z_dead.2

/-- chunk of epoch 0, close 0, chunk of epoch 1, close 1, chunk of epoch 2 -/
def tick : Nat → Tick Fp
  | 0 => .st 0 nmA 61 [cmX, cm1]
  | 1 => .ep 1 (fun i => if i = 0 then rA else rz) 81
  | 2 => .st 1 nmB 62 [cm2]
  | 3 => .ep 2 (fun i => if i = 0 then rB else rz) 82
  | _ => .st 2 nmC 63 [nf12, nf22, cmB, cmF]
theorem T0_gen (l) : ¬ E.Hs .ec l T0 := no_row (by decide +kernel) l

noncomputable def K : Chain E where
  len := 5
  tick := tick
  anc := fun k => if k ≤ 1 then anc0 else if k ≤ 3 then anc1 else anc2
  side := fun j k => if j = 0 then (if k = 0 then op0 else c0) else if k ≤ 2 then op1 else if j = 1 then c1 else op1
  T := fun j => if j = 0 then T0 else if j = 1 then T1 else T2
  Tg := T0
  genT := T0_gen
  cl := fun k j => (k = 1 ∧ j = 0) ∨ (k = 3 ∧ j = 1)
  gen := no_row (by decide +kernel)
  linkS := by
    intro k e nm lh c hk ht
    interval_cases k <;> cases ht <;> exact ⟨rfl, by norm_num, named⟩
  linkE := by
    intro k n r w hk ht
    interval_cases k <;> cases ht
    · refine ⟨by decide +kernel, ?_, fun i hi => ?_⟩
      · rintro i (rfl | rfl)
        · exact Or.inr ⟨1, 0, le_rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl T0_gen
      · interval_cases i
        · exact vt_one (l := [cmX, cm1]) (by decide +kernel) ⟨0, 0, _, _, by norm_num, rfl, rfl⟩ named
        · exact vt_empty
        · exact vt_empty
    · refine ⟨by decide +kernel, ?_, fun i hi => ?_⟩
      · rintro i (rfl | rfl)
        · exact Or.inr ⟨3, 1, le_rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨1, 0, by norm_num, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · interval_cases i
        · exact vt_one (l := [cm2]) (by decide +kernel) ⟨2, 1, _, _, by norm_num, rfl, rfl⟩ named
        · exact vt_empty
        · exact vt_empty
  close := by
    rintro k j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by norm_num, by norm_num, ⟨lf0, 71, rA, by decide +kernel, by decide +kernel,
        vt_one (l := [cmX, cm1]) (by decide +kernel) ⟨0, _, _, by norm_num, rfl⟩ named⟩, by decide +kernel⟩
    · exact ⟨by norm_num, by norm_num, ⟨lf1, 72, rB, by decide +kernel, by decide +kernel,
        vt_one (l := [cm2]) (by decide +kernel) ⟨2, _, _, by norm_num, rfl⟩ named⟩, by decide +kernel⟩
  sideS := by
    rintro b j k nm lh c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hk ht <;> interval_cases k <;> cases ht <;>
      exact ⟨by norm_num, by decide +kernel⟩
  sideK := by
    intro j k hk ht
    interval_cases k
    · have : j ≠ 0 := by rintro rfl; exact ht _ _ _ rfl
      simp [this]
    · simp
    · have : j ≠ 1 := by rintro rfl; exact ht _ _ _ rfl
      simp [this]
    · simp
    · simp
  order := by
    rintro k j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl T0_gen
    · exact Or.inr ⟨1, 0, by norm_num, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-! ### Evidence for epoch 0, at offset 9: cm1 + 9 = 45², and 5 (cmX + 9) = 100² -/
theorem tree : Tree E 5 0 T0 T1 9 0 0 tr 0 := by
  refine .store (a := op0) (b := c0) (bh := lf0) (n0 := n0) (n1 := n1) (S0 := lin [cm1]) (S1 := lin [cmX]) 0
    (.ingest (nm := nmA) (lh := 61) (named (l := [cmX, cm1])) (by decide +kernel)) (by simp) (by norm_num)
    (Or.inr ⟨X - C cmX, by simp [lin, mul_comm], Or.inl ⟨-5, C 100, 1, by decide +kernel, ?_⟩⟩)
    (Or.inr ⟨X - C cm1, by simp [lin], Or.inl ⟨-1, C 45, 1, by decide +kernel, ?_⟩⟩)
    named named (by decide +kernel) (by decide +kernel) ⟨by simp, fun _ => by decide +kernel⟩ <;>
  simp only [mul, cmX, cm1, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, add_zero,
    map_neg, map_ofNat, map_one] <;> ring
theorem path : Path E (fun _ => false) 2 n0 0 tr := .down (c0 := n0) (c1 := n0) (c2 := n1) (c3 := n1)
  (by decide +kernel) .stop
theorem excl : Excl E 5 0 T0 T1 nf10 := by
  refine ⟨9, 0, tr, 0, _, 2, n0, _, tree, path, named (l := [cm1]), fun i hi => ?_, fun e => ?_⟩
  · interval_cases i
    · exact ⟨6842259818568684275029194568695194554976722441186187078316559962482719621716, by decide +kernel⟩
    · exact ⟨10405482486090431740612656841421590838247732973465246094405794860262912998182, by decide +kernel⟩
  · exact absurd (lin_root.mp e) (by decide +kernel)
theorem incl : Incl E 5 0 T1 cm1 :=
  Or.inl ⟨T0, 9, 0, tr, 0, _, 2, n0, _, tree, path, named (l := [cm1]), lin_root.mpr (by simp)⟩

def note1 : Note Fp := ⟨32, 21, ak, 22, ps1, ow, pk, cm1, mk1, 500, 0⟩
def note2 : Note Fp := ⟨33, 21, ak, 22, ps2, ow, pk, cm2, mk2, 400, 1⟩
theorem ok1 : E.NoteOK note1 := by unfold Env.NoteOK; decide +kernel
theorem ok2 : E.NoteOK note2 := by unfold Env.NoteOK; decide +kernel

theorem old : OldSpend E 5 anc2 d1 := by
  have nt := NoteD.fin (NoteD.link 0 (NoteD.old (mk := mk1) (tch := tch) 0 (.init excl) incl (by simp) (by norm_num)
    (by decide +kernel)) (by simp) (by norm_num)) (by decide +kernel)
  refine ⟨0, _, T1, T2, T1, anc1, 2, _, _, 8255, _, 2, 0, _, [rB, rz, rz, 82], note1,
    ⟨a1, nf12, nf13, 8383, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, nt, ?_, Or.inr rfl,
    ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem new : NewSpend E anc2 d2 := by
  refine ⟨1, anc1, 2, T2, T1, 82, nmB, fun i => if i = 0 then rB else rz, _, 8255, 0, note2,
    ⟨a2, nf22, nf23, 8383, ?_, ?_, ?_, ?_, ?_, ?_, ⟨th, 41, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, named (l := [cm2]),
    lin_root.mpr (by simp [note2]), ?_, ?_, ?_, .down (l := [nmB, z, z, z]) (c := nmB) ?_ (by simp) .stop,
    Or.inr ?_⟩ <;> decide +kernel
theorem out : FreeStep E d3 := by
  refine .out ⟨a3, cmB, pad, 8255, ak, 600, ?_, 42, 42, 34, 98, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem fee : FreeStep E rf := by
  refine .fee ⟨aF, cmF, 8255, ak, 1, 2, 300, ?_, 43, 35, pk, fo, ⟨128, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-! ### The account and the bundle root -/
def kd (i : Nat) : Fp := [kd0, kd1, kd2].getD i 0
theorem kpath (i : Nat) (hi : i < 16) : E.KPath kr i (kd i) := by
  refine ⟨[kn0, knz, knz, knz], if i < 4 then [kd0, kd1, kd2, 0] else [0, 0, 0, 0], ?_, ?_, ?_⟩ <;>
    revert i <;> decide +kernel
def L (i : Nat) : Fp := [a1, a2, a3, aF].getD i 0
def opn (i : Nat) : Opn Fp :=
  [⟨.sp, th, mk1, ak, 500⟩, ⟨.sp, th, mk2, ak, 400⟩, ⟨.ou, 42, cmB, ak, 600⟩].getD i ⟨.fs, 43, fo, ak, 300⟩
theorem dch : E.DCh 0 L 2 D2 := .succ (d := D1) (.succ .zero (by decide +kernel)) (by decide +kernel)
theorem bundle : FreeStep E rb := by
  have s0 := Env.OKd.start (E := E) (msg := msg) (l := []) (ak := ak) (t := 2) (i := 0)
    ⟨1, kr, 7, kd 0, by norm_num, by decide +kernel, by decide +kernel, kpath 0 (by norm_num),
      [11], by decide +kernel, Or.inr ⟨rfl, rfl⟩⟩ (by simp)
  have s2 := s0.more (t := 2) (i := 2)
    ⟨1, kr, 7, kd 2, by norm_num, by decide +kernel, by decide +kernel, kpath 2 (by norm_num),
      [13], by decide +kernel, Or.inl rfl⟩ (by norm_num)
  rw [show (2 : Fp) - 1 - 1 = 0 by norm_num] at s2
  refine .join (n := 4) (o := opn) (m := sh) (com := 0) (flo := 0) (by norm_num) s2 ?_ dch ?_ ?_ <;>
    decide +kernel

theorem stamp : Stamp E 5 anc2 (lin [d1, d2] * lin [d3, rf, rb]) := by
  refine .merge (a1 := anc2) (a2 := 0)
    (.flush (.base (rs := [d1, d2]) fun r hr => Or.inr (Or.inr ⟨by decide +kernel, ?_⟩)) fun r hr => ⟨hr, ?_⟩)
    (.free fun r hr => ?_) (by simp) (by simp)
  · rcases List.mem_pair.mp hr with rfl | rfl
    exacts [Or.inl old, Or.inr new]
  · rcases List.mem_pair.mp hr with rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [out, fee, bundle]
theorem covers {r} (hr : r ∈ [d1, d2] ∨ r ∈ [d3, rf, rb] := by simp) : K.Covers 5 4 r :=
  ⟨anc2, _, stamp, ⟨by decide, rfl⟩, by rwa [eval_mul, mul_eq_zero, lin_root, lin_root]⟩

/-! ### The ledger -/
def mint (cm : Fp) (v : Int) (t : Nat) : Bun Fp := ⟨true, 0, L, L, L, cm, 0, 0, t, t, -v⟩
def pay : Bun Fp := ⟨false, 3, L, fun i => [nf12, nf22, cmB].getD i 0, fun i => [nf13, nf23, pad].getD i 0,
  cmF, sh, 1, 8255, 8200, 0⟩
def B (k : Nat) : Bun Fp := [mint cmX 100 100, mint cm1 500 100, mint cm2 400 5000].getD k pay
theorem B_n (k) : (B k).n ≤ 3 := by
  rcases k with _ | _ | _ | k <;> simp [B, mint, pay]
set_option synthInstance.maxSize 1000 in
theorem fwd_fresh : ∀ k < 4, ∀ i < 4, ∀ k' < 4, ∀ i' < 4, i ≤ (B k).n → i' ≤ (B k').n → Lt2 k i k' i' →
    (B k').base i' ≠ (B k).fwd i ∧ (B k').fwd i' ≠ (B k).fwd i := by decide +kernel
set_option synthInstance.maxSize 1000 in
theorem bw_fresh : ∀ k < 4, ∀ i < 4, ∀ k' < 4, ∀ i' < 4, i < (B k).n → i' < (B k').n →
    (B k').tg1 i' ≠ (B k).tg0 i := by decide +kernel

noncomputable def A : Accepted K 5 where
  N := 4
  B := B
  G := 128
  Anc := fun k P => k = 3 ∧ P = 4
  G_le := by decide
  n_le := by decide +kernel
  x_lt := by decide +kernel
  live := by decide +kernel
  mono := fun k k' a b => (by decide +kernel : ∀ k' < 4, ∀ k < 4, k ≤ k' → (B k).t ≤ (B k').t) k' b k (by omega) a
  fee_le := by decide +kernel
  vbal_le := by decide +kernel
  rootD := fun k i hk hi => by
    interval_cases k
    iterate 3 cases hi
    have : i < 3 := hi
    interval_cases i
    · exact ⟨d1, 4, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
    · exact ⟨d2, 4, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
    · exact ⟨d3, 4, ⟨rfl, rfl⟩, by decide +kernel, covers⟩
  rootF := fun k hk hm => by
    interval_cases k
    iterate 3 cases hm
    exact ⟨rf, 4, by decide +kernel, covers⟩
  rootB := fun k hk hm => by
    interval_cases k
    iterate 3 cases hm
    exact ⟨D2, rb, 4, dch, by decide +kernel, covers⟩
  mintOK := fun k hk hm => by
    interval_cases k
    · refine ⟨rfl, 31, 99, psX, [0], 100, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 32, pk, ps1, [1], 500, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨rfl, 33, pk, ps2, [2], 400, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · cases hm
  fwdW := fun k i k' i' hk hi hi' c _ => fwd_fresh k (by unfold Lt2 at c; omega)
      i (by have := B_n k; omega) k' hk i' (by have := B_n k'; omega) hi hi' c
  baseW := fun k i k' i' hk hi hi' c _ => bw_fresh k (by unfold Lt2 at c; omega)
      i (by have := B_n k; omega) k' hk i' (by have := B_n k'; omega) hi hi'

noncomputable abbrev Λ := A.ledger hyp
def occ : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0)] | 2 => [(2, 0)] | 4 => [(3, 0), (3, 1), (3, 2), (3, 3)] | _ => []
noncomputable def φ : Filing K Λ where
  occ := occ
  cont := by
    intro q j nm lh c hq ht
    have : q < 5 := hq
    show c = (occ q).map (fun o => (B o.1).base o.2) ∧ (occ q).Nodup ∧
      ∀ o ∈ occ q, o.1 < 4 ∧ o.2 ≤ (B o.1).n ∧ (B o.1).x / 4096 = j
    interval_cases q <;> cases ht <;> decide +kernel
  once := fun q q' o a b c d =>
    (by decide +kernel : ∀ q < 5, ∀ q' < 5, ∀ o ∈ occ q, o ∈ occ q' → q = q') q a q' b o c d
  all := by
    intro k i hk hi
    have hk : k < 4 := hk
    have hi : i ≤ (B k).n := hi
    interval_cases k
    · obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact ⟨0, _, _, _, by decide, rfl, by decide⟩
    · obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact ⟨0, _, _, _, by decide, rfl, by decide⟩
    · obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact ⟨2, _, _, _, by decide, rfl, by decide⟩
    · have : i ≤ 3 := hi
      exact ⟨4, _, _, _, by decide, rfl, by interval_cases i <;> decide⟩
  before := by
    rintro k P q o _ ⟨rfl, rfl⟩ hq _ ho
    exact (by decide : ∀ q < 4, ∀ o ∈ occ q, o.1 < 3) q hq o ho

/-- The sighash function is called on two bodies: the payment, and the same list with other delivery data. -/
def S : Sighash Fp Nat where
  B2 := fun β => sh + β.rest
  Q := fun β => β = pay.body 0 ∨ β = pay.body 1
  nocoll := by
    rintro _ _ (rfl | rfl) (rfl | rfl) e
    · rfl
    · exact absurd e (by decide +kernel)
    · exact absurd e (by decide +kernel)
    · rfl
theorem bound : Λ.Bound S (fun _ => 0) := by
  intro k hk hm
  have hk : k < 4 := hk
  interval_cases k
  iterate 3 cases hm
  exact ⟨Or.inl rfl, by decide +kernel⟩
def screen : Screen Fp Nat := ⟨pay.body 0, range 4, 0, 0, opn⟩
def account : Account E S ak where
  alg := 1
  t := 2
  n := 3
  pk := fun j => [((11 + j : Nat) : Fp)]
  kd := kd
  pol := ⟨by norm_num, fun i hi => by simp [kd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := [kd0, kd1, kd2]) hi], kr, 7, by decide +kernel, kpath⟩
  digest := by decide +kernel
  distinct := fun i j a b => (by decide +kernel : ∀ i < 3, ∀ j < 3,
    [((11 + i : Nat) : Fp)] = [((11 + j : Nat) : Fp)] → i = j) i a j b
  Ver := Ver
  step := fun _ _ h => h
  leaked := {[13]}
  few := by simp
  shown := fun key σ => (key = [11] ∧ σ = screen) ∨ key = [13]
  euf := by
    rintro j m _ hl (e | ⟨e, rfl⟩)
    · exact absurd (mem_singleton.2 e) hl
    · exact ⟨screen, Or.inl ⟨e, rfl⟩, Or.inl rfl, range_mono (by norm_num), by decide +kernel, by decide +kernel⟩

theorem spent {i c : Nat} {n : Note Fp} (hi : i < 3) (ok : E.NoteOK n) (he : n.e0 < 2)
    (h : E.Hs .sp [th, n.mky, ak, (n.v : Fp)] (L i)) (hc : n.cm = (B c).base 0) (he' : n.e0 = (B c).x / 4096) :
    Λ.Spent 4 ⟨c, 0⟩ := by
  refine ⟨⟨3, i⟩, mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_self 3), mem_range.2 hi⟩, ?_⟩
  rcases Λ.act (k := 3) (i := i) (by decide) hi with ⟨n', s⟩ | ⟨_, _, _, _, _, _, _, _, a, _⟩
  · have o := Sp_ok Λ s
    have s' := s
    obtain ⟨_, _, _, ⟨_, ⟨_, _, _, a⟩, _, _, _, _, _, l⟩, _⟩ := s'
    have e := note_mk o ok (inj4 a h).2.1
    have l : n'.e0 ≤ 2 := l
    exact ⟨n', s, e.1.trans hc, (E.cast32 (by omega) (by omega) e.2).trans he'⟩
  · exact (xtag a h).elim

/-- All hypotheses of the ledger theorems hold together over the design's field and constants. The payment
has four positions and spends a note of epoch 0 and a note of epoch 1 in epoch 2; the pool keeps 9.99.
The tree of epoch 0 has two buckets, one commitment in each. E, K, A, S and account are the objects above. -/
theorem pasta_instance : Hyp E 5 ∧ Nonempty (Filing K Λ) ∧ Λ.Bound S (fun _ => 0) ∧
    E.EL = 4096 ∧ A.G = 128 ∧ A.N = 4 ∧ (A.B 3).n + 1 = 4 ∧ 64 ∣ (A.B 3).x + 1 ∧ Λ.e 3 = 2 ∧
    account.t = 2 ∧ account.n = 3 ∧ account.leaked = {account.pk 2} ∧ (∀ m, account.Ver (account.pk 2) m) ∧
    (∀ k < 3, (A.B k).mint = true) ∧
    (Tree E 5 0 (K.T 0) (K.T 1) 9 0 0 tr 0 ∧ E.Hs .node [n0, n0, n1, n1] tr ∧
      E.Named n0 (lin [(A.B 1).base 0]) ∧ E.Named n1 (lin [(A.B 0).base 0])) ∧
    (E.NoteOK note1 ∧ note1.ak = ak ∧ note1.cm = (A.B 1).base 0 ∧ note1.e0 = 0 ∧ Λ.Spent 4 ⟨1, 0⟩) ∧
    (E.NoteOK note2 ∧ note2.ak = ak ∧ note2.cm = (A.B 2).base 0 ∧ note2.e0 = 1 ∧ Λ.Spent 4 ⟨2, 0⟩) ∧
    Λ.unspent 4 = 999 := by
  refine ⟨hyp, ⟨φ⟩, bound, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl,
    congrArg singleton (by decide +kernel), fun _ => Or.inl (by decide +kernel), by decide +kernel,
    ⟨tree, by decide +kernel, named (l := [cm1]), named (l := [cmX])⟩,
    ⟨ok1, rfl, rfl, rfl, spent (i := 0) (by decide) ok1 (by decide) (by decide +kernel) rfl rfl⟩,
    ⟨ok2, rfl, rfl, rfl, spent (i := 1) (by decide) ok2 (by decide) (by decide +kernel) rfl rfl⟩, ?_⟩
  unfold Ledger.unspent
  rw [← Λ.supply φ.filed (K := 4) le_rfl]
  show -∑ k ∈ range 4, ((B k).vbal + (B k).fee) = 999
  decide +kernel

/-- In this run the conclusion of Theorem A holds for one screen only, although the leaked key's holder
accepts every screen: it names the payment's body, one of its positions, and the opening there. -/
theorem saw_iff (β i o) : account.Saw β i o ↔ β = pay.body 0 ∧ i < 4 ∧ o = opn i := by
  constructor
  · rintro ⟨j, σ, m, _, hl, ⟨_, rfl⟩ | e, _, _, rfl, hi, rfl⟩
    · exact ⟨rfl, mem_range.1 hi, rfl⟩
    · exact absurd (mem_singleton.2 e) hl
  · rintro ⟨rfl, hi, rfl⟩
    exact ⟨0, screen, msg, by decide, by decide +kernel, Or.inl ⟨by decide +kernel, rfl⟩,
      ⟨Or.inl rfl, range_mono (by norm_num), by decide +kernel, by decide +kernel⟩,
      Or.inr ⟨by decide +kernel, rfl⟩, rfl, mem_range.2 hi, rfl⟩

/-- The premises of cases (a) and (b) of Theorem A are met: the payment
publishes both nullifiers of a note, the commitment and pad of an output, and the change commitment. -/
theorem published : (E.Nf mk1 2 nf12 ∧ Λ.Pub 3 0 nf12) ∧ (E.Nf mk1 3 nf13 ∧ Λ.Pub 3 0 nf13) ∧
    (E.OutRel a3 cmB pad ak 600 ∧ Λ.Pub 3 2 cmB ∧ Λ.Pub 3 2 pad) ∧
    (E.FeeRel aF cmF ak 1 2 300 8255 ∧ Λ.Pub 3 3 cmF) ∧ ¬ Λ.Pub 3 0 nf10 := by
  refine ⟨⟨?_, Or.inl rfl⟩, ⟨?_, Or.inr rfl⟩, ⟨⟨42, 42, 34, 98, ?_, ?_, ?_, ?_⟩, Or.inl rfl, Or.inr rfl⟩,
    ⟨⟨43, 35, pk, fo, ⟨128, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, Or.inl rfl⟩, ?_⟩
  on_goal 14 => show ¬ (pay.base 0 = nf10 ∨ pay.fwd 0 = nf10)
  all_goals decide +kernel

end LatticeNode.Pasta
#print axioms LatticeNode.Pasta.saw_iff
#print axioms LatticeNode.Pasta.published
#print axioms LatticeNode.Pasta.pasta_instance
