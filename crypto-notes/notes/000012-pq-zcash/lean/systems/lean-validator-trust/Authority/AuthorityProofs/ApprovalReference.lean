import Authority.AuthorityProofs.ApprovalEquations
import Authority.AuthorityProofs.GroupEquation
import Validator.ValidatorProofs.RefEquation
/-! The approval's reference rows: a file that differs passes at few coins; rows that vanish on calls give the strings of an approval. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace ByteValidator
theorem test_fewA (P : PFile) (fw fa T) (h : P.fixedA fw fa T = true) {x w} (n : ¬ P.agreeA fw fa T x (cut1 w) = true) {i : Fintype Coin} :
    PolyMultLevels.Pr (fun r : Coin => P.agreeA fw fa T (xR r) (cut1 (wR r)) = true) ≤ 1 / 2 ^ 125 := by
  have hx : ∀ l < 2 ^ 19, ∀ z < 64, LowDeg pack 1 (·.1 l z) := fun l a z b => .var ⟨64 * l + z, by omega⟩ fun ω => by
    rw [pack, if_pos (show 64 * l + z < _ by omega)]; exact congrArg₂ ω.1 (show l = (64 * l + z) / 64 by omega) (show z = (64 * l + z) % 64 by omega)
  have hw : ∀ k < 2 ^ 25, LowDeg pack 1 (cut1 ·.2 k) := fun k a => by
    unfold cut1; split
    · exact lowFil.zero
    · exact .var ⟨2 ^ 25 + k, by omega⟩ fun ω => by rw [pack, if_neg (show ¬ 2 ^ 25 + k < _ by omega)]; exact congrArg ω.2 (Nat.add_sub_cancel_left _ _).symm
  have e : ∀ r, pack (xR r, wR r) = r := fun r => funext fun i => by
    have := i.2
    unfold pack xR wR; split <;> refine congrArg r (Fin.ext ?_) <;> simp only [Fin.val_ofNat] <;> omega
  simp only [PFile.fixedA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, d⟩, m⟩, h⟩ := h
  have v := fun i : ℕ => lowFil.mono (P.low hx hw fw i) (show _ ≤ 8 by
    rw [getElem!_def]; cases k : (P.degs fw)[i]?
    exacts [Nat.zero_le _, by simpa using Array.all_eq_true'.1 d _ (Array.mem_of_getElem? k)])
  simp only [PFile.agreeA, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, not_and_or, not_forall] at n ⊢
  obtain ⟨⟨z, j⟩, k, n⟩ | n := n
  · exact (PolyMultLevels.Pr_mono fun r s => s.1 _ k).trans (LowDeg.few (v P.az[j]!) (lowFil.mono (z.low hx hw) (h _ k).2) (ω := (x, w)) n e)
  · exact (PolyMultLevels.Pr_mono fun r s => s.2).trans (LowDeg.few (.lsum _ fun i _ => v P.az[i]!) (lowFil.mono (Ex.low hx hw _) m) (ω := (x, w)) n e)
theorem eqATest : EqATest := fun P fw fa T => by
  rw [Pr_PC]
  by_cases h : P.fixedA fw fa T = true ∧ ¬ P.AgreeA fw fa T
  · obtain ⟨x, n⟩ := not_forall.1 h.2
    obtain ⟨w, n⟩ := not_forall.1 n
    exact (PolyMultLevels.Pr_mono fun r s => (Bool.and_eq_true_iff.1 s.1).2).trans (test_fewA P fw fa T h.1 n)
  · exact (PolyMultLevels.Pr_false fun r s => h ⟨(Bool.and_eq_true_iff.1 s.1).1, s.2⟩).trans_le (by positivity)
namespace ApprovalRefRows
open ReferenceRows
attribute [local irreducible] str
variable {a : ℕ → St} {u W : ℕ → F} {c : ℕ}
variable (a u) in
def Z (e : Ex) : Prop := ∃ W : ℕ → F, (∀ k, W (4 * k + 2) = u k) ∧ e.ev (xOf a) W = 0
theorem ev_a2 {x} (k) : (a2 k).ev x W = W (4 * k + 2) := rfl
theorem ev_a5 {x} (k) : (a5 k).ev x W = W (4 * k + 3) := rfl
theorem ev_pack (s n) {r m o} (e : o = 32 + 2 * r) (h : 4 + (r + m) / 4 < 17 * n + 16) : (pack s r m).ev (xOf a) W = syms (str a s n) o m := by
  rw [pack, ev_sum]
  exact sum_congr rfl fun j l => by
    rw [ev_mul, ev_cst, ev_sy4 _ n (by have := mem_range.1 l; omega), show 32 + 2 * (r + j) = o + 2 * j by omega]
theorem ev_m2 {i} (h : i < 376) : (m2 c i).ev (xOf a) W = kw (str a (c + 291) 44) i := ev_wd _ _ _ (by omega)
theorem ev_fr {i j} (h : i < 376) (l : j < 16) : (fr c i j).ev (xOf a) W = kw (str a (c + 291) 44) i ^ 2 ^ j := by
  rw [fr, ev_wd _ _ 44 (by omega), kw, phi, lin_sum, lin_sum, sum_pow_char_pow, ZF, tab_get _ l]
  refine sum_congr rfl fun b m => ?_
  rw [get_map _ (mem_range.1 m), frob_eq]
  split; exacts [rfl, (zero_pow (by positivity)).symm]
theorem prow_ok {k} {b : Bool} (h : ∀ e ∈ prow c k, Z a u e) : u k = .ofBool b → ∀ i < 8, (a (c + 1))[8 * b.toNat + i]! = (perm (a c))[i]! :=
  ReferenceRows.prow_ok (mem_rng.2 fun i l => List.forall_mem_singleton.2 (by
    rintro _ ⟨⟩
    obtain ⟨W, e, z⟩ := mem_rng.1 h i l _ (.head _)
    exact ⟨fun k => W (k + 2), e, z⟩))
theorem pad_g : ∀ g < 2048, F.ofNat 0x9ff0000100000000 + F.ofNat (g * 2 ^ 36) = ⟨PAD 30 (g * 2 ^ 36 + 2 ^ 32), 0⟩ := by decide +kernel
theorem alg {W : ℕ → ℕ → F} (hW : ∀ j k, W j (4 * k + 2) = u k) (h : ∀ e ∈ checks c, Z a u e)
    (k : ∀ j < 185, (col c j).ev (xOf a) (W j) + (msg c).ev (xOf a) (W j) = 0) : ApAlg u (fun j k => W j (4 * k + 3)) (str a (c + 259) 30)
      (str a (c + 291) 44) (str a (c + 337) 12) fun q => str a (c + 7 * q) 2 := by
  simp only [checks, List.forall_mem_append, List.forall_mem_cons, mem_rng] at h
  obtain ⟨h1, ⟨_, e3, h3⟩, h2⟩ := h
  have sf : ∀ {V : ℕ → F} {o n t}, o + n ≤ 376 → t * n ≤ 16 → 0 < t → (Ex.sum n fun j => fr c (o + j) (t * j)).ev (xOf a) V =
      ∑ j ∈ range n, kw (str a (c + 291) 44) (o + j) ^ 2 ^ (t * j) := fun x y z => (ev_sum _ _).trans (sum_congr rfl fun j l =>
    ev_fr (by have := mem_range.1 l; omega) ((Nat.mul_lt_mul_of_pos_left (mem_range.1 l) z).trans_le y))
  have s1 := fun V o x => @sf V o 16 1 x le_rfl one_pos
  simp only [Nat.one_mul] at s1
  refine ⟨fun s l => ?_, fun s l => ?_, fun s l => ?_, fun z l => ?_, ?_, fun q l e m => ?_⟩
  · obtain ⟨_, -, y⟩ := (h1 s l).1
    rwa [ev_add, ev_m2 (by omega), sf (by omega) le_rfl (by decide)] at y
  · obtain ⟨_, -, y⟩ := (h1 s l).2.1
    rwa [ev_add, ev_m2 (by omega), s1 _ _ (by omega)] at y
  · obtain ⟨_, e, y⟩ := (h1 s l).2.2.1
    rwa [ev_add, ev_add, ev_m2 (by omega), s1 _ _ (by omega), ev_sum, sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by
      rw [ev_mul, ev_a2, e, ev_wd _ _ 30 (by have := mem_range.1 m; omega)]] at y
  · obtain ⟨_, -, y⟩ := (h2 z l).1
    rwa [ev_add, ev_mul, ev_m2 (by omega), ev_sum, ev_sum, sum_congr rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)],
      sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)]] at y
  · rwa [ev_add, ev_add, ev_wd _ _ 12 (by omega), ev_a2, e3, ev_sum, sum_congr rfl fun i m => by
      rw [ev_mul, ev_a2, e3, ev_m2 (by have := mem_range.1 m; omega)]] at h3
  · refine Eq.trans (congrArg₂ _ ?_ ?_) (k (5 * q + e) (by omega))
    · rw [col, apOwn, show (5 * q + e) / 5 = q by omega, show (5 * q + e) % 5 = e by omega]
      split
      · exact (ev_pack _ _ (by omega) (by omega)).symm
      · rw [ev_add, ev_mul, ev_a2, hW, ev_pack _ 2 (o := 318) rfl (by omega), ev_pack _ 2 (o := 302) rfl (by omega)]
    · simp only [msg, ev_add, ev_sum, ev_mul, ev_a5]
      refine congrArg₂ _ (sum_congr rfl fun p _ => sum_congr rfl fun r x => congrArg (· * _) (ev_sy4 _ 2 (by have := mem_range.1 x; omega)).symm)
        (sum_congr rfl fun p _ => sum_congr rfl fun r x => congrArg (· * _) ?_)
      have := mem_range.1 x
      rw [apMsg]
      split_ifs at this ⊢
      exacts [(ev_pack _ _ (by omega) (by omega)).symm, (ev_wd _ _ 12 (by omega)).symm]
end ApprovalRefRows
attribute [local irreducible] ReferenceRows.str
open ReferenceRows in
theorem eqB2 : EqB2 := fun P fw fa T a Kn W w x o u pl fx ag kn rw0 w0 w1 w3 fit low len dg fA aA w2 las al => by
  have f40 : 39 < fa := by
    simp only [PFile.fixedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fx
    exact (fx.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨39, by decide, rfl⟩))).1.1.1
  simp only [PFile.fixedA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at fA
  obtain ⟨⟨⟨⟨⟨nN, -⟩, lk⟩, -⟩, -⟩, fA⟩ := fA
  have aA : ∀ j, 40 ≤ j → P.agreeA fw fa T (xOf a) (W j) = true := fun j l => by
    have := aA (xOf a) (W j)
    rwa [show cut1 (W j) = W j from funext fun k => by
      unfold cut1; split; exacts [by rw [show k = 4 * (k / 4) + 1 by omega, w1 j _ l], rfl]] at this
  simp only [PFile.agreeA, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at aA
  generalize T.ca = c at nN lk fA aA
  have m0 : ∀ j, fa + 185 ≤ j → (ApprovalRefRows.msg c).ev (xOf a) (W j) = 0 := fun j l => by
    simp only [ApprovalRefRows.msg, ev_add, ev_sum, ev_mul, ApprovalRefRows.ev_a5, w3 j _ (.inr l), mul_zero, sum_const_zero, add_zero]
  have rz : ∀ {e} i, (ApprovalRefRows.rows c)[i]? = some e → fa + i < P.az.size ∧ e.ev (xOf a) (W (fa + i)) + (ApprovalRefRows.msg c).ev (xOf a) (W (fa + i)) = 0 := fun i y => by
    have m : (_, fa + i) ∈ (ApprovalRefRows.rows c).zipIdx fa := List.mk_add_mem_zipIdx_iff_getElem?.2 y
    obtain ⟨⟨l2, l3⟩, -⟩ := fA _ m
    have := rw0 _ (Nat.lt_add_right _ l2)
    exact ⟨l2, by rwa [PFile.row, if_pos l2, if_neg (by simp [l3]), (aA _ (by omega)).2, (aA _ (by omega)).1 _ m] at this⟩
  have cm := fun j (l : j < 185) => rz (e := ApprovalRefRows.col c j) j (by rw [ApprovalRefRows.rows, List.getElem?_append_left (by simpa)]; simp [l])
  have sz := (cm 184 (by decide)).1
  have R : ∀ e ∈ ApprovalRefRows.rest c, ApprovalRefRows.Z a u e := fun e m => by
    obtain ⟨i, y⟩ := List.getElem?_of_mem m
    have := (rz (185 + i) (by rw [ApprovalRefRows.rows, List.getElem?_append_right (by simp)]; simpa using y)).2
    exact ⟨_, w2 _, by rwa [m0 _ (by omega), add_zero] at this⟩
  have L := linked_ok a P lk fun j l => by
    have := rw0 (P.az.size + j) (Nat.add_lt_add_left l _)
    rwa [PFile.row, if_neg (by omega), (aA _ (by omega)).2, m0 _ (by omega), add_zero, Nat.add_sub_cancel_left] at this
  obtain ⟨n1, b, brt, hb⟩ := eqB1 P fw fa T a Kn W w x o fx ag kn rw0 w0 w1 (fun j k l => w3 j k (by omega)) fit low len dg
  simp only [ApprovalRefRows.links, Lks_app] at L
  simp only [ApprovalRefRows.rest, List.forall_mem_append, List.forall_mem_cons, mem_rng] at R
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11⟩ := L
  obtain ⟨R1, R2, ⟨_, e3, R3⟩, R4, R5, -, R6⟩ := R
  simp only [Lks_rng, Lks_app] at L1
  have lens := fit.2.1
  simp only [List.map_cons, List.cons.injEq] at lens
  have nrt := node kn L2 (by omega)
  have one : ∀ s l, l < 25 → X a (io s 0 l) = (a s)[l]! := fun s l m => ((X_io a s 0 m).trans (by rw [if_pos rfl, UInt64.zero_xor])).symm
  let key := lanes 4 ((a (c + 290))[·]!)
  have lD : (key ++ x.m).length = 8 * 8 := by rw [List.length_append, lanes_len]; omega
  have sp : sponge (frame 30 (x.g * 2 ^ 36 + 2 ^ 32) (key ++ x.m ++ H (str a (c + 259) 30))) = _ :=
    frame_one _ _ (by rw [List.length_append, lD, H_len]) (a (c + 290)) fun l m => by
      split_ifs with p q
      · rw [lane_append _ lD, lane_append _ (lanes_len 4 _)]
        split_ifs with r s
        · exact (lane_lanes _ s).symm
        · obtain ⟨_, e, v⟩ := (R4 ((l - 4) / 2) (by omega)).1
          rw [ev_add, ev_wd _ _ 0 (by omega), lin_XB, ApprovalRefRows.ev_a2, e, al.m _ (by omega), CharTwo.add_eq_zero, F.word, F.word, F.mk.injEq] at v
          rw [← lane_one a _ p]
          rcases Nat.mod_two_eq_zero_or_one l with y | y
          exacts [by convert v.1 using 2 <;> omega, by convert v.2 using 2 <;> omega]
        · rw [nrt.2 _ (by omega), ← link_ok (n := 0) L4 le_rfl _ (by omega), lane_one a _ (by omega), show 8 + (l - 8) = l by omega]
      · rw [ev_add, ev_add, ev_view, lin_XB, ev_cst, ApprovalRefRows.ev_a2, e3, al.g, add_assoc, ApprovalRefRows.pad_g _ (by have := fit.1; omega), CharTwo.add_eq_zero] at R3
        rw [q, ← one _ _ (by decide)]
        exact congrArg F.lo R3
      · have := mem_rng.1 (mem_rng.1 L3 0 one_pos) (l - 17) (by omega) _ (.head _)
        rwa [UInt64.shiftRight_zero, one _ _ (by omega), show 17 + (l - 17) = l by omega] at this
  have nc1 : Node a Kn _ (c + 290) := ⟨fun z m => by rw [sp] at m; exact List.mem_singleton.1 m ▸ kn _ (by omega), fun i l => by rw [lane_H _ l, sp]⟩
  have top : ∀ i < 3, ∀ {t os s}, Node a Kn t (ApprovalRefRows.cl c i) → Path _ 64 os (H t) s → AUnder (Spelled 3 Kn) x.as i os s := fun i l t os s g p => by
    have ld : (sl x.as (60 * i) 60).length = 60 := by simp [sl]; omega
    refine pre (digest_of (H_len _) ld fun k m => ?_) ld.ge p
    obtain ⟨_, e, v⟩ := (R5 i l k m).1
    rwa [ev_add, ev_out g _ m, ApprovalRefRows.ev_a2, e, CharTwo.add_eq_zero, al.d i l k m] at v
  have urt : ∀ {os s}, Path _ 64 os (H (str a (c + 259) 30)) s → AUnder (Spelled 3 Kn) x.as 0 (64 :: os) s := fun p =>
    top 0 (by decide) nc1 (nc1.step nrt (k := 8) rfl (by rw [frame_len]; omega) (fun i m => by
      rw [frame, List.append_assoc, lane_left _ (by rw [List.length_append, lD, H_len]; omega), lane_right _ lD, nrt.2 i m]) p)
  have g2 := node kn L5 (by omega)
  have g2' := node kn L6 (by omega)
  have g3 := node kn L8 (by omega)
  have g3' := node kn L9 (by omega)
  refine ⟨n1, b, hb, ⟨_, _, _, _, fun q => str a (c + 7 * q) 2⟩, ⟨top 0 (by decide) nc1 nc1.here, urt nrt.here,
    top 1 (by decide) g2' (g2'.step g2 (k := 8) rfl (by rw [str_len]; decide) (link_ok L7 (by decide)) g2.here),
    top 2 (by decide) g3' (g3'.step g3 (k := 8) rfl (by rw [str_len]; decide) (link_ok L10 (by decide)) g3.here), fun q l => ?_⟩,
    ApprovalRefRows.alg (W := fun j => W (fa + j)) (fun _ => w2 _) R6 fun j l => (cm j l).2, ⟨?_, str_len a _ 30, brt ▸ str_len a _ 30⟩, ?_⟩
  · obtain ⟨⟨s1, s2⟩, s3, s4⟩ := al.pl q l
    generalize pl q = p at *
    have g := node kn (L1 q l).1 (by omega)
    obtain ⟨t, y, z⟩ := climb kn g p 4 (by omega) fun h m => ⟨(L1 q l).2 h m, Nat.toNat_testBit p h ▸ ApprovalRefRows.prow_ok ((R1 q l).2 h m) (s3 h m)⟩
    refine urt (nrt.step y (k := 2 * (7 + 4 * (p / 16))) (by omega) (by rw [str_len]; omega) (fun i m => (words_lane (fun k n => ?_) i m).trans (y.2 i m))
      (by simpa only [List.append_nil] using z g.here))
    obtain ⟨_, e, v⟩ := (R2 q l k n).1
    rw [ev_add, ev_out y _ n, CharTwo.add_eq_zero, lin_XB, ev_sum, sum_eq_single_of_mem (p / 16 - q) (mem_range.2 (by omega)) fun j u ne => by
      rw [ev_mul, ApprovalRefRows.ev_a2, e, s4 j (mem_range.1 u), if_neg (by omega), zero_mul]] at v
    rw [v, ev_mul, ApprovalRefRows.ev_a2, e, s4 _ (by omega), if_pos (by omega), one_mul, ev_wd _ _ 30 (by omega), lin_XB, Nat.add_sub_cancel' s1]
  · have ln : ∀ s, (sl (str a s 30) 0 112).length = 112 := fun s => by simp [sl, str_len]
    rw [brt]
    refine lane_ext ((ln _).trans (ln _).symm) fun i m => ?_
    rw [ln] at m
    have := mem_rng.1 L11 i (by omega) _ (.head _)
    rw [UInt64.shiftRight_zero, X_cons, X_cons, X_nil, UInt64.xor_zero, UInt64.xor_eq_zero_iff, ln_il _ _ (by omega), ln_il _ _ (by omega), Nat.zero_add] at this
    simp only [sl, List.drop_zero]
    rw [lane_take _ (by omega), lane_take _ (by omega), lane_str _ _ (by omega), lane_str _ _ (by omega), bl, bl, show i / 17 = 0 by omega,
      show i % 17 = i by omega, one _ _ (by omega), one _ _ (by omega), this]
  · refine congrArg (fun k => frame 30 _ (k ++ x.m ++ H (str a (c + 259) 30))) (Eq.symm ?_)
    simp only [sl, frame, List.drop_zero, List.append_assoc]
    exact List.take_left' (lanes_len 4 _)
end ByteValidator
#print axioms ByteValidator.eqATest
#print axioms ByteValidator.eqB2
