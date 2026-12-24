import PaidTheft.TheftKit
import PayingToy.ToyFunctionGood
import MergedToy.PinMarks
/-! The hash of the toy: H on the ledger's calls (domain 77); on the proofs' calls, a number for each of six listed strings, and else 0 or 1 by length. It has no security. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace PaidTheft
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit (un w6 port port_w6 k0 w64 Dev zs zs_len rd_zero six Same same good good_half acc_zero one one' tie0 fwd past_len)
open PayingToy (Led)
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy (fill num)
section
variable {α : Type} (L : List α) (big : α → Prop)
noncomputable def cls (s : α) : ℕ := if s ∈ L then L.idxOf s + 2 else if big s then 1 else 0
theorem cls_lt (s) : cls L big s < L.length + 2 := by
  unfold cls; split_ifs with m
  exacts [by have := List.idxOf_lt_length_of_mem m; omega, by omega, by omega]
theorem cls_inj {a b} (e : cls L big a = cls L big b) : a = b ∨ a ∉ L ∧ b ∉ L ∧ (big a ↔ big b) := by
  unfold cls at e
  by_cases x : a ∈ L <;> by_cases y : b ∈ L
  · rw [if_pos x, if_pos y] at e
    exact .inl ((List.idxOf_inj x).1 (by omega))
  · rw [if_pos x, if_neg y] at e; split_ifs at e <;> omega
  · rw [if_neg x, if_pos y] at e; split_ifs at e <;> omega
  · rw [if_neg x, if_neg y] at e
    refine .inr ⟨x, y, ?_⟩
    split_ifs at e <;> simp_all
theorem cls4 {a b c d : α} {l} (n : b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) : let L := a :: b :: c :: d :: l
    cls L big a = 2 ∧ cls L big b = 3 ∧ cls L big c = 4 ∧ cls L big d = 5 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
  simp [cls, List.idxOf_cons, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm]
end
def fs (t i : ℕ) (l : List Str) : Byte × Str := (31, Fr.str fill ⟨t, i, l⟩)
theorem fs_ne {t i t' i' l l'} (a : t < 32 ∧ i < 2 ^ 51) (b : t' < 32 ∧ i' < 2 ^ 51) (n : ¬ (t = t' ∧ i = i')) : fs t i l ≠ fs t' i' l' :=
  fun e => n (Fr.word (c := ⟨t, i, l⟩) (c' := ⟨t', i', l'⟩) a b (Prod.mk.inj e).2).1
theorem fs_len (t i l) : l.flatten.length ≤ (fs t i l).2.length ∧ (fs t i l).2.length ≤ l.flatten.length + 143 := by
  have : fill l.flatten.length < 136 := Nat.mod_lt _ (by omega)
  simp only [fs, Fr.str, List.length_append, zero_len, le_len]; omega
def tops : Str := (w64 fun _ => num 64 0).1
def sR (pc tp : Str) := fs 31 (5 * 2 ^ 40 + 0) [pc, tp]
def sF (key out R : Str) := fs 30 (2 ^ 32 + (0 + 2 ^ 36 * 0)) [key, out, R]
def sP (k : ℕ) (x : Str) := fs 31 (7 * 2 ^ 40 + (0 + 1) * 2 ^ 34 + (k + 1) * 2 ^ 32 + 0) [x, z64.1]
variable (H : Str → Wd 64) (pc out nx : Str)
/-- The calls under the first digests of the parties' group and of their own approval. -/
def own : List (Byte × Str) := [sR pc tops, sF (k0.1 ++ nx) out (num 64 2).1, sP 0 (num 64 3).1, sP 1 (num 64 4).1, sP 2 (num 64 5).1, sF (k0.1 ++ nx) [] (num 64 2).1]
noncomputable irreducible_def hash (s : Byte × Str) : Wd 64 := if s.1 = 77 then H s.2 else num 64 (cls (own pc out nx) (4000 < ·.2.length) s)
theorem hash77 (s) : hash H pc out nx (77, s) = H s := by rw [hash_def, if_pos rfl]
theorem hash31 (t i l) : hash H pc out nx (fs t i l) = num 64 (cls (own pc out nx) (4000 < ·.2.length) (fs t i l)) := by
  rw [hash_def, if_neg (by show (31 : Byte) ≠ 77; decide)]
theorem hash_own : let h := hash H pc out nx
    h (sR pc tops) = num 64 2 ∧ h (sF (k0.1 ++ nx) out (num 64 2).1) = num 64 3 ∧ h (sP 0 (num 64 3).1) = num 64 4 ∧ h (sP 1 (num 64 4).1) = num 64 5 := by
  obtain ⟨a, b, c, d⟩ := cls4 (4000 < ·.2.length) (a := sR pc tops) (b := sF (k0.1 ++ nx) out (num 64 2).1) (c := sP 0 (num 64 3).1) (d := sP 1 (num 64 4).1)
    (l := [sP 2 (num 64 5).1, sF (k0.1 ++ nx) [] (num 64 2).1]) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fs_ne (by omega) (by omega) (by omega))
  exact ⟨(hash31 ..).trans (congrArg _ a), (hash31 ..).trans (congrArg _ b), (hash31 ..).trans (congrArg _ c), (hash31 ..).trans (congrArg _ d)⟩
theorem hash_node {k} (l : k < 16) (u v : Wd 64) : hash H pc out nx (fs 29 (k + 1 + 0) [u.1, v.1]) = num 64 0 := by
  have := (fs_len 29 (k + 1 + 0) [u.1, v.1]).2
  rw [hash31, cls, if_neg, if_neg (by rw [show [u.1, v.1].flatten.length = 128 by simp] at this; omega)]
  simp only [own, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fs_ne (by omega) (by omega) (by omega)
/-- No collision on 60 bytes among the listed calls and those of any one approval. -/
theorem hash_apart {key pc' tp R : Str} (l : key.length = 64 ∧ R.length = 64 ∧ tp.length = 4096) :
    NoColl (fun s => (hash H pc out nx s).1.take 60) (own pc out nx ++ [sF key [] R, sR pc' tp]) := fun a x b y e => by
  have k : ∀ a ∈ own pc out nx ++ [sF key [] R, sR pc' tp], (hash H pc out nx a).1.take 60 = le 60 (cls (own pc out nx) (4000 < ·.2.length) a) := fun a x => by
    have : ∃ t i l, a = fs t i l := by
      simp only [own, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at x
      rcases x with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> exact ⟨_, _, _, rfl⟩
    obtain ⟨_, _, _, rfl⟩ := this
    rw [hash31]; exact PayingToy.take_le 60 4 _
  have lt : ∀ a, cls (own pc out nx) (4000 < ·.2.length) a < 256 ^ 60 := fun a => (cls_lt _ _ a).trans (by show 6 + 2 < _; norm_num)
  dsimp only at e
  rw [k a x, k b y] at e
  refine (cls_inj _ _ (le_inj (lt a) (lt b) e)).elim id fun ⟨u, v, w⟩ => ?_
  have f1 : ¬ 4000 < (sF key [] R).2.length := by have := (fs_len 30 (2 ^ 32 + (0 + 2 ^ 36 * 0)) [key, [], R]).2; rw [show [key, [], R].flatten.length = 128 by simp [l]] at this; unfold sF; omega
  have f2 : 4000 < (sR pc' tp).2.length := by have := (fs_len 31 (5 * 2 ^ 40 + 0) [pc', tp]).1; rw [show [pc', tp].flatten.length = pc'.length + 4096 by simp [l]] at this; unfold sR; omega
  rcases List.mem_pair.1 ((List.mem_append.1 x).resolve_left u) with rfl | rfl <;> rcases List.mem_pair.1 ((List.mem_append.1 y).resolve_left v) with rfl | rfl
  exacts [rfl, absurd (w.2 f2) f1, absurd (w.1 f2) f1, rfl]
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} (N : Env Hd V) (r : NRow)
variable (T) in
noncomputable abbrev F := fm (kit T N r) (std T Hd).w
theorem app_calls (key pc tp : Str) : (F T N r).calls false (.first ([], pc, some 0) ((key, 0, 0), tp, 0, [])) = [sF key [] (N.h (sR pc tp)).1, sR pc tp] := rfl
variable {H pc out nx} (hN : N.h = hash H pc out nx)
include hN
theorem tree_top (id k lv j) (l : k < 16) : tree (kit T N r) (std T Hd).w id lv (k + 1) j = num 64 0 := by
  rw [tree]; exact (congrFun hN _).trans (hash_node H pc out nx l _ _)
theorem grp_calls {hd} (e : (bd T N r hd).y = (out, pc, some 0)) (n : hd.2.1 = nx) : (F T N r).calls true ((bd T N r hd).τ 0) ⊆ own pc out nx := by
  have t : (bd T N r hd).rt = ((k0.1 ++ nx, 0, 0), tops, 0, [(z64, 0), (z64, 0), (z64, 0)]) := by
    rw [bd, ← n, show (fun j : Fin 64 => tr0 T N r 10 j) = fun _ => num 64 0 from funext fun j => by rw [tr0_def]; exact tree_top N r hN _ 9 _ _ (by omega)]
    rfl
  obtain ⟨a, b, c, d⟩ := hash_own H pc out nx
  rw [← hN] at a b c d
  have : (F T N r).calls true (.first (out, pc, some 0) ((k0.1 ++ nx, 0, 0), tops, 0, [(z64, 0), (z64, 0), (z64, 0)])) =
      let s := sF (k0.1 ++ nx) out (N.h (sR pc tops)).1; let s1 := sP 0 (N.h s).1; let s2 := sP 1 (N.h s1).1; [s, s1, s2, sP 2 (N.h s2).1, sR pc tops] :=
    congrArg (· ++ [sR pc tops]) (MergedToy.way3 N.h ((std T Hd).w.nd true 0) (sF (k0.1 ++ nx) out (N.h (sR pc tops)).1) (z64, 0) (z64, 0) (z64, 0))
  rw [show (bd T N r hd).τ 0 = .first (bd T N r hd).y (bd T N r hd).rt from rfl, e, t, this]
  simp only [a, b, c, d]
  simp [own]
theorem own_calls (x : Hd × Wd 32) (p : Wd 112) (e : p.1 = pc) (n : x.2.1 = nx) (lv) :
    (F T N r).calls false (.first ([], p.1, some 0) ((press T N r x p).device.root () k0 lv)) ⊆ own pc out nx := by
  have t : (press T N r x p).device.root () k0 lv = ((k0.1 ++ nx, 0, 0), tops, 0, []) := by
    rw [← n]
    exact congrArg (fun f => ((k0.1 ++ x.2.1, 0, 0), (w64 f).1, 0, [])) (funext fun j => tree_top N r hN _ 3 _ _ (by omega))
  rw [t, app_calls, e, hN, (hash_own H pc out nx).1]
  simp [own]
end PaidTheft
