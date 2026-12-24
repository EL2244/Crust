import PaidTheft.ListedHash
/-! A second toy hash: H on the ledger's calls (domain 77); on the proofs' calls, a number for the call's word, with the key for the first call of an approval. It has no security. -/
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
open PayingToy (fill num val_le)
def wn (s : Str) : ℕ := Frame.val (s.drop (s.length - 7))
theorem wn_fs (t i l) (b : i + 2 ^ 51 * t < 256 ^ 7) : wn (fs t i l).2 = i + 2 ^ 51 * t := by
  rw [wn, fs, Fr.str, List.drop_left' (by simp; omega), val_le, Nat.mod_eq_of_lt b]
def pw (k : ℕ) : ℕ := 7 * 2 ^ 40 + (0 + 1) * 2 ^ 34 + (k + 1) * 2 ^ 32 + 0 + 2 ^ 51 * 31
def cl2 (s : Str) : ℕ := if wn s = 5 * 2 ^ 40 + 0 + 2 ^ 51 * 31 then 2 else if wn s = 2 ^ 32 + (0 + 2 ^ 36 * 0) + 2 ^ 51 * 30 then
  (if 300 < s.length then 3 else 7 + 256 * Frame.val (s.take 32)) else if wn s = pw 0 then 4 else if wn s = pw 1 then 5 else if wn s = pw 2 then 6 else 0
variable (H : Str → Wd 64)
noncomputable irreducible_def hash2 (s : Byte × Str) : Wd 64 := if s.1 = 77 then H s.2 else num 64 (cl2 s.2)
theorem hash2_77 (s) : hash2 H (77, s) = H s := by rw [hash2_def, if_pos rfl]
theorem hash2_31 (t i l) : hash2 H (fs t i l) = num 64 (cl2 (fs t i l).2) := by rw [hash2_def, if_neg (by show (31 : Byte) ≠ 77; decide)]
theorem cl_R (pc tp) : cl2 (sR pc tp).2 = 2 := by rw [cl2, sR, wn_fs _ _ _ (by norm_num), if_pos rfl]
theorem cl_G {key out R : Str} (l : out.length = 384) : cl2 (sF key out R).2 = 3 := by
  have := (fs_len 30 (2 ^ 32 + (0 + 2 ^ 36 * 0)) [key, out, R]).1
  rw [show [key, out, R].flatten.length = key.length + 384 + R.length by simp [l]; omega] at this
  rw [cl2, sF, wn_fs _ _ _ (by norm_num), if_neg (by norm_num), if_pos rfl, if_pos (by omega)]
theorem cl_A (κ nx : Wd 32) (R : Wd 64) : cl2 (sF (κ.1 ++ nx.1) [] R.1).2 = 7 + 256 * Frame.val κ.1 := by
  have := (fs_len 30 (2 ^ 32 + (0 + 2 ^ 36 * 0)) [κ.1 ++ nx.1, [], R.1]).2
  rw [show [κ.1 ++ nx.1, [], R.1].flatten.length = 128 by simp] at this
  rw [cl2, sF, wn_fs _ _ _ (by norm_num), if_neg (by norm_num), if_pos rfl, if_neg (by omega), fs, Fr.str]
  simp only [List.flatten_cons, List.append_assoc]
  rw [List.take_left' (wd_len _)]
theorem cl_P (x) : cl2 (sP 0 x).2 = 4 ∧ cl2 (sP 1 x).2 = 5 ∧ cl2 (sP 2 x).2 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [cl2, sP, wn_fs _ _ _ (by norm_num)] <;> norm_num [pw]
theorem hash2_node {k} (l : k < 16) (u v : Wd 64) : hash2 H (fs 29 (k + 1 + 0) [u.1, v.1]) = num 64 0 := by
  rw [hash2_31, cl2, wn_fs _ _ _ (by omega)]
  unfold pw
  iterate 5 rw [if_neg (by omega)]
/-- The calls under the first digests of the group and of approvals, all on one inner port pc. -/
def Lst (pc out : Str) (nx : Wd 32) (s : Byte × Str) : Prop :=
  s ∈ [sR pc tops, sF (k0.1 ++ nx.1) out (num 64 2).1, sP 0 (num 64 3).1, sP 1 (num 64 4).1, sP 2 (num 64 5).1] ∨ ∃ κ : Wd 32, s = sF (κ.1 ++ nx.1) [] (num 64 2).1
theorem hash2_apart {pc out nx} (l : out.length = 384) {a b} (x : Lst pc out nx a) (y : Lst pc out nx b) (e : (hash2 H a).1.take 60 = (hash2 H b).1.take 60) : a = b := by
  have k : ∀ a, Lst pc out nx a → (hash2 H a).1.take 60 = le 60 (cl2 a.2) ∧ cl2 a.2 < 256 ^ 60 := fun a x => by
    simp only [Lst, List.mem_cons, List.not_mem_nil, or_false] at x
    refine ⟨?_, ?_⟩
    · rcases x with (rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> exact (congrArg (·.1.take 60) (hash2_31 ..)).trans (PayingToy.take_le 60 4 _)
    · rcases x with (rfl | rfl | rfl | rfl | rfl) | ⟨κ, rfl⟩ <;> simp only [cl_R, cl_G l, cl_P, cl_A]
      iterate 5 norm_num
      have := val_lt κ.1
      rw [wd_len] at this; omega
  rw [(k a x).1, (k b y).1] at e
  replace e := le_inj (k a x).2 (k b y).2 e
  simp only [Lst, List.mem_cons, List.not_mem_nil, or_false] at x y
  rcases x with (rfl | rfl | rfl | rfl | rfl) | ⟨κ, rfl⟩ <;> rcases y with (rfl | rfl | rfl | rfl | rfl) | ⟨κ', rfl⟩ <;>
    simp only [cl_R, cl_G l, cl_P, cl_A] at e <;> first | rfl | omega | skip
  have : κ.1 = κ'.1 := by rw [← le_val κ.1, ← le_val κ'.1, wd_len, wd_len, show Frame.val κ.1 = Frame.val κ'.1 by omega]
  rw [this]
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} (N : Env Hd V) (r : NRow) {H} (hN : N.h = hash2 H)
include hN
theorem tree_top2 (id k lv j) (l : k < 16) : tree (kit T N r) (std T Hd).w id lv (k + 1) j = num 64 0 := by
  rw [tree]; exact (congrFun hN _).trans (hash2_node H l _ _)
theorem hR (pc tp) : N.h (sR pc tp) = num 64 2 := by rw [hN]; exact (hash2_31 ..).trans (congrArg _ (cl_R _ _))
theorem bd_rt (hd) : (bd T N r hd).rt = ((k0.1 ++ hd.2.1, 0, 0), tops, 0, [(z64, 0), (z64, 0), (z64, 0)]) := by
  rw [bd, show (fun j : Fin 64 => tr0 T N r 10 j) = fun _ => num 64 0 from funext fun j => by rw [tr0_def]; exact tree_top2 N r hN _ 9 _ _ (by omega)]
  rfl
/-- The head of a group, whatever its inner port. -/
def head (out : Str) (nx : Wd 32) : (F T N r).Head :=
  (some (0 : Fin 1), (((k0.1 ++ nx.1, 0, 0) : Str × Fin 16 × Frame.Nu), out, (num 64 2).1), 0, ([(z64, 0), (z64, 0), (z64, 0)] : List (Wd 64 × Frame.Nu)))
theorem hd_eq (hd : Hd × Wd 32) : (F T N r).hd true (bd T N r hd).y (bd T N r hd).rt = head N r (bd T N r hd).y.1 hd.2 := by
  rw [bd_rt N r hN, head, ← hR N hN (bd T N r hd).y.2.1 tops]; rfl
theorem head_calls {out : Str} (l : out.length = 384) (pc nx) : ∀ s ∈ (F T N r).hcalls true (head N r out nx), Lst pc out nx s := fun s u => by
  have : (F T N r).hcalls true (head N r out nx) = let s := sF (k0.1 ++ nx.1) out (num 64 2).1; let s1 := sP 0 (N.h s).1; let s2 := sP 1 (N.h s1).1; [s, s1, s2, sP 2 (N.h s2).1] :=
    MergedToy.way3 N.h ((std T Hd).w.nd true 0) (sF (k0.1 ++ nx.1) out (num 64 2).1) (z64, 0) (z64, 0) (z64, 0)
  have a : N.h (sF (k0.1 ++ nx.1) out (num 64 2).1) = num 64 3 := by rw [hN]; exact (hash2_31 ..).trans (congrArg _ (cl_G l))
  have b : ∀ x, N.h (sP 0 x) = num 64 4 := fun x => by rw [hN]; exact (hash2_31 ..).trans (congrArg _ (cl_P x).1)
  have c : ∀ x, N.h (sP 1 x) = num 64 5 := fun x => by rw [hN]; exact (hash2_31 ..).trans (congrArg _ (cl_P x).2.1)
  rw [this] at u
  simp only [a, b, c] at u
  exact .inl (.tail _ u)
theorem grp_calls2 (hd : Hd × Wd 32) : ∀ s ∈ (F T N r).calls true ((bd T N r hd).τ 0), Lst (bd T N r hd).y.2.1 (bd T N r hd).y.1 hd.2 s := fun s u => by
  rcases List.mem_append.1 u with u | u
  · exact head_calls N r hN (out := (bd T N r hd).y.1) (wd_len _) _ _ s (by rw [← hd_eq N r hN hd]; exact u)
  · have u : s ∈ [sR (bd T N r hd).y.2.1 (bd T N r hd).rt.2.1] := u
    rw [bd_rt N r hN] at u
    exact .inl (List.mem_singleton.1 u ▸ .head _)
theorem app_calls2 (pc out : Str) (κ nx : Wd 32) : ∀ s ∈ (F T N r).calls false (.first ([], pc, some 0) ((κ.1 ++ nx.1, 0, 0), tops, 0, [])), Lst pc out nx s := fun s u => by
  rw [app_calls, hR N hN] at u
  rcases List.mem_pair.1 u with rfl | rfl
  exacts [.inr ⟨κ, rfl⟩, .inl (.head _)]
end PaidTheft
