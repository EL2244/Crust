import TowerProofs.SealLinearClaim
/-! The seal (slots a power of two): one tree VS, sound for the rows of the leaf's verifier on true Keccak calls, and followed by the instructions ref. -/
open Finset
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open IP IndexMaps Fmt Cx
attribute [local irreducible] instFintypeQ
variable {Msg Cell γ : Type} [Fintype Cell]
namespace Vk
variable (k : Vk)
/-- coins, stages, public words; gives the arguments of the rest -/
def headG (S : LV) : G (List LV) := k.f.coins 5 (k.f.gg + 3 + k.NRB) >>= fun rc => let nu := k.nuT rc
  rep (fun i => k.stage (k.DM - i)) k.DM 0 (rc.take (k.f.gg + 3), 0, k.P.az.zipIdx.foldl (fun a (w, i) => a.modify w (nu[i]! :: ·)) (k.P.w.map fun _ => []), k.P.w.map fun _ => []) >>= fun x =>
  let p := k.pull 0 x.2.1 x.2.2; let na := k.P.az.length; pure [x.1, k.ord.map fun i => (fin p.2 i).1, (R k.fx.size).map fun i => nu[na + i]!, [k.vT S x.1 nu p.1 p.2]]
def unp (c : List Q) : List Q := (c.drop k.f.gg).reverse ++ c.take k.f.gg
noncomputable def head (c : Coin Cell) (dK : Msg → ℕ → Q) (x : Msg) : IP Msg Cell (List Q × List Q × List Q × Q) := let r := k.rk c dK
  chal r.cg fun y => (stages dK (c.src k.f.X) r.st ((List.ofFn y).take r.ln) (fun t => ∑ i ∈ range (2 ^ r.nr), ten (mon ((List.ofFn y).drop r.ln)) i * r.Rw i t) 0).bind fun g =>
  .ret (k.unp g.1, k.ord.map (k.fw g.2.1).2, (R k.fx.size).map fun i => g.2.1 (k.P.w.size + i), g.2.2 + mle g.1 (r.pub x g.2.1))
structure GoodH : Prop where
  cb : k.f.CB = cbQ
  sch : k.Sched
  num : k.f.X ≤ 12 ∧ k.f.gg + 3 + k.NRB ≤ 32 ∧ k.f.neu ≤ k.f.nU ∧ k.f.gg + 1 ≤ k.f.LN ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4) ∧ 0 < k.f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length
variable {k} {C : Cx Msg Cell} {q r p s}
attribute [local irreducible] eqt rep pull Vk.fin Fmt.pubs stages in
theorem head_tr (h : k.GoodH) {S : LV} (lS : S.length = k.f.ns) (hS : ∀ i < k.f.ns, C.dK C.x i = C.D (g S i)) :
    C.Tr γ (k.headG S) (k.head C.c C.dK C.x) fun b z => b.map C.dl = [z.1.reverse, z.2.1, z.2.2.1, [z.2.2.2]] := by
  have n := h.num; have H := h.sch; have az := H.az
  unfold headG head
  dsimp only
  rw [chal_eq, coins]
  dsimp only [rk]
  refine tr_raw (C := C) (lab := 0) (π := fun w (i : Fin (k.f.gg + 3 + k.NRB)) => w (if i < k.f.gg then k.f.gg - 1 - i else i)) fun rc l w hw => ?_
  have e0 : (List.ofFn fun i : Fin (k.f.gg + 3 + k.NRB) => w (if i < k.f.gg then k.f.gg - 1 - i else i)) = prm C k.f.gg (rc.take (k.f.gg + 3)) ++ (C.dl rc).drop (k.f.gg + 3) := List.ext_getElem (by simp [prm, R, dl, l]) fun i a _ => by
    have a : i < k.f.gg + 3 + k.NRB := by simpa using a
    rw [List.getElem_ofFn, hw _ (by dsimp only; split_ifs <;> omega), List.getElem_append]; simp only [prm, R, List.length_map, List.length_range]; split_ifs with x y y <;> try omega
    all_goals simp [g, dl, List.getElem?_take, *, show k.f.gg - 1 - i < k.f.gg + 3 by omega]
    congr; omega
  obtain ⟨n1, n2⟩ := nu_D (C := C) (rc := rc) (o := k.f.gg + 3) (k.P.az.length + k.fx.size - 1) (by rw [l, Nat.add_sub_cancel_left]; omega)
  change ∀ i ≤ _, C.D (k.nuT rc)[i]! = _ at n2
  simp only [e0, List.take_left' (prm_len _ _), List.drop_left' (prm_len _ _)]
  generalize k.nuT rc = nu, ten (mon ((C.dl rc).drop (k.f.gg + 3))) = t at n2 ⊢
  generalize hW : (fun u => ∑ i ∈ range (2 ^ k.NRB), t i * if (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = u then 1 else 0) = W
  have za : ∀ i < k.P.az.length, k.P.az.getD i 0 < k.P.w.size := fun i o => lt_size H (az.1 _ (by simp [o]))
  have fx : ∀ i < k.fx.size, C.D nu[k.P.az.length + i]! = W (k.P.w.size + i) := fun i o => by
    rw [n2 _ (by omega), ← hW]; dsimp only
    rw [sum_eq_single (k.P.az.length + i) (fun j _ e => by rw [if_neg (by split_ifs with y; exacts [by have := za j y; omega, by omega]), mul_zero]) fun e => absurd (mem_range.mpr (by omega)) e]; simp
  obtain ⟨f1, f2⟩ := fold_mod C.D (·.1) (fun x : ℕ × ℕ => nu[x.2]!) k.P.az.zipIdx (k.P.w.map fun _ => [])
  have st := stages_tr (C := C) (γ := γ) H (w0 := fun i => W (k.P.w.size + i)) k.DM le_rfl (rc.take (k.f.gg + 3), 0, _, k.P.w.map fun _ => []) W (by simp [l]) ⟨⟨f1.trans (by simp), by simp⟩, fun _ => rfl, fun i o => ⟨by
    dsimp only; rw [(f2 i (by simpa using o)).1, WeightExact.zi_sum 0 fun x j => if x = i then C.D nu[j]! else 0, ← hW]; dsimp only
    rw [← sum_subset (range_mono (show k.P.az.length ≤ _ by omega)) fun j _ m => by rw [if_neg (mt mem_range.mpr m), if_neg (by omega), mul_zero]]
    simp only [o, SS, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem, Option.map_some, Option.getD_some, List.map_nil, List.sum_nil, zero_add, add_zero] at n2 ⊢
    exact sum_congr rfl fun j m => by have := mem_range.mp m; rw [if_pos this, n2 _ (by omega), mul_ite, mul_one, mul_zero], by simp [Pl]⟩⟩
  simp only [Nat.sub_self, D_0] at st
  refine Tr.bind (R := fun a b => a.1.length = k.f.gg + 3 ∧ b.1 = prm C k.f.gg a.1 ∧ b.2.2 = C.D a.2.1 ∧ Inv C k (fun i => W (k.P.w.size + i)) (k.Pl 0) a.2.2 b.2.1) (by exact st) ?_
  clear st f1 f2 n2 hW e0
  rintro x ⟨c1, w', c2'⟩ ⟨lx, h1, h2, iv⟩
  dsimp only at h1 h2 iv ⊢; subst h1 h2
  obtain ⟨p1, p2⟩ := pull_D H (v := x.2.1) (Nat.zero_le _) iv
  have fd := fun i (m : i ∈ k.ord) => fin_D p1 (lt_size H m)
  simp only [← iv.2.1] at fx
  have pe := prm_eq (C := C) lx
  have lt : ((C.dl x.1).take k.f.gg).reverse.length = k.f.gg := by simp [dl, lx]
  refine tr_ret (List.cons_eq_cons.2 ⟨by rw [unp, pe, List.drop_left' lt, List.take_left' lt]; simp, List.cons_eq_cons.2 ⟨(List.map_map ..).trans (List.map_congr_left fd), List.cons_eq_cons.2
    ⟨(List.map_map ..).trans (List.map_congr_left fun i m => fx i (List.mem_range.mp m)), congrArg (fun y => [[y]]) (Eq.symm ?_)⟩⟩⟩)
  · dsimp only
    have cs := fun a => (mle_cmul (prm C k.f.gg x.1) a fun _ => 1).trans (by rw [mle_one])
    simp only [mul_one] at cs
    rw [vT, D_dot, D_sum, List.map_cons, List.sum_cons, p2, mle, mle_add, ← mle, ← mle, cs, mle_ls, List.map_map, ← add_assoc, ← add_assoc, add_comm]
    refine congrArg₂ _ ?_ (congrArg _ (Eq.trans (sum_congr rfl fun i m => by rw [zero_add, fx i (az.2.2.1 ▸ mem_range.mp m)]) (WeightExact.zi_sum _ (fun (y : List ℕ × List ℕ × Q) i => y.2.2 * C.D nu[k.P.az.length + i]!) _ 0).symm))
    have fe : ∀ (f : ℕ → Option (Tm × Tm)) (F : Tm × Tm → Q) (l : List ℕ), ((l.filterMap f).map F).sum = (l.map fun x => (f x).elim 0 F).sum := fun f F l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]; cases f a <;> simp
    rw [fe]; refine congrArg _ (List.map_congr_left fun i m => ?_)
    obtain ⟨y, e, u⟩ := H.ord.2 i m
    cases y <;> simp only [e, Option.elim_none, Option.elim_some, cs]
    rename_i j
    rw [mle_cmul, fd i m]; congr 1
    rw [show ∀ l : LV, g l.tail j = g l (j + 1) from fun l => by cases l <;> rfl]
    refine Eq.trans ?_ ((WeightExact.d_pubs C.tv C.ρ { k.f with nm := 0, np := 4 * k.ni } (Nat.zero_le _)).2 (j + 1)).symm
    have := sum_app ((C.dl x.1).take k.f.gg).reverse ((C.dl x.1).drop k.f.gg) (n := 3) lt fun v a => v * SlotProgramsModel.q2 (pubK (C.dK C.x) (k.ni * k.nat a) j) 0
    rw [if_neg (Nat.succ_ne_zero _), mle_eq, TowerProofs.ip, prm_len, pe, this, lx, add_comm k.f.gg, pow_add, sum_split, sum_comm]
    refine sum_congr rfl fun a o => Eq.trans (sum_congr rfl fun b _ => by rw [nat, (dm (mem_range.mp o) b).1, (dm (mem_range.mp o) b).2]; rfl)
      ((sum_et ((C.dl x.1).drop k.f.gg) (by simp [dl, lx]) fun v b => et ((C.dl x.1).take k.f.gg) a * v * SlotProgramsModel.q2 (pubK (C.dK C.x) (k.ni * (b + 8 * a)) j) 0).trans (sum_congr rfl fun b z => ?_))
    have o := mem_range.mp o; have z := mem_range.mp z; have ns : 2 * (k.ni * (b + 8 * a)) + 2 * k.ni ≤ k.f.ns := by have := Nat.mul_le_mul_left k.ni (show 2 * (b + 8 * a) + 2 ≤ 2 ^ (k.f.gg + 4) by rw [pow_add]; omega); have := n.2.2.2.2.1; linarith
    have ee : (b + 2 ^ 3 * a) * (4 * k.ni) = 4 * (k.ni * (b + 8 * a)) := by ring
    rw [et_blk (by simp [lx]) _ _ z, List.length_map, lx, Nat.add_sub_cancel, mul_comm (et _ b), WeightExact.pubV, if_neg (by simp), if_pos (by simp; omega), ← WeightExact.d_g, g_flat (fun i => .view (hfT i)) _ _ (by simp only [ee]; omega)]
    refine congrArg _ (Eq.trans ?_ (view_hf _ _ (by omega)).symm)
    rw [pubK, hS _ (by omega)]; dsimp only
    rw [ee, show (0 + 4 * (k.ni * (b + 8 * a)) + (j + 1 - 1 - 0)) / 2 = 2 * (k.ni * (b + 8 * a)) + j / 2 by omega, show (0 + 4 * (k.ni * (b + 8 * a)) + (j + 1 - 1 - 0)) % 2 = j % 2 by omega]
theorem hls (h : k.GoodU q r p s) : C.HLs k.f 0 0 q r (lv0 C.c C.dK k.f q p) (lvs C.c C.dK k.f 1 r s) := by
    have b := h.lv.2.2; have fb := h.lv.2.1
    cases p with
    | inl p =>
      obtain ⟨_, _, a, d, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLC C h.con.1 ⟨e.1, x, fb, e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) (by show Up k.f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
    | inr p =>
      obtain ⟨_, a, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLF C h.con.1 ⟨e.1, by simp [fbO, x, fb], e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) u
theorem core_ok {c : Coin Cell} (dK : Msg → ℕ → Q) (h : k.GoodU q r p s) (m : 4096 ≤ c.n) : (k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)).OK (1 / 2 ^ (128 + k.f.X)) ∧ ∀ l ∈ lv0 c dK k.f q p :: lvs c dK k.f 1 r s, l.Exact := by
    have n := h.num
    have b := h.lv.2.2
    cases p with
    | inl p =>
      obtain ⟨a, b, _, d, e, x, y, u⟩ := b
      have o := Coin.lvC_ok (fun s => decQ k.f 0 7 (dK s)) a b d (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inl p)).toLv (by show Up k.f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + (8 + 2 + (p.nv - 10)) = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
    | inr p =>
      obtain ⟨a, _, e, x, y, u⟩ := b
      have o := Coin.lvF_ok (fun s => decQ k.f 0 p.R (dK s)) a (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inr p)).toLv u
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + p.nv = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
theorem sat_of (S : k.Sched) {ln pub} (row : ∀ i < 2 ^ k.NRB, ∀ t < k.P.w.size + k.P.fx.length, (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = t → k.tabl ln pub k.DM t = 0) : k.P.Sat ln pub (k.wval ln pub) := by
  have az := S.az
  refine ⟨fun i x e => wval_eq S _ _ e, fun i u => ?_, fun x u => ?_⟩
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    rw [← tabl_val S _ _ (l := k.DM) (az.1 _ u) (by simp [Pl])]; exact row t (by omega) _ (by have := lt_size S (az.1 _ u); omega) (by simp [v])
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    simpa [tabl, v, CharTwo.add_eq_zero] using row (k.P.az.length + t) (by omega) (k.P.w.size + t) (by omega) (by simp)
theorem nat_mle {c : List Q} (l : c.length = k.f.gg + 3) (F) : (mle c fun j => F (k.nat j)) = mle (k.unp c) F := by
  have l1 : (c.take k.f.gg).length = k.f.gg := List.length_take_of_le (by omega)
  have l2 : (c.drop k.f.gg).length = 3 := by simp [l]
  rw [Vs.mle_sp c (show k.f.gg ≤ _ by omega), unp, VP.mle_app, Vs.mle_comm (c.take _), mle_eq, mle_eq (List.reverse _), List.length_reverse, l2]
  exact Eq.trans (sum_congr rfl fun y _ => congrArg _ (mle_congr fun x m => by rw [nat, (dm (l1 ▸ m) y).1, (dm (l1 ▸ m) y).2])) (sum_et _ l2 fun a y => a * mle (c.take k.f.gg) fun x => F (y + 8 * x))
theorem ls1 {M} (a : ℕ → Q) (G F : T2 Q) {ln : List ℕ} (h : ∀ y ∈ ln, y = 4294967295 ∨ y < M) : ∑ L ∈ range M, ∑ z ∈ range 64, (lsum ln L fun u => a u * G u z) * F L z =
    (ln.zipIdx.map fun y => if y.1 = 4294967295 then 0 else a y.2 * ∑ z ∈ range 64, G y.2 z * F y.1 z).sum := by
  simp only [lsum, ← List.sum_map_mul_right, ls_comm]
  refine congrArg _ (List.map_congr_left fun y m => ?_)
  have := h _ (List.fst_mem_of_mem_zipIdx m)
  split; simp [*]
  rw [sum_eq_single y.1 (fun L _ e => by simp [e.symm]) fun m => absurd (mem_range.mpr (by omega)) m, mul_sum]; simp [*, mul_assoc]
end Vk
namespace Vs
open Vk VP
variable (s : Vs)
def Bd : Prop := 0 < s.k.P.mp.size ∧ (∀ i ∈ s.k.ord, (s.k.key[i]!).headD 0 < s.k.P.mp.size ∧ (s.k.key[i]!).length ≤ 5 ∧ ∀ y ∈ (s.k.key[i]!).tail, y = 4294967295 ∨ y < 50 * 2 ^ (s.k.LC + 6)) ∧
  ∀ l ∈ s.k.fx.toList, ∀ y ∈ l, y = 4294967295 ∨ y < 50 * 2 ^ (s.k.LC + 6)
def frontG (S : LV) : G (Tm × (LV → Tm)) := s.k.headG S >>= fun F v => let n := len s.sched; let Z := vars v n :: F
  ((tabT 1 Z, fun GV => tabT 2 (Z ++ [GV])), v + n, .chk (tabT 0 Z) :: ins s.k.f.X s.sched v)
def run2 (q : Lv) : G (LV × LV × LV) := let f := s.k.f; f.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 0) >>= fun _ => s.frontG S >>= fun b =>
  (f.levels f.lv 0 P [] b.1 >>= f.tl (fun _ => []) fun GV => [(1, b.2 GV)]) >>= fun z => pure (S, z)
def ref : List Ins := (s.run2 (s.k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) 0).2.2
variable (c : Coin Cell) (dK : Msg → ℕ → Q) (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (t : List LvC)
noncomputable def front (x : Msg) : IP Msg Cell Res := (s.k.head c dK x).bind fun g => VP.ip dK (c.src s.k.f.X) (s.back g.1 (s.ents g.2.1 g.2.2.1) g.2.2.2)
noncomputable def VS : IOP Msg Cell Msg (Msg × List (List Q) × (ℕ → Q)) := (lv0 c dK s.k.f q p).comX dK fun P => .commit 1 <| .read 1 0 fun x => .send (2 * 0) fun _ => (s.front c dK x).andThen fun b =>
  (opnX dK (c.src s.k.f.X) s.k.f.X (lvs c dK s.k.f 1 r t) (lv0 c dK s.k.f q p) 0 2 P (s.wt b) b.v).bind fun o => .ret (x, o)
/-- the extractor -/
noncomputable def ex (T : List (Tab Msg)) (o : Msg × List (List Q) × (ℕ → Q)) : ℕ → ℕ → TowerField.K := s.ln fun i => Coin.cdQ (ext T o.2.2 ((lvs c dK s.k.f 1 r t).map (·.toLv)) (lv0 c dK s.k.f q p).toLv 0 2 o.2.1 i)
structure Good : Prop where
  k : s.k.GoodK q r p t
  num : s.Num
  bd : s.Bd
  ps : ∀ i, ∀ y ∈ s.PS i, y < 2 ^ s.PB
structure GoodU : Prop where
  k : s.k.GoodU q r p t
  num : s.Num
  bd : s.Bd
  ps : ∀ i, ∀ y ∈ s.PS i, y < 2 ^ s.PB
structure Core : Prop where
  k : s.k.GoodH
  num : s.Num
  bd : s.Bd
  ps : ∀ i, ∀ y ∈ s.PS i, y < 2 ^ s.PB
variable {s c q r p t}
theorem GoodU.core (h : s.GoodU q r p t) : s.Core := ⟨⟨h.k.con.1, h.k.sch, h.k.num⟩, h.num, h.bd, h.ps⟩
instance : CoeOut (s.Good q r p t) (s.GoodU q r p t) := ⟨fun h => ⟨h.k.u, h.num, h.bd, h.ps⟩⟩
theorem ents_bd (h : s.Bd) (om nu) : ∀ x ∈ s.ents om nu, x.2.1 < s.nm ∧ x.2.2 / 50 < 2 ^ (s.k.LC + 6) := by
  simp only [ents, nm, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨fun x m => ?_, fun x m y u => ?_⟩
  · have := h.2.1 _ (List.of_mem_zip m).1; revert this; cases s.k.key[x.1]! <;> intro a y u; cases u
    obtain ⟨z, v, e⟩ := List.mem_filterMap.1 u; split at e <;> cases e
    have := a.2.2 _ (List.fst_mem_of_mem_zipIdx v); have := List.snd_lt_add_of_mem_zipIdx v; simp at a ⊢; omega
  · obtain ⟨z, v, e⟩ := List.mem_filterMap.1 u; split at e <;> cases e
    have := h.2.2 _ (List.of_mem_zip m).1 _ (List.fst_mem_of_mem_zipIdx v); have := h.1; dsimp only; omega
theorem ents_sum (h : s.Bd) (w : ℕ → Q) (F : T2 Q) : ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw w L z * F L z =
    ((s.ents (s.k.ord.map (s.k.fw w).2) ((R s.k.fx.size).map fun i => w (s.k.P.w.size + i))).map fun x => x.1 * ∑ z ∈ range 64, s.mp x.2.1 z * F x.2.2 z).sum := by
  have lm : ∀ a ln L (G : ℕ → Q), a * lsum ln L G = lsum ln L fun u => a * G u := fun a ln L G => by simp only [lsum, ← List.sum_map_mul_left, mul_ite, mul_zero]
  simp only [vw, add_mul, sum_add_distrib, ents, List.map_append, List.sum_append, List.map_flatMap, WeightExact.sum_fm, ← List.sum_map_mul_right, ls_comm, (fm_ls _ _ _ _).1]
  refine congrArg₂ _ ?_ ?_
  · rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun i m => ?_)
    have := h.2.1 i m; dsimp only [Function.comp, Prod.map, id]; revert this; cases s.k.key[i]! <;> intro a; simp
    simp only [lm, (fm_ls _ _ _ _).1]; rename_i x _; refine (ls1 (fun _ => (s.k.fw w).2 i) (fun u z => (s.k.P.mp[x]!)[64 * (u / 2) + z]!) F a.2.2).trans ?_
    exact congrArg _ (List.map_congr_left fun y v => by have := List.snd_lt_add_of_mem_zipIdx v; simp at a this; simp only [mp, Nat.mul_add_div two_pos, Nat.mul_add_mod, show y.2 / 2 / 2 = 0 by omega, show y.2 / 2 % 2 = y.2 / 2 by omega, add_zero])
  · rw [show s.k.fx.toList = (R s.k.fx.size).map (s.k.fx[·]!) from List.ext_getElem (by simp [R]) fun i a b => by simp at a; simp [R, a], List.zip_map', List.map_map, sum_R]
    simp only [sum_mul, sum_comm (t := range s.k.fx.size), lm, ← mul_assoc]
    refine sum_congr rfl fun i m => (ls1 (fun j => w _ * if j = 2 ∨ j = 3 ∨ j = 5 then Q.of (2 ^ 64) else 1) (fun _ z => (s.k.P.mp[0]!)[z]!) F (h.2.2 _ (by simp [mem_range.mp m]))).trans ?_
    simp [mp]
theorem front_safe (h : s.Core) (m : 4096 ≤ c.n) {f : ℕ → Q} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x J} (hJ : J < 2 ^ s.LN) (n : let ln := s.ln (fun i => Coin.cdQ (f i)) J; ¬ s.k.P.Sat ln (pubK (dK x) (s.k.ni * J)) (s.k.wval ln (pubK (dK x) (s.k.ni * J)))) :
    Safe (1 / 2 ^ (128 + s.k.f.X)) (fun b => b.v ≠ TowerProofs.ip (s.k.f.LN + 16) (s.Aw b) f) (s.front c dK x) := by
  have hs := c.src_ok h.k.num.1 (by omega); have H := h.k.sch
  generalize hl : s.ln (fun i => Coin.cdQ (f i)) = ln at n
  obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (s.k.f.gg + 3), J = s.k.nat j := by
    have : J / 8 < 2 ^ s.k.f.gg := by rw [LN, pow_add] at hJ; omega
    exact ⟨J / 8 + 2 ^ s.k.f.gg * brev 3 (J % 8), by have := Nat.mul_le_mul_left (2 ^ s.k.f.gg) (Nat.succ_le_of_lt (brev_lt 3 (J % 8))); rw [pow_add, Nat.mul_succ] at *; omega,
      by rw [nat, (dm this _).1, (dm this _).2, brev_brev (by omega)]; omega⟩
  obtain ⟨i, hi, n⟩ : ∃ i < 2 ^ s.k.NRB, TowerProofs.dot (s.k.rk c dK).nt ((s.k.rk c dK).Rw i) (s.k.tabl (ln (s.k.nat j)) (pubK (dK x) (s.k.ni * s.k.nat j)) (s.k.rk c dK).st.length) ≠ 0 := by
    by_contra y; push Not at y
    exact n (sat_of H fun i u t v e => by have := y i u; simp only [rk, e, TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, v, if_true, R, List.length_map, List.length_range] at this; exact this)
  have nm := h.k.num
  have cg := c.draw (g := 5 + s.k.f.X) (π := fun w (i : Fin (s.k.f.gg + 3 + s.k.NRB)) => w (if i < s.k.f.gg then s.k.f.gg - 1 - i else i)) (fun i : Fin (s.k.f.gg + 3 + s.k.NRB) => if i < s.k.f.gg then s.k.f.gg - 1 - i else i) (Equiv.refl _) (fun _ => rfl)
    (fun a b e => Fin.ext (by dsimp only at e; split_ifs at e <;> omega)) (fun i => by split_ifs <;> omega) (by omega) (by positivity) (Coin.dd 5 _ (a := (s.k.f.gg + 3 + s.k.NRB : ℕ)) (by exact_mod_cast nm.2.1))
  refine (safe_bind _ _).mpr (safe_chal (π := (s.k.rk c dK).cg) cg _ (prs_nz _ 1 (s.k.f.gg + 3) (fun y => TowerProofs.dot _ ((s.k.rk c dK).Rw (y / 2 ^ (s.k.f.gg + 3))) (s.k.tabl (ln (s.k.nat (y % 2 ^ (s.k.f.gg + 3)))) (pubK (dK x) (s.k.ni * s.k.nat (y % 2 ^ (s.k.f.gg + 3)))) _))
    ⟨j + 2 ^ (s.k.f.gg + 3) * i, by show _ < 2 ^ (s.k.f.gg + 3 + s.k.NRB) * 1; rw [pow_add _ _ s.k.NRB]; nlinarith, by simpa only [dm hj] using n⟩) fun y z => (stages_safe dK hs (nt := (s.k.rk c dK).nt) (n := s.k.f.gg + 3) (x := fun j => s.k.tabl (ln (s.k.nat j)) (pubK (dK x) (s.k.ni * s.k.nat j)))
      (E := fun j w => TowerProofs.dot (s.k.rk c dK).nt w (s.k.tabl (ln (s.k.nat j)) (pubK (dK x) (s.k.ni * s.k.nat j)) 0) = (s.k.rk c dK).pub x w j + ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw w L z * bt (ln (s.k.nat j) L) z)
      _ _ _ _ (by simp [rk]) (fun j _ => st_ok H _ _ (fun w => ?_) _ le_rfl _) fun e => z ?_).bind fun a y => ?_)
  · have ha := fun (b s' : ℕ) (y : Ix) => toK_bit (K := Q) ((ln (s.k.nat j) (50 * s' + 2 * y.1 + b)).getLsbD (brev 6 y.2))
    have := end_ok (c := c) dK H (ha 0) (ha 1) x j w
    simp only [rk] at this ⊢
    rwa [reix (ha 0) (ha 1) _ (s.k.vw w), show lnOf _ _ = ln (s.k.nat j) from funext fun L => BitVec.eq_of_getLsbD_eq fun z v => by
      have e := lnOf_bit (ha 0) (ha 1) L v
      refine (show ∀ x y : Bool, (toK x : Q) = toK y → x = y from fun x y => by cases x <;> cases y <;> simp [toK]) _ _ (e.trans ?_)
      split <;> dsimp only <;> rw [brev_brev (n := 6) v] <;> congr <;> omega] at this
  · have l : ((List.ofFn y).take (s.k.rk c dK).ln).length = s.k.f.gg + 3 := by simp [rk]
    simp only [Nat.lt_one_iff, exists_eq_left, not_not]
    rw [e, tf_eq, prs_eq, show (eqP ((List.ofFn y).take (s.k.f.gg + 3)) ++ mon ((List.ofFn y).drop (s.k.f.gg + 3))).length = s.k.f.gg + 3 + s.k.NRB by simp [eqP, mon, rk], pow_add, sum_split, sum_comm, mle_eq, TowerProofs.ip, l]
    refine sum_congr rfl fun I m => ?_
    simp only [ten_eq, show ((List.ofFn y).take (s.k.f.gg + 3)).length = _ from l, dm (mem_range.mp m), TowerProofs.dot, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  refine back_safe h.num dK hs (fun i _ => by rw [TF, h.k.cb]; rfl) (fun _ _ => Coin.cdQ_ok.1 _ _) (fun i => Coin.cdQ_ok.2 _ (hf i)) h.ps (ents_bd h.bd _ _) (by simp [unp, y.1, LN]; omega) fun e => y.2.2 ?_
  dsimp only at e
  rw [hl, ← nat_mle y.1] at e
  rw [mle_congr fun j l => (y.2.1 j (y.1 ▸ l)).trans (congrArg _ (ents_sum h.bd _ fun L z => bt (ln (s.k.nat j) L) z)), mle, mle_add, ← mle, ← mle, ← e]
  linear_combination -mle a.1 ((s.k.rk c dK).pub x a.2.1) * two0 (K := Q)
variable (h : s.GoodU q r p t)
include h
theorem safeS (m : 4096 ≤ c.n) : IOP.Safe (1 / 2 ^ (128 + s.k.f.X)) (fun T o => ∀ J < 2 ^ s.LN, let ln := s.ex c dK q r p t T o J
    s.k.P.Sat ln (pubK (dK o.1) (s.k.ni * J)) (s.k.wval ln (pubK (dK o.1) (s.k.ni * J))) ∧ ∀ u < 64 * s.k.f.neu, (KeccakPrograms.gate ln u).2 = KeccakPerm.f (KeccakPrograms.gate ln u).1) (s.VS c dK q r p t) [] := by
  obtain ⟨g, ex⟩ := core_ok dK h.k m
  have nv : (lv0 c dK s.k.f q p).R + (lv0 c dK s.k.f q p).nv = s.k.f.LN + 16 := g.nv.trans (by show 6 + (s.k.f.LN + 10) = _; omega)
  obtain ⟨θ, o⟩ := g.L0
  refine LvX.com_sim (ex _ (.head _)) (fun P hP => osim_stmt fun x => osim_skip (Sim.andThen (R := Eq) (q := s.front c dK x) (g := fun b => (opn dK _ _ _ 0 2 P (s.Aw b) b.v).bind fun o => .ret (x, o)) (fun _ _ x => x.mono fun a y => ⟨a, rfl, y⟩)
    (by rintro b _ rfl; exact (opn_sim _ _ ex g.Ls hP (nv ▸ wt_ext h.num b)).bind _))) _ _ _ (Lv.com_safe _ o fun u P f hp T x e => ?_)
  have op := opn_safe dK g.s.1 (g.s.d 1) _ _ o g.Ls (T := [] ++ [u] ++ [T]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  refine Safe.andThen (φ := fun b => ((∀ i, f i ^ 2 ^ 32 = f i) ∧ ∃ J < 2 ^ s.LN, let ln := s.ln (fun i => Coin.cdQ (f i)) J; ¬ s.k.P.Sat ln (pubK (dK x) (s.k.ni * J)) (s.k.wval ln (pubK (dK x) (s.k.ni * J)))) → b.v ≠ TowerProofs.ip (s.k.f.LN + 16) (s.Aw b) f) ?_
    fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a _ y J l => ⟨?_, fun u v => funext fun i => ?_⟩) (op _ _))
  · exact (em _).elim (fun ⟨a, _, l, n⟩ => (front_safe dK h.core m a l n).mono fun _ a _ => a) fun e => safe_true g.s.1 _ fun _ a => absurd a e
  · rw [show s.ex c dK q r p t T (x, a) = s.ln fun i => Coin.cdQ (f i) from congrArg (fun f : ℕ → Q => s.ln fun i => Coin.cdQ (f i)) y.2.1]; by_contra n; exact z ⟨Core.sub g (hp.sup o) y.2.2, J, l, n⟩ (nv ▸ y.1.symm)
  · have := i.2
    simp only [Vs.ex, KeccakPrograms.gate, ln, KeccakPerm.f, show ∀ i, (50 * u + 2 * i) % 2 = 0 by omega, show ∀ i, (50 * u + 2 * i) / 2 = 25 * u + i by omega, if_true]
    rw [if_neg (by omega), if_pos (by omega), show (50 * u + 2 * i + 1) / 50 = u by omega, show (50 * u + 2 * i + 1) / 2 % 25 = i by omega]; rfl
attribute [local irreducible] headG tl opnX LvX.comX head back sched levels in
theorem runS {C : Cx Msg Cell} (tv : ∀ i < 3, C.tv i = s.tv i) : ∃ o, C.Run (s.VS C.c C.dK q r p t) s.ref (C.x, o) := by
  have hL := hls (C := C) h.k
  unfold VS; generalize lv0 C.c C.dK s.k.f q p = L, lvs C.c C.dK s.k.f 1 r t = Ls at hL
  have key : C.TK (Msg × List (List Q) × (ℕ → Q)) (s.run2 q) (fun t => L.comX C.dK fun P => .commit 1 <| .read 1 0 fun x => .send (2 * 0) fun _ => (s.front C.c C.dK x).andThen fun b =>
      (opnX C.dK (C.c.src s.k.f.X) s.k.f.X Ls L 0 2 P (s.wt b) b.v).bind fun o => t (x, o)) fun z o => o = (C.x, cutL ((L :: Ls).map (·.R)) (C.dl z.2.1), trunc s.k.f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
    refine TK.bind (pins_tk hL.hd) fun P d p => tk_stm fun S l u => TK.bind (R := fun b z => z.v = C.D b.1 ∧ ∀ GV, s.wt z (C.dl GV) = C.D (b.2 GV)) (Tr.bind (head_tr h.core.k l u) fun F z e v k l a x => .chk fun y => ?_) fun b z w => ?_
    · simp only [D_tab, tv 0 (by omega), tv 1 (by omega), tv 2 (by omega), List.map_cons, List.map_append, e, Vs.tv, List.getD_cons_zero, List.getD_cons_succ, List.reverse_reverse, List.headD_cons, List.cons_append, List.nil_append] at x y
      split at y; exact absurd y one_ne_zero
      next o w => exact run_ip (x o (by simp [w])) _ _ _ _ (fun i m => by simp [gd, dl_vars, Cx.vals, m]) w
    · rw [h.k.lv.1, w.1]
      exact TK.bind (levels_tk r Ls 0 q L P d [] _ _ _ _ hL p fun u l _ => (w.2 u).trans (by simp [SS])) fun z o y _ _ _ _ x => x _ (congrArg _ y.2)
  have := key 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [ref, h.k.lv.1]
  exact ⟨_, by simpa using this⟩
#print axioms safeS
#print axioms runS
end Vs
end TowerProofs.ReferenceVerifier
