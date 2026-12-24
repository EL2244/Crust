import TowerProofs.MaskedTop
/-! The link for the masked TOP: VMT follows refMT. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt IndexMaps WeightExact
attribute [local irreducible] instFintypeQ
namespace Cx
variable {Msg Cell α β γ σ τ : Type} [Fintype Cell] (C : Cx Msg Cell) {f : Fmt} (n : ℕ)
local notation "S0" => C.c.src f.X
def RV (x : PV) (F : Val Q) : Prop := ∀ u d, (∀ p, trunc (2 ^ n) d p = C.D (u p)) → F d = C.D (x u)
def RRT (R : α → β → Prop) (k : ℕ) (a : α × List PV) (b : β × List (AV Q n)) : Prop := R a.1 b.1 ∧ List.Forall₂ (fun x F => C.RV n x F.1) a.2 b.2 ∧ a.2.length = k
def RC (f : Fmt) (c : ClT) (x : ClX Q) : Prop := (∀ r : LV, r.length = 11 → x.U (C.dl r) = C.D (c.U r) ∧ x.pb (C.dl r) = C.D (c.pb r)) ∧ ∀ j (p : LV), x.w j (C.dl p) = C.D (c.w j p)
variable {C n} {x y : PV} {F H : AV Q n} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} {R : α → β → Prop}
theorem RV.add (a : C.RV n x F.1) (b : C.RV n y H.1) : C.RV n (x + y) (F + H).1 := fun u d h => congrArg₂ (· + ·) (a u d h) (b u d h)
theorem RV.smul {c t} (e : c = C.D t) (a : C.RV n x F.1) : C.RV n (t • x) (c • F).1 := fun u d h => (congrArg₂ (· * ·) e (a u d h)).trans (D_mul ..).symm
theorem RV.c {c t} (e : c = C.D t) : C.RV n (pc t) (AV.c c : AV Q n).1 := fun _ _ _ => e
theorem RV.M {k k' i} (m : LV) (e : k' = k := by rfl) : C.RV n (pM sw k m i) (AV.M sw k' (C.dK (C.enc (C.dl m))) i : AV Q n).1 := fun _ _ h => e ▸ congrArg₂ (· + ·) (dK_enc ..) (h _)
theorem RV.ite {c : Prop} [Decidable c] (a : C.RV n x F.1) (b : C.RV n y H.1) : C.RV n (if c then x else y) (if c then F else H : AV Q n).1 := by by_cases e : c; rwa [if_pos e, if_pos e]; rwa [if_neg e, if_neg e]
theorem RV.sum {N} {X : ℕ → PV} {Y : ℕ → AV Q n} (a : ∀ i < N, C.RV n (X i) (Y i).1) : C.RV n (psum N X) (AV.sum N Y).1 := fun u d h => by
  rw [psum, D_sum, List.map_map, sum_R]; exact sum_congr rfl fun i m => a i (mem_range.mp m) u d h
theorem RV.mul {k} (m : LV) : C.RV n (pmul sw sp k m) (AV.mul sw sp k (C.dK (C.enc (C.dl m))) 0 1 : AV Q n).1 := fun u d h => by
  simp only [AV.mul, AV.add_v, AV.smul_v, AV.c_v, AV.pad_v, h, dK_enc, pmul, D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
theorem D_eqb : ∀ (r : LV) i, C.D (eqb r i) = eqT (C.dl r) i
  | [], i => by rw [eqb]; split <;> simp [eqT, dl, *]
  | t :: r, i => by rw [eqb, D_mul, D_eqb r]; split <;> simp [eqT, dl, CharTwo.sub_eq_add, add_comm, *]
theorem D_eeT (j a b) : C.D (eeT j a b) = ee j (C.dl a) (C.dl b) := by rw [eeT, D_prod, ← ee_zip, List.map_map]; simp [Function.comp_def]
theorem RV.zero {F} (a : C.RV n x F) : F 0 = C.D (pz x) := a _ _ fun _ => ite_self _
theorem RV.dual {F} (a : C.RV n x F) {r : LV} (l : r.length = n) : F (eqT (C.dl r)) + F 0 = C.D (dual x r) :=
  congrArg₂ (· + ·) (a _ _ fun p => by rw [D_eqb, trunc]; split; rfl; exact (eqT_big _ _ (by rw [dl_len, l]; omega)).symm) a.zero
theorem rv_get {a b} (h : List.Forall₂ (fun x (F : AV Q n) => C.RV n x F.1) a b) : ∀ i, C.RV n (a.getD i (pc 0)) (b.getD i (AV.c 0)).1 := by
  induction h with
  | nil => exact fun _ => .c rfl
  | cons a _ ih => exact fun i => i.casesOn a ih
theorem tr_res {k K j} (a : C.RV n x F.1) (h : C.Tr γ k K (C.RRT n R j)) : C.Tr γ (gres x k) (resid F K) (C.RRT n R (j + 1)) := h.bind fun _ _ y => tr_ret ⟨y.1, .cons a y.2.1, congrArg _ y.2.2⟩
theorem Tr.bR {R' : σ → τ → Prop} {p P i j} {k : α → G (σ × List PV)} {K} (h : C.Tr γ p P (C.RRT n R i)) (g : ∀ a b, R a b → C.Tr γ (k a) (K b) (C.RRT n R' j)) : C.Tr γ (gbR p k) (bindR P K) (C.RRT n R' (i + j)) :=
  h.bind fun _ _ y => (g _ _ y.1).bind fun _ _ z => tr_ret ⟨z.1, List.rel_append y.2.1 z.2.1, by rw [List.length_append, y.2.2, z.2.2]⟩
theorem tr_0 {a b} (h : R a b) : C.Tr γ (pure (a, [])) (.ret (b, [])) (C.RRT n R 0) := tr_ret ⟨h, .nil, rfl⟩
variable (C n) in
def RP (N : ℕ) (a : LV × PV) (b : List Q × AV Q n) : Prop := b.1 = C.dl a.1 ∧ a.1.length = N ∧ C.RV n a.2 b.2.1
theorem prd_tr {d b N lab} {T : ℕ → PV → LV → Tm → PV} {st : List Q → AV Q n → Msg → Q → AV Q n} (h : ∀ (rs : List Q) v V m r, C.RV n v V.1 → C.RV n (T rs.length v m r) (st rs V (C.enc (C.dl m)) (C.D r)).1) (a : C.RV n x F.1) :
    C.Tr γ (f.prd d b N T x) (roundsL lab ((S0).ch b) (fun _ => 2 * d) st N [] F) (C.RP n N) := by
  have := tr_rep (C := C) (γ := γ) (I := C.RP n) (lab := lab) (len := fun _ => 2 * d) (π := (S0).ch b) (st := st) (F := fun i s => rcv d >>= fun m => f.ch b >>= fun r => pure (s.1 ++ [r], T i s.2 m r))
    (by rintro _ s ⟨_, V⟩ ⟨rfl, rfl, z⟩; exact tr_snd fun m _ => tr_ch fun r => tr_ret ⟨by simp [dl], by simp, dl_len (C := C) s.1 ▸ h _ _ _ m r z⟩) N 0 ([], x) [] F ⟨rfl, rfl, a⟩
  rwa [zero_add] at this
theorem pq_tr (k N) (a : C.RV n x F.1) : C.Tr γ (f.pq sw k N x) (mqX C.dK S0 f.X sw k N F) (C.RP n N) := prd_tr (d := 2) (fun _ _ _ m _ z => (RV.M m).add (.smul rfl ((z.add (.M m)).add (.smul rfl (.M m))))) a
theorem pe_tr (k N lab) (c : LV) (a : C.RV n x F.1) : C.Tr γ (f.pe sw k N c x) (roundsL lab ((S0).ch 1) (fun _ => 4) (fun rs v m r => let M := AV.M sw (k + 2 * rs.length) (C.dK m); v + (C.dl c).getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) N [] F) (C.RP n N) :=
  prd_tr (d := 2) (fun _ _ _ m _ z => (z.add (.smul (D_g ..).symm ((RV.M m).add (.M m)))).add (.smul rfl ((RV.M m).add (.smul rfl (.M m))))) a
theorem pcub_tr (k N lab) (a : C.RV n x F.1) : C.Tr γ (f.pcub sw k N x) (roundsL lab ((S0).ch 2) (fun _ => 6) (fun rs v m r => let M := AV.M sw (k + 3 * rs.length) (C.dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) N [] F) (C.RP n N) :=
  prd_tr (d := 3) (fun _ _ _ m _ z => (RV.M m).add (.smul rfl (((z.add (.M m)).add (.M m)).add (.smul rfl ((RV.M m).add (.smul rfl (.M m))))))) a
theorem dl_rev (l : LV) : C.dl l.reverse = (C.dl l).reverse := List.map_reverse
theorem dl_app (a b : LV) : C.dl (a ++ b) = C.dl a ++ C.dl b := List.map_append
theorem D_wKT (c rp j p) : wKm f.gg f.C f.H (lg f.nu) (C.dl c) (C.dl rp) j (C.dl p) = C.D (f.wKT c rp j p) := by
  simp only [wKm, wKT, D_mul, D_eeT, D_sum, List.map_map, sum_R, dl_rev, dl_take, dl_drop, ic_eq, Function.comp_def, D_fr, D_eqb, et]
  exact congrArg _ (sum_congr rfl fun u _ => congrArg _ (by cases unit .. <;> simp only [Option.elim, D_eqb, dl_drop, D_0]))
theorem D_wPT (r b j p) : wPm f.gg f.C f.NT (C.dl r) (C.dl b) j (C.dl p) = C.D (f.wPT r b j p) := by
  simp only [wPm, wEm, wPT, D_mul, D_eeT, D_sum, List.map_map, sum_R, dl_rev, dl_app, dl_take, dl_drop, ic_eq, Function.comp_def, D_fr, D_eqb, et, List.length_take, List.length_drop, dl_len]
theorem D_w1T (c j p) : w1s (bmT f) (C.dl c) j (C.dl p) = C.D (f.w1T c j p) := by
  simp only [w1s, w1T, D_mul, D_eeT, dl_rev, dl_take, dl_drop, ic_eq, D_fr, D_eqb, D_g]
section
variable {P : SlotProgramsModel.Prog} (h : C.HP f (plE (kl f) P f.NT))
include h
theorem frontT_tr {l} (hl : l < 4) (k) (c : LV) (a : C.RV n x F.1) : C.Tr γ (f.frontT sw sp k l c x) (mfrontX C.dK S0 f.X sw sp (9 + f.NT) (plM f P).rot k l (C.dl c) F)
    (C.RRT n (fun a b => a.1.1.length = 9 + f.NT + 13 ∧ b.1 = ((C.dl a.1.1).take (9 + f.NT), (C.dl a.1.1).drop (9 + f.NT), C.D a.1.2) ∧ C.RV n a.2 b.2.1) 1) :=
  (pe_tr _ _ _ c a).bind (by
    rintro s ⟨_, V⟩ ⟨rfl, e, z⟩
    exact tr_snd (n := 3) fun m _ => tr_res (z.add ((RV.mul m).add (.M m))) (tr_ch fun al => tr_0 ⟨e, rfl, ((RV.M m).add (.smul rfl ((RV.M m).add (.smul rfl (.M m))))).add (.c ((rotP h e).1 l hl al))⟩))
theorem slotT_tr {l} (hl : l < 4) (k) {s : LV × Tm} (e : s.1.length = 9 + f.NT + 13) (a : C.RV n x F.1) : C.Tr γ (f.slotT sw k l s x)
    (mslotX C.dK S0 f.X sw IndexMaps.ns (plM f P).rot k l ((C.dl s.1).take (9 + f.NT), (C.dl s.1).drop (9 + f.NT), C.D s.2) F) (C.RRT n (fun a b => C.RC f a.1 b.1 ∧ C.RV n a.2 b.2.1) 0) :=
  (pq_tr _ _ a).bind (by
    rintro b ⟨_, V⟩ ⟨rfl, u, z⟩
    obtain ⟨r1, r2, r3⟩ := rot_ok (C := C) e
    exact tr_0 ⟨⟨fun r v => ⟨by have := ((h.fin l hl s.2 _ b.1 0 r1 u).2.1 r v).1; rw [r2] at this; exact this, rfl⟩, fun j p => by rw [← D_wPT, dl_take, r3]; rfl⟩, z⟩)
theorem layersT_tr : ∀ l < 4, ∀ (c : LV) x (F : AV Q n), C.RV n x F.1 → C.Tr γ (f.layersT sw sp l c x) (mlayersX C.dK S0 f.X sw sp (9 + f.NT) IndexMaps.ns (plM f P).rot (klp f) l (C.dl c) F)
    (C.RRT n (fun a b => ∀ j, C.RC f (a j).1 (b j).1 ∧ C.RV n (a j).2 (b j).2.1) (2 * l + 1))
  | 0, hl, c, x, F, a => by
    rw [layersT, mlayersX]
    exact (frontT_tr h hl _ c a).bR (j := 0 + 0) (by rintro s ⟨_, V⟩ ⟨e, rfl, z⟩; exact (slotT_tr h hl _ e z).bR fun _ _ y => tr_0 fun _ => y)
  | l + 1, hl, c, x, F, a => by
    rw [layersT, mlayersX, show 2 * (l + 1) + 1 = 1 + (0 + (2 * l + 1 + 0) + 1) by omega]
    refine (frontT_tr h hl _ c a).bR ?_
    rintro s ⟨_, V⟩ ⟨e, rfl, z⟩
    refine tr_snd (n := 1) fun m _ => (pq_tr _ _ (.M m)).bind ?_
    rintro q ⟨_, W⟩ ⟨rfl, u, w⟩
    refine tr_snd (n := 1) fun b _ => tr_res (w.add (.smul (by have := (rotP h e).2 _ hl l.succ_pos s.1.2 _ u; simp only [plM, PlE.rot] at this ⊢; exact this) (.M b))) ((slotT_tr h hl _ e (z.add (.M m))).bR fun _ _ y => ?_)
    have := layersT_tr l (by omega) (s.1.1.take (9 + f.NT) ++ q.1) _ _ (RV.M (sw := sw) (k := klp f (l + 1) + 2 * (9 + f.NT) + 29 + 27) (i := 0) b rfl)
    rw [dl_app, dl_take] at this
    exact this.bR fun _ _ o => tr_0 fun j => by by_cases e : j = l + 1; exacts [by rw [if_pos e, if_pos e]; exact y, by rw [if_neg e, if_neg e]; exact o j]
end
theorem treeT_tr {kt kp} : ∀ k (c : LV) x (F : AV Q n), C.RV n x F.1 → C.Tr γ (f.treeT sw sp kt kp k c x) (mptreeX C.dK S0 f.X sw sp kt kp k (C.dl c) F) (C.RRT n (C.RP n (c.length + k)) k)
  | 0, _, _, _, a => tr_0 ⟨rfl, rfl, a⟩
  | k + 1, c, x, F, a => by
    rw [treeT, mptreeX, dl_len]
    refine (pe_tr _ _ _ c a).bind ?_
    rintro s ⟨_, V⟩ ⟨rfl, e, z⟩
    refine tr_snd (n := 2) fun m _ => tr_res (z.add (.mul m)) (tr_ch fun t => ?_)
    have := treeT_tr (kt := kt) (kp := kp) k (s.1 ++ [t]) _ _ ((RV.M (sw := sw) (k := kp k) (i := 0) m rfl).add (.smul (t := t) rfl ((RV.M (sw := sw) (k := kp k) (i := 0) m rfl).add (.M (sw := sw) (k := kp k) (i := 1) m rfl))))
    rwa [dl_app, List.length_append, e, Nat.add_assoc, Nat.add_comm _ k] at this
theorem postT_tr {S P TB} {w0 w1 : LV} {o0 o1 κ O0 O1 K b} (h : C.HT f [] S (slotE f (kl f) P TB (C.dl S))) (e : ∀ r : LV, r.length = f.sp → O0 (C.dl r) = C.D (o0 r) ∧ O1 (C.dl r) = C.D (o1 r) ∧ K (C.dl r) = C.D (κ r)) (a : C.RV n x F.1) :
    C.Tr γ (f.postT sw S w0 w1 o0 o1 κ b x) (mpostX C.dK S0 f.X sw f.gg f.sp (10 + lg f.nu) (slotM f P TB (C.dl S)) (C.dl w0) (C.dl w1) O0 O1 K (C.D b) F)
      (C.RRT n (fun a b => C.RC f a.1.1 b.1.1 ∧ b.1.2 = C.dl a.1.2 ∧ C.RV n a.2 b.2.1) 1) := by
  refine (pcub_tr _ _ _ a).bind ?_
  rintro y ⟨_, V⟩ ⟨rfl, l, z⟩
  refine (pcub_tr _ _ _ z).bind ?_
  rintro r ⟨_, W⟩ ⟨rfl, u, w⟩
  refine tr_snd (n := 4) fun m _ => tr_res (w.add ((RV.smul (by simp only [D_add, D_mul, D_eqp, e _ u]) ((RV.c (by rw [dK_enc, dK_enc, D_mul])).add (.M m))).add (.smul (by simp only [D_mul, D_eqp, e _ u]) (.M m))))
    (tr_raw (b := 1 + f.X) (n := 2) (π := fun w (i : Fin 2) => w (if 1 = 1 then 2 - 1 - i else i)) fun o l2 w hw => ?_)
  have e : (List.ofFn fun i : Fin 2 => w (if 1 = 1 then 2 - 1 - i else i)) = (C.dl o).reverse := by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp l2; simp [hw, dl, g]
  rw [e]
  refine (pq_tr _ _ (.sum fun i _ => .smul (by rw [D_eqb, dl_rev]) (.ite (.c (dK_enc ..)) (.M m)))).bind ?_
  rintro c ⟨_, U⟩ ⟨rfl, v, t⟩
  exact tr_0 ⟨⟨fun p k => ((h.out o r.1 c.1 y.1 0 l2 u v l).2.1 p k).imp_right (·.trans (D_mul ..).symm), fun j p => D_wKT ..⟩, rfl, t⟩
theorem dl_pick (r : LV) (l) : C.dl (pick 0 r l) = pick 0 (C.dl r) l := by simp only [dl, pick, List.map_map]; exact List.map_congr_left fun _ _ => D_g ..
theorem batchT_tr {k : Mk} {j CL CL' P P'} {TF : ℕ → Q} (tf : ∀ i < 32, TF i = k.f.TF i) (c : ∀ i, C.RV n (CL i) (CL' i : AV Q n).1) (p : ∀ i, C.RC k.f (P i) (P' i)) :
    C.Tr γ (k.f.batchT sw j CL P) (mbatchX C.dK (C.c.src k.f.X) k.f.X sw (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) TF j 6 CL' P') (C.RRT n (fun a b => b.2 = C.D a.2 ∧ ∀ u : LV, b.1 (C.dl u) = C.D (a.1 u)) 2) := by
  have pw6 := fun y => (pw_spec (C := C) y (show 0 < 6 by omega)).2
  refine tr_ch fun mu => (pq_tr _ _ (.sum fun i l => .smul (pw6 _ i l).symm (c i))).bind ?_
  rintro r ⟨_, V⟩ ⟨rfl, l, z⟩
  refine tr_snd (n := 6) fun a _ => tr_res (z.add (.sum fun i t => .smul (pw6 _ i t).symm (.smul (by rw [ReferenceVerifier.R, g_map _ t, ((p i).1 _ l).1]) ((RV.M a).add (.c (by rw [ReferenceVerifier.R, g_map _ t, ((p i).1 _ l).2]))))))
    (tr_ch fun nu => tr_snd (n := 32) fun s ls => tr_res ((RV.sum fun i t => .smul (pw6 _ i t).symm (.M a)).add (.c (by simp only [D_sum, List.map_map, sum_R, Function.comp_def, D_mul, D_eqb, dl_pick, dK_enc])))
      (tr_raw (b := 0 + k.f.X) (n := 32) (π := fun w (i : Fin 32) => w (if 0 = 1 then 32 - 1 - i else i)) fun sg l3 w hw => tr_0 ⟨?_, fun u => ?_⟩))
  · simp only [v0, D_dot, List.map_map, Function.comp_def, D_sum, D_sc, D_fr, D_0, add_zero, dK_enc, zero_ne_one, if_false]
    rw [sum_idx fun y j => C.D y * ((s.zipIdx).map fun x => k.f.TF x.2 * C.D x.1 ^ 2 ^ j).sum, l3, sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [hw _ j.2, sum_idx fun y i => k.f.TF i * C.D y ^ 2 ^ (0 + j.1), ls]
    exact congrArg _ (sum_congr rfl fun i u => by rw [tf i (mem_range.mp u)]; simp)
  · simp only [D_sum, List.map_map, sum_R, Function.comp_def, D_mul, D_eeT, dl_pick, D_fr, zero_ne_one, if_false, ← (p _).2, dl_take, dl_drop]
    rw [sum_range (n := 32)]
    exact sum_congr rfl fun j _ => by rw [hw _ j.2, sum_congr rfl fun i (t : i ∈ range 6) => by rw [← pw6 nu i (mem_range.mp t)]]; rfl
theorem foldT_tr {L : LvX Q Cell Msg} {q : Lv} {P d v A0 j rs} {Fs : ℕ → Val Q} (n2 : L.np = q.np) (n6 : L.fch = C.c.rd (q.gf + f.X) (· 0))
    (p : ∀ i < q.np, C.Eta f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i)) (c : ∀ i, C.RV L.nv (rs.getD i (pc 0)) (Fs i)) :
    C.Tr γ (f.foldT sw q j P v rs) (mfoldX C.dK f.X sw L (C.c.rd (2 + f.X) (· 0)) j d A0 (C.D v) Fs) fun a b => a.1.length = 7 ∧ b.1 = C.dl a.1 ++ [C.D a.2.2.2.1] ∧
      (∃ F : Val Q, C.RV L.nv a.2.1 F ∧ b.2.1 = fun r => A0 (C.dl a.1 ++ r) + C.D a.2.2.2.1 * (F (eqT r) + F 0 - A0 (C.dl a.1 ++ r))) ∧
      b.2.2.1 = C.D (Fmt.quad (pz a.2.1) a.2.2.1 a.2.2.2.1) ∧ ∀ i < q.np, b.2.2.2 i = C.D (g a.2.2.2.2 i) := by
  rw [foldT, mfoldX, n2, n6, show 4 + 2 * q.np = 2 * (2 + q.np) by omega]
  refine Tr.bind (tr_rep (I := fun i (a : LV × PV × LV) (b : List Q × Val Q × (ℕ → Q)) => a.1.length = i ∧ b.1 = C.dl a.1 ∧ C.RV L.nv a.2.1 b.2.1 ∧ (i ≤ 7 → ∀ u < q.np, b.2.2 u = C.D (g a.2.2 u))) ?_ 7 0 _ _ _
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ u l => (p u l).2.1⟩) ?_
  · rintro _ ⟨zs, u, al⟩ ⟨_, U, bl⟩ ⟨rfl, rfl, e1, e2⟩
    dsimp only at e1 e2 ⊢
    rw [dl_len, show (if zs.length = 0 then 4 else 2 * (2 + q.np)) = 2 * if zs.length = 0 then 2 else 2 + q.np by split <;> rfl]
    refine tr_snd fun m _ => tr_ch fun r => tr_ret ⟨by simp, by simp [dl], fun a b h => ?_, fun o i t => ?_⟩
    · have k := fun i => RV.M (C := C) (n := L.nv) (sw := sw) (k := j + 2 * zs.length) (i := i) m rfl a b h
      simp only [AV.M_v] at k
      show quad _ _ _ _ = C.D (_ + r * (u a + _ + r * _))
      rw [k, k, e1 a b h]; simp only [quad, tw, CharTwo.sub_eq_add, D_add, D_mul]; ring
    · dsimp only; rw [ReferenceVerifier.R, g_map _ t, (p i t).1.1 _ (by omega), e2 (by omega) i t, CharTwo.sub_eq_add, (p i t).2.2, dK_enc]
      cases zs <;> simp [dl] <;> ring
  rintro ⟨zs, u, al⟩ ⟨_, U, bl⟩ ⟨l, rfl, e1, e2⟩
  refine tr_ch fun be => tr_snd fun m _ => tr_ch fun zm => ?_
  have key : C.RV L.nv (psum 3 (fun i => g (pw be 4).tail i • rs.getD i (pc 0)) + u) (comb (C.D be) U 3 Fs) := fun a b h => congrArg₂ (· + ·) (by
    rw [psum]; show _ = C.D _; rw [D_sum, List.map_map, sum_R]; exact sum_congr rfl fun i t => by rw [c i a b h, ← pw_tail be 3 (mem_range.mp t)]; exact (D_mul ..).symm) (e1 a b h)
  refine tr_ret ⟨l, rfl, ⟨_, key, rfl⟩, ?_, fun i t => ?_⟩
  · dsimp only; rw [← D_quad, key.zero, dK_enc, dK_enc]
  · dsimp only at e2 ⊢; rw [ReferenceVerifier.R, g_map _ t, (p i t).1.2.1, e2 le_rfl i t, dK_enc, CharTwo.sub_eq_add]; simp; ring
variable {P TB D lb q u r p v s} (h : GoodT f P TB D lb q u r p v s)
include h
theorem qchT (n : q.fb = 1 ∧ q.np = 14) (un : Msg → ℕ → Q) : let L := lvM C.c un f q p; ∃ π : (ℕ → Q) → L.Q, L.qch = C.c.rd q.gq (fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))) ∧
    ∀ (o : LV) (w : ℕ → Q), o.length = q.t + (q.t + 3) / 4 + q.np → (∀ i < o.length, w i = C.D (g o i)) → (qsT q o).length = q.t ∧
      List.Forall₂ (fun x (u : Fin L.c.n) => C.pos (bitM x) = u ∧ ∀ GV : LV, GV.length = f.LN + 16 → L.ge u (C.dl (GV.drop 7)) = C.D (f.geT 7 GV x)) (qsT q o) (L.ps (π w)) := by
  obtain ⟨-, -, l1, l2, l3, l4, -⟩ := h.lv
  · obtain ⟨_, nco, lk, _, _, _, _⟩ := q; obtain ⟨_, _, nv, k, _, _, _, _, _, _, _, _, _, _, _⟩ := p
    dsimp only [Num] at n l1 l2 l3 l4; obtain ⟨rfl, rfl, rfl, rfl, l2⟩ := l2; obtain ⟨rfl, rfl⟩ := n
    obtain ⟨π, a, b⟩ := (hL C (f := f) (q := ⟨1, nco, lk, _, _, _, 14⟩) (a0 := 0) (d := 0) (D := 0) (G := 0) h.ok.1 ⟨by show 0 + 7 + (8 + 2 + (nv - 10)) = f.LN + 16; omega, l2.2.2.2.2.2.1, l2.2.1, l2.2.2.1, fun _ => rfl⟩
      (pinC C h.ok.1 (nv := nv) ⟨by show f.LN + 16 = _; omega, l1, by norm_num⟩)).qch
    refine ⟨π, a, fun o w c d => ⟨(b o w c d).1, ((List.forall₂_and_left _ _).mpr ⟨fun x m => (?_ : bitM x = bitsT x), (b o w c d).2⟩).imp fun _ _ e => e.1 ▸ e.2⟩⟩
    obtain ⟨⟨y, i⟩, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨gi, -, m⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx m')
    split_ifs at m; swap; · cases m
    obtain ⟨_, -, e⟩ := List.mem_map.mp m; cases e
    exact congrArg (_, ·) (List.map_congr_left fun j l => by simp only [R, List.mem_range] at l; simp [show 32 * (i % 4) + j < 128 by omega])
theorem pinsT (n : q.np = 14) (un : Msg → ℕ → Q) : C.TK γ ({ f with LN := f.LN + 1 }.pins 0 0 q) ((lvM C.c un f q p).comX C.dK) fun P d => P.1.length = q.np ∧ ∀ i < q.np, C.Eta f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i) :=
  fun k kk is a x => .com (by
  obtain ⟨-, -, l1, l2, l3, l4, -⟩ := h.lv
  have e : (lvM C.c un f q p).pin = C.c.rd (q.gf + f.X) fun w (a : Fin 14) => ((fun i : Fin (8 + 8) => w (pix p.nv i + (8 + p.nv) * a)), fun i : Fin (p.nv - 10) => w (17 + i + (8 + p.nv) * a)) := by rw [← l2.2.2.2.1, ← l2.1]; rfl
  have n2 : (lvM C.c un f q p).np = q.np := n.symm
  simp only [pins, n2, e, if_neg (show q.np ≠ 0 by omega)] at x ⊢
  rw [show 4 * q.np = 2 * (q.np + q.np) by omega]
  refine tr_raw (C := C) (γ := γ) (R := fun (P : List LV × LV × LV) (d : Pd Q) => P.1.length = q.np ∧ ∀ i < q.np, C.Eta f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i))
    (b := q.gf + f.X) (n := q.np * (f.LN + 1 + 16 - 0)) (fun o lo w hw => ?_) k kk is a x
  refine tr_snd2 fun a d la _ => tr_ret ⟨by simp [ReferenceVerifier.R], fun j t => ?_⟩
  have : (((ReferenceVerifier.R q.np).map ({ f with LN := f.LN + 1 }.ptT 0 0 o)).getD j []) = { f with LN := f.LN + 1 }.ptT 0 0 o j := by simp [ReferenceVerifier.R, List.getD, t]
  exact ⟨(congrArg (C.Eta f _) this).mpr (pinM h.ok.1 ⟨l4, l1⟩ o w (n ▸ lo) (lo ▸ hw) j (n ▸ t)), (dK_enc _ _).trans (by rw [g_left _ (by omega)]), (dK_enc _ _).trans (by rw [← la, g_app])⟩)
end Cx
end TowerProofs.ReferenceVerifier
