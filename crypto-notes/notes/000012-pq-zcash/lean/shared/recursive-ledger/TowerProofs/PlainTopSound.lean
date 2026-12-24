import TowerProofs.PlainTop
import TowerProofs.ReferenceAssembled
import TowerProofs.TopComputableTerm
/-! Lemmas for the TOP: the reference refT, section by section. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt IP
attribute [local irreducible] instFintypeQ
variable {Msg Cell γ : Type} [Fintype Cell]
namespace Cx
variable {C : Cx Msg Cell} {f : Fmt}
local notation "S0" => C.c.src f.X
theorem rot_ok {n} {r : LV} (l : r.length = 9 + n + 13) : (rot (9 + n) r).length = 9 + n + 13 ∧ (C.dl (rot (9 + n) r)).drop (9 + n) = (C.dl r).drop (9 + n) ∧ (C.dl (rot (9 + n) r)).take (9 + n) = rot6 ((C.dl r).take (9 + n)) := by
  have e : C.dl (rot (9 + n) r) = rot6 ((C.dl r).take (9 + n)) ++ (C.dl r).drop (9 + n) := by simp only [dl, rot, rot6, List.map_append, List.map_take, List.map_drop]
  have k : (rot6 ((C.dl r).take (9 + n))).length = 9 + n := by simp [rot6, dl_len]; omega
  exact ⟨by simp [rot]; omega, by rw [e, List.drop_left' k], by rw [e, List.take_left' k]⟩
theorem rotP {e} (h : C.HP f e) {rho : LV} (n : rho.length = 9 + f.NT + 13) : (∀ l < 4, ∀ al, e.rot.C l (C.D al) ((C.dl rho).drop (9 + f.NT)) ((C.dl rho).take (9 + f.NT)) =
    C.D (tabT (7 + l) (FP (9 + f.NT) (rot (9 + f.NT) rho) al [1] (f.cfv l (f.euP (rot (9 + f.NT) rho)) (eqt (sl (rot (9 + f.NT) rho) (3 + f.NT) 6)))))) ∧
    ∀ l < 4, 0 < l → ∀ al (q : LV), q.length = 13 → e.rot.W l (C.D al) ((C.dl rho).drop (9 + f.NT)) (C.dl q) = C.D (tabT (3 + l) (FP (9 + f.NT) (rot (9 + f.NT) rho) al (eqt (q.drop 7)) (eqt (q.take 7)))) :=
  have ⟨a, b, c⟩ := rot_ok (C := C) n; ⟨fun l u al => by rw [← h.c l u al _ a, b, c]; rfl, fun l u v al q k => by rw [← h.W l u v al _ q a k, b]; rfl⟩
theorem finT_tr {e} (h : C.HP f e) {l} (hl : l < 4) (al) {rho : LV} (n : rho.length = 9 + f.NT + 13) (v) {u z} (x : u = C.D v) : let r := rot (9 + f.NT) rho
    C.Tr γ (f.fin l v (FP (9 + f.NT) r al [] []) (sl r (3 + f.NT - f.gg) f.gg) (f.euP r) (sl r (3 + f.NT) 6 ++ r.take 3))
      (pslotX C.dK S0 f.X IndexMaps.ns e.rot l ((C.dl rho).take (9 + f.NT), (C.dl rho).drop (9 + f.NT), C.D al, z) u) (C.RL f l) := by
  have ⟨a, b, c⟩ := rot_ok (C := C) n; have := fin_tr (γ := γ) (z := z) h hl al a v x; rwa [b, c] at this
theorem plainT_tr {e} (h : C.HP f e) : ∀ l < 4, ∀ c v, C.Tr γ (f.plainT (l + 1) c v) (playersX C.dK S0 f.X (9 + f.NT) IndexMaps.ns e.rot l (C.dl c) (C.D v)) (C.RLs f (l + 1)) := by
  intro l
  induction l with
  | zero =>
    intro hl c v
    rw [plainT, playersX]
    simp only [pfrontX, PrePcsSections.assoc, IP.bind, check_bind, chal_bind, Nat.succ_ne_zero, if_false, if_true]
    refine (eqr_tr c _ v rfl).bind ?_
    rintro s _ ⟨rfl, n⟩
    refine tr_snd (n := 3) fun m _ => tr_ck (fun z => c2 (by simpa [dK_enc, add_assoc] using z)) (tr_ch fun al => ?_)
    exact (finT_tr h hl al n _ (by simp only [(rotP h n).1 0 hl, dK_enc]; simp [FP, euP, NT]; ring)).bind fun _ _ y => tr_ret (.one y)
  | succ l ih =>
    intro hl c v
    rw [plainT, playersX]
    simp only [pfrontX, PrePcsSections.assoc, IP.bind, check_bind, chal_bind, Nat.succ_ne_zero, if_false, if_true]
    refine (eqr_tr c _ v rfl).bind ?_
    rintro s _ ⟨rfl, n⟩
    refine tr_snd (n := 3) fun m _ => tr_ck (fun z => c2 (by simpa [dK_enc, add_assoc] using z)) (tr_ch fun al => ?_)
    refine tr_snd (n := 1) fun vw _ => (rounds_tr 13 _ (dK_enc _ _)).bind ?_
    rintro q _ ⟨rfl, k⟩
    refine tr_snd (n := 1) fun wv _ => tr_ck (fun z => c2 (by simp only [(rotP h n).2 _ hl l.succ_pos al _ k, dK_enc]; simpa [FP, NT] using z)) ?_
    refine Tr.bind (R := C.RL f (l + 1)) ?_ fun _ _ y => ?_
    · refine finT_tr h hl al n _ ?_
      simp only [(rotP h n).1 _ hl, dK_enc]; simp [FP, euP, NT]; ring
    have := ih (by omega) (s.1.take (9 + f.NT) ++ q.1) (g wv 0)
    rw [dl, List.map_append, List.map_take, ← dK_enc] at this
    refine Tr.map (R := C.RLs f (l + 1)) ?_ fun _ _ z => z.snoc y
    exact this
theorem D_prT (F) : ∀ k i, C.D (prT F k i) = ∏ y ∈ range (2 ^ k), C.D (F (i + y))
  | 0, _ => by simp [prT]
  | k + 1, i => by rw [prT, D_mul, D_prT F k, D_prT F k, pow_succ, mul_two, prod_range_add]; simp only [add_assoc]
theorem D_eqp (a b : LV) : C.D (eqp a b) = ee 0 (C.dl a) (C.dl b) := by rw [eqp, D_prod, ← ee_zip, List.map_map]; simp [Function.comp_def]
theorem tenE_last (de : Q) : ∀ a r : List Q, r.length = a.length + 1 → tenE 0 (eqP a ++ [(1, de)]) r = ee 0 a r * (r.getD a.length 0 * (de + 1) + 1)
  | [], [x], _ => by simp [tenE, ee, eqP]; ring
  | y :: a, x :: r, h => by have := tenE_last de a r (by simpa using h); simp only [ee, eqP, List.map_cons, List.cons_append, tenE, List.length_cons, List.getD_cons_succ] at this ⊢; rw [this]; ring
theorem ptree_tr : ∀ k (c : LV) v, C.Tr γ (f.ptree k c v) (ptreeX C.dK S0 f.X k (C.dl c) (C.D v)) (C.RR (c.length + k))
  | 0, _, _ => tr_ret ⟨rfl, rfl⟩
  | k + 1, c, v => by
    rw [Fmt.ptree, ptreeX, dl_len]
    refine (eqr_tr c _ v rfl).bind ?_
    rintro s _ ⟨rfl, n⟩
    refine tr_snd (n := 2) fun m _ => tr_ck (fun z => c2 (by simpa [dK_enc] using z)) (tr_ch fun t => ?_)
    have := ptree_tr k (s.1 ++ [t]) (dot [(t, g m 0 + g m 1)] (g m 0))
    rwa [show C.dl (s.1 ++ [t]) = C.dl s.1 ++ [C.D t] from List.map_append, show C.D (dot [(t, g m 0 + g m 1)] (g m 0)) = C.D (g m 0) + C.D t * (C.D (g m 0) + C.D (g m 1)) by
      simp only [D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_add]; ring, ← dK_enc, ← dK_enc, List.length_append, n, Nat.add_assoc, Nat.add_comm _ k] at this
theorem tailT_tr {S e} (h : C.HT f [] S e) {v} {rp : LV} {om o ν u} (b : rp.length = f.gg) (k : ∀ rho : LV, rho.length = f.sp → o ν (C.dl rho) = C.D (om rho)) (x : u = C.D v) :
    C.Tr γ (f.tailT v rp om) (tailX C.dK S0 f.X f.sp (10 + lg f.nu) { e with om := o } ν (C.dl rp) (fun _ => 0) u) (C.RK f [] S) := by
  refine (cubs_tr _ v x).bind ?_
  rintro c _ ⟨rfl, n⟩
  refine tr_snd (n := 4) fun m l => tr_ck (fun z => c2 (by simp only [k _ n, dK_enc]; simpa [add_assoc] using z)) (tr_raw (b := 1 + f.X) (n := 2) (π := fun w (i : Fin 2) => w (if 1 = 1 then 2 - 1 - i else i)) fun o l2 w hw => ?_)
  have e : (List.ofFn fun i : Fin 2 => w (if 1 = 1 then 2 - 1 - i else i)) = (C.dl o).reverse := by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp l2; simp [hw, dl, g]
  rw [e]
  refine (rounds_tr _ _ ?_).bind (by rintro r _ ⟨rfl, y⟩; exact tr_ret (h.out _ _ _ _ _ l2 n y b))
  rw [D_ip _ _ _ _ 4 (by omega), D_0, add_zero]
  exact sum_congr rfl fun i t => by rw [dK_enc, (eqt_full o).2 i (by rw [l2]; exact mem_range.mp t), et]; simp
theorem midT_tr {S : LV} {e o c12 lb} {L : ℕ → Q × Q} (h : C.HT f [] S e) (n : lb + 1 ≤ f.sp) (hL : ∀ i < 2 ^ (f.gg + lb), L i = (C.D (g S (2 * i)), C.D (g S (2 * i + 1))))
    (ho : ∀ nu rho : LV, f.sp ≤ nu.length → rho.length = f.sp → o ((C.dl nu).take f.sp) (C.dl rho) = C.D ({ f with cls := fun s => if s = 12 then c12 else f.cls s }.omega nu rho)) :
    C.Tr γ (f.midT c12 lb S) (topX C.dK S0 f.X f.gg f.sp (10 + lg f.nu) (f.sp - 1 - lb) lb { e with om := o } L (C.c.rd (f.gg + lb + f.X) fun w i => w i)
      (C.c.rd (lg (f.gg + f.sp) + f.X) fun w => (w (f.sp + f.gg), fun i => w i, fun i => w (f.sp + i)))) (C.RK f [] S) := by
  refine tr_raw fun c _ w hw => ?_
  have := ptree_tr (C := C) (γ := γ) (f := f) (f.gg + lb) [] (prT (fun i => dot [(g c 1, S.toArray.getD (2 * i + 1) 0)] (g c 0 + S.toArray.getD (2 * i) 0)) (f.gg + lb) 0)
  rw [D_prT, prod_congr rfl fun i m => show _ = w (0 : Fin 2) + (L i).1 + w (1 : Fin 2) * (L i).2 by rw [hL i (mem_range.mp m), hw _ (Fin.is_lt _), hw _ (Fin.is_lt _)]; simp [g]; ring] at this
  refine Tr.bind this ?_
  rintro t _ ⟨rfl, l⟩
  refine tr_raw fun d ld u hu => ?_
  simp only [ofFn_0 f.sp ld hu (by omega), ofFn_w f.sp f.gg ld hu (by omega), hu _ (Nat.lt_succ_self _), hw _ (Fin.is_lt _)]
  refine (cubs_tr _ _ (by simp)).bind ?_
  rintro r _ ⟨rfl, y⟩
  refine tailT_tr h y (fun rho k => ?_) rfl
  have := tenE_last (C.D (g c 1)) (C.dl (List.replicate (f.sp - 1 - lb) 0 ++ t.1.drop f.gg)) (C.dl rho) (by simp [dl_len, l]; omega)
  rw [dl_len, show List.length _ = f.sp - 1 by simp [l]; omega, ← D_g, ← D_eqp] at this
  simp only [ho d rho (by omega) k, D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_add, D_1, D_0, add_zero, ← this]
  simp [D_eqp, swT, eqP, dl]
end Cx
def Fmt.run2T (f : Fmt) (c12 lb : ℕ) (q : Lv) : G (LV × LV × LV) := f.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 14) >>= fun _ => (f.coins 5 (22 + lg f.neu + f.gg) >>= (f.plainT 4 · 0)) >>= fun L =>
  (f.midT c12 lb S >>= fun a => (f.batch [] (f.pubs S a.rl) a L >>= fun b => f.coins 0 32 >>= fun sg => pure (b, sg)) >>= fun b => pure (a, b)) >>= fun b =>
  (f.levels f.lv 0 P [] (f.v0 b.2.1.2.2 b.2.2) >>= f.tl (fun _ => []) fun GV => [(1, f.conj b.1 L b.2.1.1 b.2.1.2.1 b.2.2 GV)]) >>= fun z => pure (S, z)
section
attribute [local irreducible] pins midT Fmt.batch levels Fmt.rounds coins conj plainT pubs eqt eql ip dot ck
theorem runT_eq (f : Fmt) (c12 lb) : f.runT c12 lb = f.run2T c12 lb (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) >>= fun z => pure z.1 := by
  unfold runT run2T pcs tl v0
  simp only [G.assoc, G.pure_bind, List.nil_append]
namespace Cx
variable {C : Cx Msg Cell} {f : Fmt}
local notation "S0" => C.c.src f.X
attribute [local irreducible] tl v0 batchX opnX LvX.comX
theorem run_vt {c12 lb q r L Ls lay} {mid : Msg → IP Msg Cell (ClX Q)} {TF : ℕ → Q} (e : f.lv = q :: r) (hL : C.HLs f 0 0 q r L Ls) (t : ∀ i < 32, TF i = f.TF i)
    (h1 : C.Tr (Msg × List (List Q) × (ℕ → Q)) (f.coins 5 (22 + lg f.neu + f.gg) >>= (f.plainT 4 · 0)) lay (C.RLs f 4))
    (h2 : ∀ S : LV, S.length = f.ns → (∀ i < f.ns, C.dK C.x i = C.D (g S i)) → C.Tr (Msg × List (List Q) × (ℕ → Q)) (f.midT c12 lb S) (mid C.x) (C.RK f [] S)) :
    ∃ o, C.Run (VF C.dK S0 f.X lay 3 1 28 (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF L Ls fun s => (mid s).bind fun k => .ret fun _ => k) (f.refT c12 lb) (C.x, o) := by
  have key : C.TK (Msg × List (List Q) × (ℕ → Q)) (f.run2T c12 lb q) (fun k => L.comX C.dK fun P => .commit 1 <| .read 1 0 fun x => .send (2 * 14) fun _ => lay.andThen fun c =>
      (((mid x).bind fun k => .ret fun _ : ℕ => k).bind fun y => batchX C.dK S0 f.X (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF (1 + (3 + 1)) fun k => if k < 1 then y k else c (k - 1)).andThen fun b =>
      (opnX C.dK S0 f.X Ls L 0 2 P b.1 b.2).bind fun o => k (x, o)) fun z o => o = (C.x, cutL ((L :: Ls).map (·.R)) (C.dl z.2.1), trunc f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
    refine TK.bind (pins_tk hL.hd) fun P d p => tk_stm fun S l s => TK.bind h1 fun Lc o u => ?_
    simp only [PrePcsSections.assoc, IP.bind]
    refine TK.bind (R := fun b z => z.2 = C.D (f.v0 b.2.1.2.2 b.2.2) ∧ ∀ GV : LV, GV.length = f.LN + 16 → z.1 (C.dl GV) = C.D (f.conj b.1 Lc b.2.1.1 b.2.1.2.1 b.2.2 GV))
      (Tr.bind (h2 S l s) fun a y w => ?_) ?_
    · have := (batch_tr (γ := Msg × List (List Q) × (ℕ → Q)) t w u).bind (f := fun b => pure (a, b)) (q := .ret)
        (R' := fun b z => z.2 = C.D (f.v0 b.2.1.2.2 b.2.2) ∧ ∀ GV : LV, GV.length = f.LN + 16 → z.1 (C.dl GV) = C.D (f.conj b.1 Lc b.2.1.1 b.2.1.2.1 b.2.2 GV)) fun _ _ y => tr_ret y
      rwa [bind_ret] at this
    · rintro b ⟨A, _⟩ ⟨rfl, w⟩
      rw [e]
      exact TK.bind (levels_tk r Ls 0 q L P d [] _ A _ _ hL p fun u l _ => (w u l).trans (by simp [SS])) fun z o y _ _ _ _ x => x _ (congrArg _ y.2)
  have := key 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [refT, runT_eq, e]
  exact ⟨_, this⟩
end Cx
end
end TowerProofs.ReferenceVerifier
