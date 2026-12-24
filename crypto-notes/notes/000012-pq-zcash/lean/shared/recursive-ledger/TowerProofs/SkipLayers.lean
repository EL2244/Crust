import TowerProofs.ReferenceSections
import TowerProofs.SkipHypotheses
/-! The skip layers. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Cx
variable {Msg Cell α β γ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {R : α → β → Prop}
local notation "S0" => C.c.src f.X
theorem tr_dv {a b} {F : Tm → G α} {P : Prop} {_ : Decidable P} {q} (e : C.D b ≠ 0 → P) (h : C.Tr γ (F (.div a b)) q R) : C.Tr γ (dv a b >>= F) (check P q) R :=
  fun _ k l x y => .nz fun z => by rw [check, if_pos (e z)]; exact h _ k l x y
theorem rev_et {c : LV} (l : c.length = 3) (F : ℕ → Q) : ∑ j ∈ range 8, eqT (C.dl c) j * F (rev3 j) = ∑ j ∈ range 8, C.D (g (eqt c) j) * F j := by
  rw [sum_congr rfl fun j t => show C.D (g (eqt c) j) * F j = et (C.dl c) j * F j by rw [(eqt_full c).2 j (by rw [l]; exact mem_range.mp t)]]
  obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.mp l
  simp [sum_range_succ, rev3, et, dl, eqT]; ring
theorem tenE_app (j) (l' r') : ∀ (l : List (Q × Q)) (r : List Q), l.length = r.length → tenE j (l ++ l') (r ++ r') = tenE j l r * tenE j l' r'
  | [], [], _ => by simp [tenE]
  | _ :: l, _ :: r, h => by simp [tenE, tenE_app j l' r' l r (by simpa using h), mul_assoc]
theorem one_eq (j) (x y : Q) : (1 + y) * (1 + x) ^ 2 ^ j + y * x ^ 2 ^ j = x ^ 2 ^ j + y + 1 := by
  simp only [add_pow_char_pow, one_pow]; linear_combination (y * x ^ 2 ^ j) * tw
theorem idx_eq (j) (F : Tm × ℕ → Tm) : ∀ (a r : LV) k, r.length = a.length → (∀ u i, i < a.length → F (u, k + i) = fr (g r i) j + u + 1) →
    (((a.zipIdx k).map F).map C.D).prod = tenE j (eqP (C.dl r)) (C.dl a)
  | [], [], _, _, _ => rfl
  | u :: a, x :: r, k, l, h => by
    have := idx_eq j F a r (k + 1) (by simpa using l) fun u i t => by rw [add_assoc, add_comm 1]; exact h u (i + 1) (by simpa using t)
    simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, this, show F (u, k) = _ from h u 0 (by simp), dl, eqP, tenE, one_eq]; simp [g]
theorem wt_eq (j x) {n} {rho r q : LV} (t sx) (a : rho.length = n + 13) (b : r.length = n) (c : 6 ≤ q.length) :
    C.D (prod x (rho.zipIdx.map fun (u, i) => if i < n + 6 then fr (if i < n then g r i else g q (i - n)) j + u + 1 else u * fr (if i = n + 6 then sx else fr t (n + 12 - i)) j + u + 1)) =
      C.D x * tenE j (wtP (C.dl r) ((C.dl q).take 6) (C.D sx) (C.D t)) (C.dl rho) := by
  obtain ⟨r1, r2, r3, rfl, l1, l2, l3⟩ : ∃ r1 r2 r3 : LV, rho = r1 ++ (r2 ++ r3) ∧ r1.length = n ∧ r2.length = 6 ∧ r3.length = 7 :=
    ⟨rho.take n, (rho.drop n).take 6, (rho.drop n).drop 6, by rw [List.take_append_drop, List.take_append_drop], by simp; omega, by simp; omega, by simp; omega⟩
  rw [D_prod, List.zipIdx_append, List.zipIdx_append, List.map_append, List.map_append, List.map_append, List.map_append, List.prod_append, List.prod_append,
    idx_eq j _ r1 r 0 (by omega) fun u i t => by simp only [zero_add]; rw [if_pos (by omega), if_pos (by omega)],
    idx_eq j _ r2 (q.take 6) _ (by simp; omega) fun u i t => by
      simp only [zero_add, l1]; rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; simp [g, List.getD, List.getElem?_take_of_lt (l2 ▸ t)],
    wtP, show C.dl (r1 ++ (r2 ++ r3)) = C.dl r1 ++ (C.dl r2 ++ C.dl r3) by simp [dl], tenE_app _ _ _ _ _ (by simp [eqP, dl]; omega), tenE_app _ _ _ _ _ (by simp [eqP, dl]; omega), dl, dl, dl, List.map_take, l1, l2]
  iterate 7 (obtain _ | ⟨_, r3⟩ := r3; · cases l3)
  cases List.length_eq_zero_iff.mp (by simpa using l3 : r3.length = 0)
  simp only [zero_add, List.zipIdx, add_assoc, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.add_lt_add_iff_left, Nat.reduceLT, if_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff, if_true, Nat.add_sub_add_left, Nat.reduceSub,
    dl, tenE, List.prod_cons, List.prod_nil, D_add, D_mul, D_fr, D_1, lt_irrefl, one_pow]
  ring
def frontG (f : Fmt) (l : ℕ) (tau o q r : LV) (t sx v : Tm) (K : Tm → LV → Tm → Tm → G α) : G α := do
      let NE := f.NE; let y ← rcv 7; let gp := pw (← f.ch 3) 8; let c3 ← f.rounds 3 (ip gp (y ++ [fr v 7 + sum ((ReferenceVerifier.R 7).map fun j => fr (g y j) (7 - j))])); let b ← rcv 254; let gj := eqt c3.1
      let gt := (ReferenceVerifier.R 8).map fun j => g gj j * (g gp j * sum ((ReferenceVerifier.R 4).map fun i => .sc (f.th i) (fr (g tau i) j)))
      let i0 ← dv 1 (dot ((ReferenceVerifier.R 8).map fun j => (g gt j, fr (g o 0) j))); let b := ip gt ((ReferenceVerifier.R 8).map fun j => ip o.tail b 0 j) c3.2 * i0 :: b
      let z ← f.ch 8; say (.nz (fr (sT z) 1 + sT z))
      let c ← f.cubs (NE + 13) ((sT z + 1) * ip (f.LT z) (b ++ [sum b])); let rho := c.1
      let gj := (ReferenceVerifier.R 8).map fun j => prod (g gj j) (rho.zipIdx.map fun (u, i) => if i < NE + 6 then fr (if i < NE then g r i else g q (i - NE)) j + u + 1 else u * fr (if i = NE + 6 then sx else fr t (NE + 12 - i)) j + u + 1)
      let m ← rcv 3; ck [(sum gj, dot [(g m 0, g m 1)] (g m 2))] c.2; let al ← f.ch 2
      K z rho al (dot [(al, g m 0), (fr al 1, g m 1)] (g m 2) + tabT (7 + l) (FP NE rho al [1] (f.cfv l (f.euS rho) ((ReferenceVerifier.R 64).map fun k => g ((f.LT z).take 128) (2 * k) + g ((f.LT z).take 128) (2 * k + 1)))))
def finS (f : Fmt) (l : ℕ) (z : Tm) (rho : LV) (al v : Tm) : G Cl := f.fin l v (FP f.NE rho al [] []) ((f.reT rho).drop (f.NE - f.gg)) (f.euS rho) ((f.LT z).take 128)
def nextG (f : Fmt) (l : ℕ) (z : Tm) (rho : LV) (al v : Tm) : G (List Cl) := do
      let vw ← rcv 1; let q ← f.rounds 7 (g vw 0); let b ← rcv 64; ck [] (q.2 + tabT (3 + l) (FP f.NE rho al b (eqt q.1)))
      let c ← finS f l z rho al (v + g vw 0)
      let x ← dv 1 (g q.1 6 + 1); let t ← f.ch 6
      (· ++ [c]) <$> f.layers l ((ReferenceVerifier.R 4).map fun i => .con (f.v i)) ((f.LT z).take 128) q.1 (rho.take f.NE) t (g q.1 6 * x) (x * ip (pw t 8) ((ReferenceVerifier.R 8).map fun i => ip (pw t 8) (sl b (8 * i) 8)) 0 3)
theorem layers_eq (l tau o q r t sx v) : f.layers (l + 1) tau o q r t sx v = frontG f l tau o q r t sx v fun z rho al v => if l = 0 then (fun c => [c]) <$> finS f l z rho al v else nextG f l z rho al v := by
  simp only [layers, frontG, nextG, finS, sT, Fmt.LT, FP, euS, reT]
variable {Y e} (h : C.HS f Y e)
include h
theorem front_tr {l} (hl : l < 4) {tau o q r : LV} {t sx v τ o' u} {K : Tm → LV → Tm → Tm → G α} {P} (a : ∀ i < 4, τ i = C.D (g tau i)) (b : o.length = 128 ∧ ∀ d < 128, o' d = C.D (g o d))
    (c : r.length = f.NE ∧ 6 ≤ q.length) (x : u = C.D v)
    (k : ∀ z (rho : LV) al v', C.NZ z → rho.length = f.NE + 13 → C.Tr γ (K z rho al v') (P (C.D z, (C.dl rho).take f.NE, (C.dl rho).drop f.NE, C.D al, C.D v')) R) :
    C.Tr γ (frontG f l tau o q r t sx v K)
      ((frontX C.dK S0 f.X Y f.NE e l τ o' (wtP (C.dl r) ((C.dl q).take 6) (C.D sx) (C.D t)) u).bind P) R := by
  subst x
  unfold frontG
  simp only [frontX, coreX, PrePcsSections.assoc, IP.bind, check_bind, chal_bind]
  refine tr_snd (n := 7) fun y ly => tr_ch fun ga => Tr.bind (R := C.RR 3) (rounds_tr 3 _ ?_) ?_
  · have p := pw_spec (C := C) ga (show 0 < 8 by omega)
    rw [D_ip _ _ _ _ 8 (by omega), D_0, add_zero]
    refine sum_congr rfl fun j t => ?_
    have t := mem_range.mp t
    rw [p.2 j t, pow_zero, pow_one]; congr 1; split
    · rw [dK_enc]; simp [g, List.getD, List.getElem?_append_left (ly ▸ ‹j < 7›)]
    · obtain rfl : j = y.length := by omega
      simp [g, List.getD, sum_R, Function.comp_def, dK_enc]
  rintro c3 _ ⟨rfl, l3⟩
  refine tr_snd (n := 254) fun bb lb => ?_
  generalize hg : ((ReferenceVerifier.R 8).map fun j => g (eqt c3.1) j * (g (pw ga 8) j * sum ((ReferenceVerifier.R 4).map fun i => .sc (f.th i) (fr (g tau i) j)))) = gt
  have lg : gt.length = 8 := by simp [← hg, ReferenceVerifier.R]
  have A : ∀ d < 128, (mle (C.dl c3.1) fun j => Y.cj (C.D ga) τ o' (rev3 j) d) = ∑ j ∈ range 8, C.D (g gt j) * C.D (g o d) ^ 2 ^ j := fun d t => by
    rw [mle_eq, TowerProofs.ip, dl_len, l3]
    refine (rev_et l3 fun j => Y.cj (C.D ga) τ o' j d).trans (sum_congr rfl fun j u => ?_)
    have u := mem_range.mp u
    rw [← hg, show ReferenceVerifier.R 8 = List.range 8 from rfl, g_map _ u, LC.cj, b.2 d t, D_mul, D_mul, (pw_spec ga (by omega)).2 j u, D_sum, List.map_map, sum_R,
      sum_congr rfl fun i s => show τ i ^ 2 ^ j * Y.TH i = _ by rw [a i (mem_range.mp s), (h.con i (mem_range.mp s)).1, mul_comm, ← D_fr]]
    simp only [Function.comp_def, D_sc]; ring
  have A0 : C.D (dot ((ReferenceVerifier.R 8).map fun j => (g gt j, fr (g o 0) j))) = _ := ((A 0 (by omega)).trans (by simp [sum_R, Function.comp_def])).symm
  refine tr_dv (fun z => A0 ▸ z) (tr_ch fun z => tr_nz fun nz => Tr.bind (R := C.RR (f.NE + 13)) (cubs_tr _ _ ?_) ?_)
  · generalize hb : (ip gt ((ReferenceVerifier.R 8).map fun j => ip o.tail bb 0 j) c3.2 * Tm.div 1 (dot ((ReferenceVerifier.R 8).map fun j => (g gt j, fr (g o 0) j)))) :: bb = b'
    have l' : b'.length = 255 := by simp [← hb, lb]
    have bv : ∀ d, LC.bv (fun d => mle (C.dl c3.1) fun j => Y.cj (C.D ga) τ o' (rev3 j) d) (C.D c3.2) (C.dK (C.enc (C.dl bb))) d = C.D (g b' d) := fun d => by
      subst hb; cases d with
      | succ d => exact dK_enc _ _
      | zero =>
        show _ = C.D (_ * _)
        rw [LC.bv, D_mul, D_div, A0, D_1, one_mul, div_eq_mul_inv, D_ip _ _ _ _ 8 (by omega), add_comm]
        refine congrArg (fun u => (u + _) * _) ?_
        rw [sum_congr rfl fun d t => by rw [A (d + 1) (by have := mem_range.mp t; omega), sum_mul], sum_comm]
        refine sum_congr rfl fun j t => ?_
        rw [ReferenceVerifier.R, g_map _ (mem_range.mp t), D_ip _ _ _ _ 127 (by simp [b.1]), D_0, add_zero, mul_sum]
        exact sum_congr rfl fun d _ => by rw [dK_enc, show g o.tail d = g o (d + 1) by simp [g]]; ring
    simp only [bv]
    rw [D_mul, D_ip _ _ _ _ 256 (by simp [l']), D_0, add_zero, mul_sum]
    refine sum_congr rfl fun d t => ?_
    have t := mem_range.mp t
    rw [(h.lag z nz).1 d t, pow_zero, pow_one, mul_assoc]; congr 2; split
    · simp [g, List.getD, List.getElem?_append_left (l' ▸ ‹d < 255›)]
    · obtain rfl : d = b'.length := by omega
      rw [← l', ← sum_g]; simp [g, List.getD]
  rintro s _ ⟨rfl, n⟩
  refine tr_snd (n := 3) fun m _ => tr_ck (fun w => c2 ?_) (tr_ch fun al => ?_)
  · rw [← w, rev_et l3 fun j => tenE j _ _]
    simp only [D_prs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_sum, List.map_map, sum_R, Function.comp_def, wt_eq _ _ _ _ n c.1 c.2, D_dot, dK_enc, add_zero]
  · convert k z s.1 al _ nz n using 6
    rw [h.c l hl al z _ nz n]; simp only [dK_enc, D_add, D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_fr]; ring
theorem slot_tr {l} (hl : l < 4) (al z) {rho : LV} (nz : C.NZ z) (n : rho.length = f.NE + 13) (v) {u w} (x : u = C.D v) :
    C.Tr γ (finS f l z rho al v)
      (slotX C.dK S0 f.X IndexMaps.ns e l (C.D z, (C.dl rho).take f.NE, (C.dl rho).drop f.NE, C.D al, w) u) (C.RL f l) :=
  Tr.bind (R := C.RR (IndexMaps.ns l)) (rounds_tr (IndexMaps.ns l) v x) (by rintro b _ ⟨rfl, k⟩; exact tr_ret (h.fin l hl al z _ _ _ nz n k))
attribute [local irreducible] layers frontG finS Fmt.LT sT
theorem layers_tr : ∀ l < 4, ∀ (tau o q r : LV) t sx v τ o' u, (∀ i < 4, τ i = C.D (g tau i)) → (o.length = 128 ∧ ∀ d < 128, o' d = C.D (g o d)) → (r.length = f.NE ∧ 6 ≤ q.length) → u = C.D v →
    C.Tr γ (f.layers (l + 1) tau o q r t sx v) (layersX C.dK S0 f.X Y f.NE IndexMaps.ns e l τ o' (wtP (C.dl r) ((C.dl q).take 6) (C.D sx) (C.D t)) u) (C.RLs f (l + 1)) := by
  intro l
  induction l with
  | zero =>
    intro hl tau o q r t sx v τ o' u a b c x
    rw [layers_eq, layersX]
    refine front_tr h hl a b c x fun z rho al v nz n => ?_
    rw [if_pos rfl]; exact Tr.map (slot_tr h hl al z nz n v rfl) fun _ _ => .one
  | succ l ih =>
    intro hl tau o q r t sx v τ o' u a b c x
    rw [layers_eq, layersX]
    refine front_tr h hl a b c x fun z rho al v nz n => ?_
    rw [if_neg l.succ_ne_zero, nextG]
    refine tr_snd (n := 1) fun vw _ => Tr.bind (R := C.RR 7) (rounds_tr 7 _ (dK_enc _ _)) ?_
    rintro p _ ⟨rfl, k⟩
    refine tr_snd (n := 64) fun bb lb => tr_ck (fun w => (c2 ?_).symm) (Tr.bind (R := C.RL f (l + 1)) (slot_tr h hl al z nz n _ (by rw [dK_enc]; rfl)) fun _ _ y => ?_)
    · rw [funext (dK_enc (C := C) bb), h.W _ hl l.succ_pos al _ _ _ n k lb]; simpa using w
    refine tr_dv (fun w => by rwa [← D_g, add_comm]) (tr_ch fun th => Tr.map (R := C.RLs f (l + 1)) ?_ fun _ _ w => w.snoc y)
    have := ih (by omega) ((ReferenceVerifier.R 4).map fun i => .con (f.v i)) ((f.LT z).take 128) p.1 (rho.take f.NE) th (g p.1 6 * .div 1 (g p.1 6 + 1))
      (.div 1 (g p.1 6 + 1) * ip (pw th 8) ((ReferenceVerifier.R 8).map fun i => ip (pw th 8) (sl bb (8 * i) 8)) 0 3) Y.RV (Y.lag 7 (C.D z))
      ((∑ z ∈ range 64, C.D th ^ z * C.dK (C.enc (C.dl bb)) z) / (1 + (C.dl p.1).getD 6 0)) (fun i s => by rw [ReferenceVerifier.R, g_map _ s, (h.con i s).2]; rfl)
      ⟨by simp [Fmt.LT, ReferenceVerifier.R], fun d s => by rw [(h.lag z nz).2 d s]; simp [g, List.getD, List.getElem?_take_of_lt s]⟩ ⟨by simp [n], by omega⟩ (by
        have w := pw_spec (C := C) th (show 0 < 8 by omega)
        rw [← D_g, D_mul, D_div, D_add, D_1, one_mul, div_eq_mul_inv, mul_comm, add_comm, D_ip _ _ _ _ 8 (by omega), D_0, add_zero, show 64 = 8 * 8 from rfl, sum_split]
        refine congrArg _ (sum_congr rfl fun i s => ?_)
        rw [ReferenceVerifier.R, g_map _ (mem_range.mp s), w.2 i (mem_range.mp s), D_ip _ _ _ _ 8 (by omega), D_0, add_zero, mul_sum]
        refine sum_congr rfl fun j s => ?_
        have s := mem_range.mp s
        rw [w.2 j s, dK_enc, show g (sl bb (8 * i) 8) j = g bb (j + 8 * i) by simp [g, sl, List.getD, List.getElem?_take_of_lt s, add_comm]]; ring)
    rw [show C.D (g p.1 6 * .div 1 (g p.1 6 + 1)) = (C.dl p.1).getD 6 0 / (1 + (C.dl p.1).getD 6 0) by rw [← D_g, add_comm, div_eq_mul_inv]; simp, show C.dl (rho.take f.NE) = _ from List.map_take] at this
    exact this
/-- all skip layers, with the first coins -/
theorem skip_tr : C.Tr γ (do let c ← f.coins 8 (17 + f.NE); f.layers 4 (eqt (c.take 2)) (eqt (sl c 2 7)) (sl c 9 7) (c.drop 17) (g c 16) (fr (g c 16) 6) 0)
    (runX C.dK S0 f.X Y f.NE IndexMaps.ns e (C.c.rd (8 + f.X) fun w => (w 16, fun i => w (9 + i), fun i => w (17 + i), fun i => w (1 - i), fun i => w (8 - i))) 3) (C.RLs f 4) := by
  refine tr_raw fun c l w hw => ?_
  have e1 : (List.ofFn fun i : Fin 2 => w (1 - i)) = (C.dl (c.take 2)).reverse := by rw [dl, List.map_take, ← dl, ← ofFn_0 2 l hw (by omega)]; rfl
  have e2 : (List.ofFn fun i : Fin 7 => w (8 - i)) = (C.dl (sl c 2 7)).reverse := by rw [← ofFn_w 2 7 l hw (by omega)]; rfl
  have l1 : (c.take 2).length = 2 := by simp; omega
  have l2 : (sl c 2 7).length = 7 := by simp [sl]; omega
  have := layers_tr (γ := γ) h 3 (by omega) (eqt (c.take 2)) (eqt (sl c 2 7)) (sl c 9 7) (c.drop 17) (g c 16) (fr (g c 16) 6) 0 _ _ 0 (fun i s => ((eqt_full _).2 i (by rwa [l1])).symm)
    ⟨by rw [(eqt_full (C := C) _).1, l2]; rfl, fun i s => ((eqt_full _).2 i (by rwa [l2])).symm⟩ ⟨by simp [l], by simp [sl]; omega⟩ rfl
  simp only [e1, e2, ofFn_w 9 6 l hw (by omega), ofFn_w 17 f.NE l hw le_rfl, hw 16 (by omega)]
  rw [show sl c 17 f.NE = c.drop 17 from List.take_of_length_le (by simp [l]), show C.dl (sl c 9 6) = (C.dl (sl c 9 7)).take 6 by simp [dl, sl, List.take_take]]
  rw [D_fr] at this; exact this
#print axioms skip_tr
end Cx
end TowerProofs.ReferenceVerifier
