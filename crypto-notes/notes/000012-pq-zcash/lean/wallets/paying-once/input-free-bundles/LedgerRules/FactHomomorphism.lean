import LedgerRules.CircuitMaps
/-! Link to circuits: every fact commutes with homomorphisms; shapes; leaf => R; the split is sound. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'}
/-- slot obligations: the gadgets commute with every homomorphism -/
structure Hist.Nat (Hs : Hist) : Prop where
  nf : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ mk j, f.w (Hs.Nf A mk j) = Hs.Nf A' (f.w mk) (f.n j)
  chk : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ hr e ps rs,
    Hs.chk A' (f.w hr) (f.n e) (ps.map (mapH f)) (rs.map (Row.map f)) = mapC f (Hs.chk A hr e ps rs)
structure Auth.Nat (Au : Auth) : Prop where
  met : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ au msg rs,
    Au.met A' (f.w au) (f.w msg) (rs.map (Row.map f)) = mapC f (Au.met A au msg rs)
  ports : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ au msg rs,
    Au.ports A' (f.w au) (f.w msg) (rs.map (Row.map f)) = (Au.ports A au msg rs).map (Prod.map f.w f.w)
structure Virt.Nat (Vt : Virt) : Prop where
  a : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ o r, f.w (Vt.a A o r) = Vt.a A' (f.w o) (r.map f)
  g : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ o e r,
    Vt.g A' (f.w o) (f.n e) (r.map f) = Prod.map f.w f.w (Vt.g A o e r)
  leaf : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ o e r,
    Vt.leaf A' (f.w o) (f.n e) (r.map f) = Prod.map f.b f.w (Vt.leaf A o e r)
  key : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ o e r,
    Vt.key A' (f.w o) (f.n e) (r.map f) = mapH f (Vt.key A o e r)
  chk : ∀ {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ o e r,
    Vt.chk A' (f.w o) (f.n e) (r.map f) = mapC f (Vt.chk A o e r)

theorem fold_hom {φ : α → α'} {ψ : β → β'} {g : α → β → α} {g'} (e : ∀ a b, φ (g a b) = g' (φ a) (ψ b)) (l : List β) :
    ∀ a, φ (l.foldl g a) = (l.map ψ).foldl g' (φ a) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih => intro a; simp only [List.foldl_cons, List.map_cons, ih, e]
theorem getD_hom (g : α → β) (l : List α) (i d) : (l.map g).getD i (g d) = g (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem mapC_app (a b : Cks W N B) : mapC f (a ++ b) = mapC f a ++ mapC f b := List.map_append
theorem mapC_flat {g : α → Cks W N B} {g'} {ψ : α → α'} (e : ∀ a, g' (ψ a) = mapC f (g a)) (l : List α) :
    (l.map ψ).flatMap g' = mapC f (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatMap_cons, ih, e, mapC_app]
theorem bits_path (p : Path W B) (n) : ((mapP f p).drop n).map (·.1) = ((p.drop n).map (·.1)).map f.b := by
  simp only [mapP, ← List.map_drop, List.map_map]; rfl

variable (h : Hom f A A') (P : Par) {Hs : Hist} {Au : Auth}
section
include h
theorem Hom.n2 (x y) : f.w (A.n2 x y) = A'.n2 (f.n x) (f.n y) := by simp only [Alg.n2, h.pk, h.cN]
theorem Hom.n (x) : f.w (A.n x) = A'.n (f.n x) := by simp only [Alg.n, h.n2, h.cN]
theorem Hom.z : f.w A.z = A'.z := by simp only [Alg.z, h.n, h.cN]
theorem Hom.tt : f.b A.tt = A'.tt := h.cB _
theorem Hom.le (x y) : f.b (A.le x y) = A'.le (f.n x) (f.n y) := by simp only [Alg.le, h.not, h.lt]
theorem Hom.inc (x) : f.n (A.inc x) = A'.inc (f.n x) := by simp only [Alg.inc, h.add, h.cN]
theorem Hom.climb (t x p) : f.w (A.climb t x p) = A'.climb t (f.w x) (mapP f p) :=
  fold_hom (g' := fun c s => A'.nd t s.1 c s.2) (ψ := fun s => (f.b s.1, f.w s.2)) (fun c s => h.nd t s.1 c s.2) p x
theorem Hom.u (c x) : f.w (u A P c x) = u A' P c (f.w x) := by unfold ChainCircuits.u; split; exact h.z; rfl
theorem Hom.uN (c x) : f.n (uN A P c x) = uN A' P c (f.n x) := by unfold ChainCircuits.uN; split; exact h.cN _; rfl
end
open Lean.Parser.Tactic in
/-- push f through the gates -/
macro "hom " h:ident " [" ts:simpLemma,* "]" : tactic => `(tactic| simp only [Hom.H $h, Hom.Hb $h, Hom.nd $h, Hom.pk $h,
  Hom.cN $h, Hom.cB $h, Hom.sel $h, Hom.selN $h, Hom.ltW $h, Hom.lt $h, Hom.add $h, Hom.sub $h, Hom.bits $h, Hom.odd $h,
  Hom.and $h, Hom.or $h, Hom.not $h, Hom.n2 $h, Hom.n $h, Hom.z $h, Hom.tt $h, Hom.le $h, Hom.inc $h, Hom.climb $h,
  Hom.u $h, Hom.uN $h, List.map_cons, List.map_nil, List.map_append, mapC, Chk.map, $ts,*])
section
include h
theorem owOf_hom (a b) : f.w (owOf A a b) = owOf A' (f.w a) (f.w b) := by hom h [owOf]
theorem kOf_hom (a b) : f.w (kOf A a b) = kOf A' (f.w a) (f.w b) := by hom h [kOf]
theorem cmOf_hom (a b v) : f.w (cmOf A a b v) = cmOf A' (f.w a) (f.w b) (f.n v) := by hom h [cmOf]
theorem cellOf_hom (a b) : f.w (cellOf A a b) = cellOf A' (f.w a) (f.w b) := by hom h [cellOf]
theorem feeDesc_hom (k w c) : f.w (feeDesc A P k w c) = feeDesc A' P (f.w k) (f.n w) (f.n c) := by hom h [feeDesc]
theorem rkOf_hom (a os) : f.w (rkOf A P a os) = rkOf A' P (f.w a) (os.map f.w) := by
  hom h [rkOf, List.map_map, Function.comp_def]
theorem ancOf_hom (e a b c) : f.w (ancOf A P e a b c) = ancOf A' P (f.n e) (f.w a) (f.w b) (f.w c) := by hom h [ancOf]
theorem msg_hom (m lo hi) : f.w (msgOf A P m lo hi) = msgOf A' P (f.w m) (f.n lo) (f.n hi) := by hom h [msgOf]
theorem rest_hom (l : Link W N B) : f.w (l.rest A P) = (l.map f).rest A' P := by hom h [Link.rest, Link.map]
theorem cell_hom (l : Link W N B) : f.w (l.cell A P) = (l.map f).cell A' P := by
  hom h [Link.cell, cellOf_hom h, rest_hom h]; rfl
variable (p : Pos W N B) (r : W)
theorem gate_hom (g) (c : Chk W N B) : (c.map f).gate A' (f.b g) = (c.gate A g).map f := by cases c <;> hom h [Chk.gate]
theorem isV_hom : f.b (p.isV A P) = (p.map f).isV A' P := by unfold Pos.isV; split; rfl; exact h.cB _
theorem y_hom : f.w (p.y A P r) = (p.map f).y A' P (f.w r) := by hom h [Pos.y, Pos.map]
theorem cm_hom : f.w (p.cm A P r) = (p.map f).cm A' P (f.w r) := by
  hom h [Pos.cm, Pos.k, Pos.psi, cmOf_hom h, kOf_hom h, y_hom h]; rfl
theorem b_hom : f.n (p.b A P) = (p.map f).b A' P := by hom h [Pos.b, Pos.map, bits_path]
theorem mkk_hom : f.w (p.mkk A P) = (p.map f).mkk A' P := by hom h [Pos.mkk, mkOf, Pos.map]
theorem a_hom (hV : P.vt.Nat) : f.w (p.a A P r) = (p.map f).a A' P (f.w r) := by
  hom h [Pos.a, desc, cm_hom h, isV_hom h, hV.a h]; rfl
theorem leaf_hom (hV : P.vt.Nat) (e) : (p.map f).leaf A' P (f.w r) (f.n e) = Prod.map f.b f.w (p.leaf A P r e) := by
  have k : P.vt.leaf A' (p.map f).o (f.n e) (p.map f).row = _ := hV.leaf h p.o e p.row
  hom h [Pos.leaf, k, Prod.map, cm_hom h, isV_hom h]; rfl
theorem key_hom (hV : P.vt.Nat) (e) : (p.map f).key A' P (f.n e) = mapH f (p.key A P e) := by
  have k : P.vt.key A' (p.map f).o (f.n e) (p.map f).row = _ := hV.key h p.o e p.row
  hom h [Pos.key, k, mapH, mkk_hom h, b_hom h, isV_hom h]; rfl
theorem g0_hom (hH : Hs.Nat) (hV : P.vt.Nat) (e) : f.w (p.g0 A P Hs r e) = (p.map f).g0 A' P Hs (f.w r) (f.n e) := by
  have k : P.vt.g A' (p.map f).o (f.n e) (p.map f).row = _ := hV.g h p.o e p.row
  hom h [Pos.g0, hH.nf h, key_hom h P p hV, mapH, k, Prod.map, cm_hom h, isV_hom h]
theorem g1_hom (hH : Hs.Nat) (hV : P.vt.Nat) (e) : f.w (p.g1 A P Hs r e) = (p.map f).g1 A' P Hs (f.w r) (f.n e) := by
  have k : P.vt.g A' (p.map f).o (f.n e) (p.map f).row = _ := hV.g h p.o e p.row
  hom h [Pos.g1, hH.nf h, key_hom h P p hV, mapH, k, Prod.map, y_hom h, isV_hom h]
theorem clr_hom (on) : f.b (p.clr A on) = (p.map f).clr A' (f.b on) := by hom h [Pos.clr, Pos.map]
variable (x : VPub W N B) (w : VWit W N B)
theorem cks_hom (hH : Hs.Nat) (hV : P.vt.Nat) (q) :
    Pos.cks A' P Hs (w.map f) (Prod.map (mapG f) (Pos.map f) q) = mapC f (Pos.cks A P Hs w q) := by
  obtain ⟨g, p⟩ := q
  have l : (p.map f).leaf A' P (w.map f).rho (w.map f).e = _ := leaf_hom h P p w.rho hV w.e
  have k : P.vt.chk A' (p.map f).o (w.map f).e (p.map f).row = _ := hV.chk h p.o w.e p.row
  unfold Pos.cks; rw [mapC_app]; simp only [Prod.map_apply, l, k]; congr 1
  · hom h [g0_hom h P _ _ hH hV, g1_hom h P _ _ hH hV, cm_hom h, clr_hom h, isV_hom h]; rfl
  · simp only [mapC, List.map_map, Function.comp_def, ← gate_hom h, h.and, isV_hom h]; rfl
omit h in
theorem qs_hom : (x.map f).on.zip (w.map f).pos = (x.on.zip w.pos).map (Prod.map f.b (Pos.map f)) := by
  rw [← List.zip_map]; simp only [VPub.on, VPub.map, VWit.map, List.map_map]; rfl
theorem wclr_hom : f.b (w.clr A x) = (w.map f).clr A' (x.map f) := by
  unfold VWit.clr; rw [qs_hom, show A'.or (w.map f).cu (w.map f).bd = f.b (A.or w.cu w.bd) from (h.or ..).symm]
  exact fold_hom (fun _ _ => by hom h [clr_hom h]; rfl) _ _
theorem link_hom (hV : P.vt.Nat) : (w.link A P x).map f = (w.map f).link A' P (x.map f) := by
  unfold VWit.link Link.map; simp only [qs_hom]; congr 1
  · hom h [rkOf_hom h, VWit.map, List.map_map]; rfl
  · hom h [feeDesc_hom h, List.map_map, Function.comp_def, a_hom h P _ _ hV]; rfl
  · rw [h.sub, fold_hom (φ := f.n) (ψ := Prod.map f.b (Pos.map f))
      (g' := fun s q => A'.selN q.1 (A'.selN q.2.sp (A'.add s q.2.v) (A'.sub s q.2.v)) s) (fun _ _ => by hom h []; rfl)]
    hom h []; rfl
  · hom h [wclr_hom h]; rfl
theorem ps_hom (hV : P.vt.Nat) :
    ((x.map f).on.zip (w.map f).pos).map (fun q => (A'.and q.1 (q.2.key A' P (f.n w.e)).1, (q.2.key A' P (f.n w.e)).2)) =
    ((x.on.zip w.pos).map fun q => (A.and q.1 (q.2.key A P w.e).1, (q.2.key A P w.e).2)).map (mapH f) := by
  hom h [qs_hom, List.map_map, Function.comp_def, Prod.map, key_hom h P _ hV, mapH]
theorem dk_hom : f.w (w.dk A P) = (w.map f).dk A' P := by hom h [VWit.dk, rkOf_hom h, VWit.map, List.map_map]; rfl
theorem keys_hom (hV : P.vt.Nat) : (w.map f).keys A' P (x.map f) = (w.keys A P x).map (mapH f) := ps_hom h P x w hV
theorem lend_hom (l) : (w.map f).lend A' P (l.map (mapH f)) = (w.lend A P l).map (mapH f) := by
  cases l with
  | nil => rfl
  | cons a l => simp only [VWit.lend, List.map_cons]; congr 1; split; rfl; hom h [mapH, dk_hom h]; rfl
theorem used_hom (l) : f.b (used A l) = used A' (l.map (mapH f)) := by cases l; exact h.cB _; rfl
theorem V_hom (hH : Hs.Nat) (hV : P.vt.Nat) : V A' P Hs (x.map f) (w.map f) = mapC f (V A P Hs x w) := by
  unfold V
  rw [mapC_app, mapC_app, ← hH.chk h, ← lend_hom h, keys_hom h P x w hV, ← mapC_flat (cks_hom h P w hH hV), ← List.zip_map, ← link_hom h P x w hV]
  congr 2
  hom h [ancOf_hom h, cell_hom h, cmOf_hom h, wclr_hom h, dk_hom h, used_hom h, hH.nf h]; rfl
theorem smsg_hom (x : SPub W N) (w : SWit W N B) : f.w (w.msg A P x) = (w.map f).msg A' P (x.map f) := msg_hom h ..
theorem S_hom (hA : Au.Nat) (x : SPub W N) (w : SWit W N B) : S A' P Au (x.map f) (w.map f) = mapC f (S A P Au x w) := by
  unfold S; rw [mapC_app, ← hA.met h, smsg_hom h]; congr 1
  hom h [cellOf_hom h, rkOf_hom h, List.map_map, Function.comp_def, owOf_hom h, SWit.map, SPub.map]
theorem Lift_hom (a) (l : LWit W N B) : Lift A' P (f.w a) (l.map f) = mapC f (Lift A P a l) := by
  hom h [Lift, ancOf_hom h, LWit.map]
theorem words_hom (k) : (x.words A k).map f.w = (x.map f).words A' (f.n k) := by
  hom h [VPub.words, VPub.on, VPub.map, List.map_map, List.map_flatMap, List.flatMap_map]; rfl
theorem item_hom (k m) : f.w (item A x k m) = item A' (x.map f) (f.n k) (f.w m) := by hom h [item, words_hom h]; rfl
theorem itemV_hom : f.w (itemV A x) = itemV A' (x.map f) := by hom h [itemV, words_hom h]; rfl
theorem itemS_hom (x : SPub W N) : f.w (itemS A x) = itemS A' (x.map f) := by hom h [itemS, SPub.map]
theorem leafV_hom (au) : (leafV A au w).map f = leafV A' (f.w au) (w.map f) := by
  hom h [leafV, VWit.map, List.map_map, Function.comp_def, Pos.map, owOf_hom h]
theorem leafS_hom (hV : P.vt.Nat) (au lo hi rs) : (leafS A P x w au lo hi rs).map f =
    leafS A' P (x.map f) (w.map f) (f.w au) (f.n lo) (f.n hi) (rs.map (Row.map f)) := by
  simp only [leafS, SWit.map, rest_hom h, link_hom h P _ _ hV, leafV_hom h]; simp only [VWit.map, List.map_map]; rfl
variable (i : LeafIn W N B)
theorem Leaf_hom (hH : Hs.Nat) (hA : Au.Nat) (hV : P.vt.Nat) : (i.map f).cks A' P Hs Au = mapC f (i.cks A P Hs Au) := by
  unfold LeafIn.cks Leaf; rw [mapC_app, ← V_hom h P _ _ hH hV, ← S_hom h P hA, leafV_hom h, leafS_hom h P _ _ hV]; rfl
theorem LeafIn.item_hom : f.w (i.item A) = (i.map f).item A' := ChainCircuits.item_hom h ..
theorem LeafIn.ports_hom (hA : Au.Nat) : (i.map f).ports A' P Au = (i.ports A P Au).map (Prod.map f.w f.w) := by
  simp only [LeafIn.ports, ← hA.ports h, msg_hom h, LeafIn.map]
theorem SIn.ports_hom (hA : Au.Nat) (i : SIn W N B) : SIn.ports A' P Au (Tr.sin.map f i) = (i.ports A P Au).map (Prod.map f.w f.w) := by
  simp only [SIn.ports, ← hA.ports h, smsg_hom h]; rfl
theorem gapRow_hom (two hr c) (r : Row W N B) : gapRow P two A' (f.w hr) (c.map (Prod.map f.w f.n)) (r.map f) =
    Prod.map (List.map (Prod.map f.w f.n)) (mapC f) (gapRow P two A hr c r) := by
  have z : ((r.map f).bs.drop 3).zip (c.map (Prod.map f.w f.n)) = ((r.bs.drop 3).zip c).map (Prod.map f.b (Prod.map f.w f.n)) := by
    rw [← List.zip_map, List.map_drop]; rfl
  have o := fold_hom (φ := f.b) (ψ := Prod.map f.b (Prod.map f.w f.n)) (g := fun a (q : B × W × N) => A.or a q.1)
    (g' := fun a q => A'.or a q.1) (fun _ _ => h.or ..) ((r.bs.drop 3).zip c) (A.cB false)
  have a (i) : f.w (r.ws.getD i A.z) = (r.map f).ws.getD i A'.z := h.z ▸ (getD_hom f.w r.ws i A.z).symm
  have b (i) : f.b (r.bs.getD i (A.cB false)) = (r.map f).bs.getD i (A'.cB false) := h.cB false ▸ (getD_hom f.b r.bs i _).symm
  have e : f.n (A.bits ((r.path.drop P.dF).map (·.1))) = A'.bits (((r.map f).path.drop P.dF).map (·.1)) := by
    rw [h.bits, ← bits_path]; rfl
  simp only [gapRow, z, Prod.map_apply, mapC_app, ← e]
  generalize A.bits ((r.path.drop P.dF).map (·.1)) = w
  congr 1
  · hom h [List.map_map, Function.comp_def, Prod.map]
  · congr 1
    · hom h [o, a, b, nfOf]; rfl
    · exact mapC_flat (fun q => by cases two <;> hom h [a, b, Prod.map, ite_true, ite_false, Bool.false_eq_true]) _
end
theorem hGap_nat (two K) : (hGap P two K).Nat where
  nf h mk j := by hom h [hGap, nfOf]
  chk {W N B _ _ _ f A A'} h hr e ps rs := by
    have r := fold_hom (φ := Prod.map (List.map (Prod.map f.w f.n)) (mapC f)) (ψ := Row.map f)
      (g := fun a r => let y := gapRow P two A hr a.1 r; (y.1, a.2 ++ y.2))
      (g' := fun a r => let y := gapRow P two A' (f.w hr) a.1 r; (y.1, a.2 ++ y.2))
      (fun a r => by simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd, gapRow_hom h, mapC_app]) rs (ps.map (·.2), [])
    have s : ((ps.map (mapH f)).map (·.2), ([] : Cks _ _ _)) = Prod.map (List.map (Prod.map f.w f.n)) (mapC f) (ps.map (·.2), []) := by
      simp only [List.map_map, Prod.map_apply]; rfl
    show gapChk P two A' _ _ _ _ = mapC f (gapChk P two A _ _ _ _)
    simp only [gapChk, s, ← r, mapC_app, Prod.map_fst, Prod.map_snd, List.zip_map]; congr 1
    cases two <;> hom h [List.map_map, Function.comp_def, Prod.map, mapH, ite_true, ite_false, Bool.false_eq_true]
theorem box_nat : box.Nat := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem empty_nat : Virt.empty.Nat where
  a h _ _ := h.z
  g h _ _ _ := by hom h [Virt.empty, Prod.map]
  leaf h _ _ _ := by hom h [Virt.empty, Prod.map]
  key h _ _ _ := by hom h [Virt.empty, mapH]
  chk _ _ _ _ := rfl

/-! Shapes. -/
section
variable (f) (Hs Au)
theorem row_shape (r : Row W N B) : (r.map f).shape = r.shape := by simp [Row.shape, Row.map, mapP]
theorem rows_shape (rs : List (Row W N B)) : (rs.map (Row.map f)).map Row.shape = rs.map Row.shape := by
  simp [Row.shape, Row.map, mapP]
theorem blank_shape (s : List (Nat × Nat × Nat × Nat)) : (s.map Row.blank).map Row.shape = s := by
  simp [Row.shape, Row.blank, blankP, Function.comp_def]
theorem const_map {l : List α} {n} {g : α → β} {c} (e : l.length = n) (k : ∀ a ∈ l, g a = c) : l.map g = .replicate n c :=
  e ▸ List.map_eq_replicate_iff.2 k
theorem row_unit (r : Row W N B) : r.map unit = Row.blank r.shape := by
  simp only [Row.map, Row.blank, Row.shape, mapP, blankP]; congr 1 <;> exact const_map rfl fun _ _ => rfl
theorem rows_unit (rs : List (Row W N B)) : rs.map (Row.map unit) = (rs.map Row.shape).map Row.blank := by
  rw [List.map_map]; exact List.map_congr_left fun r _ => row_unit r
theorem VWit.shape_map (w : VWit W N B) : (w.map f).shape P Hs = w.shape P Hs := by
  simp only [shape, map, rows_shape, List.length_map, List.all_map, Function.comp_def, Pos.map, mapP, row_shape]
theorem VWit.shape_blank : (blank P Hs).shape P Hs = true := by
  simp only [shape, blank, blank_shape]; simp [Pos.blank, blankP, Row.blank, Row.shape]
theorem VWit.unit (w : VWit W N B) (e : w.shape P Hs) : w.map unit = blank P Hs := by
  simp only [shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at e
  simp only [map, blank, rows_unit, e.2]; congr 1
  exact const_map e.1.1 fun p m => by
    simp only [Pos.map, Pos.blank, mapP, blankP, row_unit, (e.1.2 p m).2]; congr 1; exact const_map (e.1.2 p m).1 fun _ _ => rfl
theorem VPub.unit (x : VPub W N B) (e : x.g.length = P.C) : x.map unit = blank P := by
  simp only [map, blank]; congr 1; exact const_map e fun _ _ => rfl
theorem LeafIn.shape_map (i : LeafIn W N B) : (i.map f).shape P Hs Au = i.shape P Hs Au := by
  simp only [shape, map, VWit.shape_map, rows_shape, VPub.map, List.length_map]
theorem VIn.shape_map (i : VIn W N B) : VIn.shape P Hs (Tr.vin.map f i) = i.shape P Hs := by
  show VIn.shape P Hs (i.1.map f, i.2.map f) = _; simp only [shape, VWit.shape_map, VPub.map, List.length_map]
theorem SIn.shape_map (i : SIn W N B) : SIn.shape P Au (Tr.sin.map f i) = i.shape P Au := by
  show SIn.shape P Au (i.1.map f, i.2.map f) = _; simp only [shape, SWit.map, rows_shape, List.length_map]
theorem LIn.shape_map (i : LIn W N B) : LIn.shape P (Tr.lin.map f i) = i.shape P := by
  show LIn.shape P (f.w i.1, i.2.map f) = _; simp only [shape, LWit.map, mapP, List.length_map]
/-- shaped = the blank once values are forgotten -/
theorem LeafIn.shape_iff (i : LeafIn W N B) : i.shape P Hs Au ↔ Tr.leaf.map unit i = blank P Hs Au := by
  refine ⟨fun e => ?_, fun e => (shape_map unit P Hs Au i).symm.trans ((show i.map unit = _ from e) ▸ ?_)⟩
  · simp only [shape, Bool.and_eq_true, beq_iff_eq] at e
    show i.map unit = _; simp only [map, blank, VPub.unit P _ e.1.1, VWit.unit P Hs _ e.1.2, rows_unit, e.2]
  · simp only [shape, blank, VWit.shape_blank, blank_shape]; simp [VPub.blank]
theorem VIn.shape_iff (i : VIn W N B) : i.shape P Hs ↔ Tr.vin.map unit i = blank P Hs := by
  refine ⟨fun e => ?_, fun e => (shape_map unit P Hs i).symm.trans (e ▸ ?_)⟩
  · simp only [shape, Bool.and_eq_true, beq_iff_eq] at e
    exact Prod.ext (VPub.unit P _ e.1) (VWit.unit P Hs _ e.2)
  · simp only [shape, blank, VWit.shape_blank]; simp [VPub.blank]
theorem SIn.shape_iff (i : SIn W N B) : i.shape P Au ↔ Tr.sin.map unit i = blank P Au := by
  refine ⟨fun e => ?_, fun e => (shape_map unit P Au i).symm.trans (e ▸ ?_)⟩
  · simp only [shape, Bool.and_eq_true, beq_iff_eq] at e
    refine Prod.ext rfl (show i.2.map unit = _ from ?_)
    simp only [SWit.map, blank, rows_unit, e.2]; congr 1; exact const_map e.1 fun _ _ => rfl
  · simp only [shape, blank, blank_shape]; simp
theorem LIn.shape_iff (i : LIn W N B) : i.shape P ↔ Tr.lin.map unit i = blank P := by
  refine ⟨fun e => ?_, fun e => (shape_map unit P i).symm.trans (e ▸ ?_)⟩
  · refine Prod.ext rfl (show i.2.map unit = _ from ?_)
    simp only [LWit.map, blank, mapP, blankP]; congr 1; exact const_map (by simpa [shape] using e) fun _ _ => rfl
  · simp [shape, blank, blankP]
theorem LeafIn.shape_ofVars (v : Fn Nat Nat Nat W N B) : (ofVars P Hs Au v).shape P Hs Au :=
  (shape_iff P Hs Au _).2 (Tr.leaf.unit_ofVars _ v)
theorem LeafIn.ofVars_flat (i : LeafIn W N B) (e : i.shape P Hs Au) (w n b) : ofVars P Hs Au (i.flat.fn w n b) = i :=
  Tr.leaf.ofVars_flat i ((shape_iff P Hs Au i).1 e) w n b
end

/-! Values. -/
variable [DecidableEq W] (o : Ops W)
theorem ok_app (a b : Cks W U Bool) : P.ok (a ++ b) = (P.ok a && P.ok b) := List.all_append
theorem R_v {x : VPub W U Bool} {w} : R o P Hs Au (.v x) (.v [] w) = if VIn.shape P Hs (x, w) && P.ok (V (val o) P Hs x w) then some [] else none := rfl
theorem R_s {x : SPub W U} {w} : R o P Hs Au (.s x) (.s w) = if SIn.shape P Au (x, w) && P.ok (S (val o) P Au x w) then
    some (if P.off .sSig then [] else SIn.ports (val o) P Au (x, w)) else none := rfl
/-- an accepted leaf makes both facts true, given the signature on its port -/
theorem leaf_R (i : LeafIn W U Bool) (s : i.shape P Hs Au) (k : P.ok (i.cks (val o) P Hs Au)) :
    R o P Hs Au (.v i.x) (.v [] (leafV (val o) i.au i.w)) = some [] ∧
    R o P Hs Au (.s ⟨i.x.A, i.k, i.m, i.x.Ap⟩) (.s (leafS (val o) P i.x i.w i.au i.lo i.hi i.auth)) =
      some (if P.off .sSig then [] else i.ports (val o) P Au) := by
  simp only [LeafIn.cks, Leaf, ok_app, Bool.and_eq_true] at k
  simp only [LeafIn.shape, VWit.shape, Bool.and_eq_true] at s
  rw [R_v, R_s, k.1, k.2, ite_eq_left, ite_eq_left]; exact ⟨rfl, rfl⟩
  · simp only [SIn.shape, leafS, List.length_map, s.1.2.1.1, s.2, Bool.and_self]
  · simp only [VIn.shape, VWit.shape, leafV, List.length_map, List.all_map, Function.comp_def, s.1.1, s.1.2.1.1, s.1.2.1.2, s.1.2.2, Bool.and_self]
/-- an accepted lift step moves a V fact up to the new anchor -/
theorem lift_R (i : LIn W U Bool) (s : i.shape P) (k : P.ok (Lift (val o) P i.1 i.2)) (x : VPub W U Bool) (ls w) :
    R o P Hs Au (.v { x with anc := i.1 }) (.v (i.2 :: ls) w) = R o P Hs Au (.v { x with anc := i.2.low }) (.v ls w) := by
  simp only [R, unlift, show (i.2.path.length == P.lgE + 2) = true from s, k, Bool.and_self, ite_true]
omit [DecidableEq W] in
/-- the leaf built from two matching witnesses checks V and S on them -/
theorem ofWits_cks (x : VPub W N B) (k m w) (s : SWit W N B) (e : w.pos.map (·.o) = s.blinds.map (owOf A s.au)) (a : s.al = w.al)
    (r : s.rest = (w.link A P x).rest A P) : (LeafIn.ofWits x k m w s).cks A P Hs Au = V A P Hs x w ++ S A P Au ⟨x.A, k, m, x.Ap⟩ s := by
  have z : ∀ (l : List (Pos W N B)) (b : List W), l.map (·.o) = b.map (owOf A s.au) →
      ((l.zip b).map fun q => { q.1 with o := q.2 }).map (fun p => { p with o := owOf A s.au p.o }) = l ∧
      ((l.zip b).map fun q => ({ q.1 with o := q.2 } : Pos W N B)).map (·.o) = b := by
    intro l; induction l with
    | nil => intro b e; cases b; exact ⟨rfl, rfl⟩; cases e
    | cons p l ih =>
      intro b e; cases b with
      | nil => cases e
      | cons c b => simp only [List.map_cons, List.cons.injEq] at e; simp only [List.zip_cons_cons, List.map_cons, ih b e.2, ← e.1, and_self]
  have v : leafV A s.au (LeafIn.ofWits x k m w s).w = w := by simp only [leafV, LeafIn.ofWits, (z _ _ e).1]
  show V A P Hs x (leafV A s.au _) ++ S A P Au _ (leafS A P x _ s.au s.lo s.hi s.auth) = _
  rw [leafS, v, ← r]; simp only [LeafIn.ofWits, (z _ _ e).2, ← a]

def NumInj : Prop := ∀ a b : Nat, a < 2 ^ 256 → b < 2 ^ 256 → o.num a = o.num b → a = b
variable {o}
theorem NumInj.pk (n : NumInj o) {a b c d a' b' c' d'} (e : (val o).pk a b c d = (val o).pk a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have := a'.toNat_lt; have := b'.toNat_lt; have := c'.toNat_lt; have := d'.toNat_lt
  have := n _ _ (by unfold limbs; omega) (by unfold limbs; omega) e
  unfold limbs at this; simp only [← UInt64.toNat_inj]; omega
theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih => have := b.toNat_le; simp only [ofBits, List.foldr_cons, List.length_cons] at *; omega
theorem ofBits_inj : ∀ l l' : List Bool, l.length = l'.length → ofBits l = ofBits l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, c :: l', e, g => by
    have : b = c ∧ ofBits l = ofBits l' := by cases b <;> cases c <;> simp [ofBits] at g ⊢ <;> omega
    rw [this.1, ofBits_inj l l' (by simpa using e) this.2]
theorem bits_inj {l l' : List Bool} (e : l.length = l'.length) (s : l.length ≤ 64) (g : (val o).bits l = (val o).bits l') : l = l' := by
  have a := Nat.lt_of_lt_of_le (ofBits_lt l) (Nat.pow_le_pow_right (by decide) s)
  have b := Nat.lt_of_lt_of_le (ofBits_lt l') (Nat.pow_le_pow_right (by decide) (e ▸ s))
  have := congrArg UInt64.toNat g
  simp only [val, UInt64.toNat_ofNat'] at this
  exact ofBits_inj _ _ e (by omega)
theorem flat2_inj {g k : α → W} : ∀ l l' : List α, l.flatMap (fun a => [g a, k a]) = l'.flatMap (fun a => [g a, k a]) →
    l.map (fun a => (g a, k a)) = l'.map fun a => (g a, k a)
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: l, b :: l', e => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at e
    simp only [List.map_cons, e.1, e.2.1, flat2_inj l l' e.2.2]
/-- the words under D fix the public input but the anchor -/
theorem words_inj (n : NumInj o) {x x' : VPub W U Bool} {k k'} (s : x.g.length ≤ 60) (a : x.anc = x'.anc)
    (e : x.words (val o) k = x'.words (val o) k') : x = x' ∧ k = k' := by
  simp only [VPub.words, List.cons.injEq] at e
  obtain ⟨e0, e1, e2, e3, e4, e6, e7, e8, e5⟩ := e
  have e6 := (n.pk e6).1
  have g : x.g.map (·.2) = x'.g.map (·.2) := flat2_inj _ _ e5
  have l : x.g.length = x'.g.length := by simpa using congrArg List.length g
  obtain ⟨b, rfl, v, c⟩ := n.pk e0
  have b := bits_inj (by simp [VPub.on, l]) (by simp [VPub.on]; omega) b
  simp only [List.cons.injEq, VPub.on] at b
  have : x.g = x'.g := by rw [← List.zip_unzip x.g, ← List.zip_unzip x'.g, List.unzip_eq_map, List.unzip_eq_map]; exact congr (congrArg _ b.2.2.2.2) g
  cases x; cases x'; simp_all
/-- two distinct inputs of one tag with one output -/
def Coll (o : Ops W) (t : Nat) (xs ys : List W) : Prop := xs ≠ ys ∧ o.H t xs = o.H t ys
theorem eq_or_coll {t} {xs ys : List W} (e : o.H t xs = o.H t ys) : xs = ys ∨ Coll o t xs ys :=
  (Decidable.em _).imp_right fun n => ⟨n, e⟩
/-- an item word fixes the public input, or one of its two calls collides -/
theorem item_bind (n : NumInj o) {x x' : VPub W U Bool} {k k' m m'} (s : x.g.length ≤ 60) (e : item (val o) x k m = item (val o) x' k' m') :
    (x = x' ∧ k = k' ∧ m = m') ∨ Coll o DomainTagNumber.D (m :: x.words (val o) k) (m' :: x'.words (val o) k') ∨
    Coll o DomainTagNumber.it [o.H DomainTagNumber.D (m :: x.words (val o) k), x.anc] [o.H DomainTagNumber.D (m' :: x'.words (val o) k'), x'.anc] := by
  rcases eq_or_coll (o := o) e with e | e
  · simp only [List.cons.injEq, and_true] at e
    rcases eq_or_coll (o := o) e.1 with g | g
    · have := words_inj n s e.2 (List.cons.inj g).2; exact .inl ⟨this.1, this.2, (List.cons.inj g).1⟩
    · exact .inr (.inl g)
  · exact .inr (.inr e)
theorem itemV_bind (n : NumInj o) {x x' : VPub W U Bool} (s : x.g.length ≤ 60) (e : itemV (val o) x = itemV (val o) x') :
    x = x' ∨ Coll o DomainTagNumber.DV (x.words (val o) 0) (x'.words (val o) 0) ∨
    Coll o DomainTagNumber.it [o.H DomainTagNumber.DV (x.words (val o) 0), x.anc] [o.H DomainTagNumber.DV (x'.words (val o) 0), x'.anc] := by
  rcases eq_or_coll (o := o) e with e | e
  · simp only [List.cons.injEq, and_true] at e
    exact (eq_or_coll (o := o) e.1).imp (fun g => (words_inj n s e.2 g).1) .inl
  · exact .inr (.inr e)
theorem itemS_bind (n : NumInj o) {x x' : SPub W U} (e : itemS (val o) x = itemS (val o) x') :
    x = x' ∨ Coll o DomainTagNumber.DS [x.A, x.m, (val o).n x.k, x.Ap] [x'.A, x'.m, (val o).n x'.k, x'.Ap] :=
  (eq_or_coll (o := o) e).imp_left fun g => by
    simp only [List.cons.injEq, and_true] at g; have := (n.pk g.2.2.1).1; cases x; cases x'; simp_all
#print axioms Leaf_hom
#print axioms hGap_nat
#print axioms leaf_R
#print axioms ofWits_cks
#print axioms item_bind
#print axioms LeafIn.ofVars_flat
end LedgerRules.ChainCircuits
