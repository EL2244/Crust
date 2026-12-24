import LinkProofs.BasicGadgets
/-! Frames and headers. -/
set_option maxRecDepth 8000
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
theorem plain_mem {t n} (h : plain t n = true) : t ∈ [Tag.pk, .fb, .mk, .sp, .rk, .fcw, .dg, .au, .af, .ak, .msg, .kn, .wk, .ch, .nd, .sq, .rn, .wd, .hv, .on, .zb, .ys, .yf] ∧ 0 < n ∧ n ≤ 16 := by
  rcases of_decide_eq_true h with ⟨rfl, rfl⟩ | h
  · decide
  · rcases n with _ | _ | _ | _ | _ | n
    all_goals first | (cases h; done) | (refine ⟨?_, by omega⟩; revert h; cases t <;> decide)
theorem fr_words {t : Tag} {l : List W} (h : plain t l.length = true) : frame (t, l) = some (l.map swap) := by
  have : frame (t, l) = if plain t l.length then some (l.map swap) else none := by
    have := plain_mem h
    cases t <;> first | exact absurd this.1 (by decide) | rfl
  rw [this, h]; rfl
theorem lo_num (a : K) : lo (num a.toNat) = a := BitVec.eq_of_toNat_eq (by have := a.isLt; simp only [lo, num, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
theorem num_lt (a : K) : (num a.toNat).toNat < 2 ^ 64 := by have := a.isLt; rw [num, BitVec.toNat_ofNat]; omega
theorem pk2 (a b : K) (f) : pk4 [num a.toNat, num b.toNat] f = some (f (w4 a b 0 0)) := by
  rw [pk4, ite_eq_left (by simp only [List.forall_mem_cons, num_lt, true_and]; simp)]; exact congrArg (some ∘ f) (by show w4 (lo (num _)) (lo (num _)) (lo (num (0 : K).toNat)) 0 = _; simp only [lo_num])
theorem pk3 (a b c : K) (f) : pk4 [num a.toNat, num b.toNat, num c.toNat] f = some (f (w4 a b c 0)) := by
  rw [pk4, ite_eq_left (by simp only [List.forall_mem_cons, num_lt, true_and]; simp)]; exact congrArg (some ∘ f) (by show w4 (lo (num _)) (lo (num _)) (lo (num _)) 0 = _; simp only [lo_num])
attribute [local irreducible] pk4
theorem fr_list (k : Kind) (j : K) (r : W) : frame (.list, [k.w, num j.toNat, r]) = some [w4 (lo k.w + 1) j 0 0, swap r] := by
  have : k.w + 1 = num (lo k.w + 1).toNat := by cases k <;> decide
  show pk4 [k.w + 1, _] _ = _; rw [this, pk2]
theorem fr_sg (a m c : W) (p n : K) : frame (.sg, [a, m, c, num p.toNat, num n.toNat]) = some [swap a, swap m, swap c, w4 p n 0 0] := pk2 ..
theorem fr_pol (a t : K) (r v : W) : frame (.pol, [num a.toNat, num t.toNat, r, v]) = some [w4 a t 0 0, swap r, swap v] := pk2 ..
theorem fr_fee (c f g e t : W) (v : K) : frame (.fee, [c, f, g, .ofInt 256 v.toInt, e, t]) = some [swap c, f, swap g, num v.toNat, e, swap t] := by
  have h1 : lo (.ofInt 256 v.toInt) = v := by show (v.signExtend 256).setWidth 64 = v; ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega
  show ite _ _ _ = _; rw [h1, num, BitVec.ofNat_toNat]; exact ite_eq_left rfl
theorem fr_rl8 (e f : K) (a b s : W) : frame (.rl, [num 8, num e.toNat, num f.toNat, a, b, s]) = some [w4 8 e f 0, swap a, swap b, swap s, 0, 0] :=
  (pk3 8 e f (· :: [a, b, s, 0, 0].map swap)).trans (by simp only [List.map_cons, List.map_nil, swap_zero])
theorem fr_fm (v m e : K) (r : W) : frame (.fm, [num v.toNat, r, num e.toNat, num m.toNat]) = some [w4 v m e 0, swap r] := pk3 ..
theorem fr_yl (a b : W) : frame (.yl, [a, b]) = some [a, b] := rfl
theorem fr_ez (f e r a : W) : frame (.ez, [f, e, r, a]) = some [swap f, e, swap r, swap a] := rfl
theorem fr_em : frame (.em, []) = some [0] := rfl
theorem fr_kl (k r : W) : frame (.kl, [32, k, r]) = some [k, swap r] := rfl
theorem fr_cm (r p v s : W) : frame (.cm, [r, p, v, s]) = some [swap r, swap p, v, swap s] := rfl
theorem fr_pad (r p v s : W) : frame (.pad, [r, p, v, s]) = some [swap r, swap p, v, swap s] := rfl
theorem fr_nf (a e : W) : frame (.nf, [a, e]) = some [swap a, e] := rfl
theorem fr_cg (a e : W) : frame (.cg, [a, e]) = some [swap a, e] := rfl
theorem fr_ep (a e : W) : frame (.ep, [a, e]) = some [swap a, e] := rfl
theorem fr_st (a e n : W) : frame (.st, [a, e, n]) = some [swap a, e, swap n] := rfl
theorem fr_c (a e n : W) : frame (.c, [a, e, n]) = some [swap a, e, swap n] := rfl
theorem fr_s0 (e : W) : frame (.s0, [e]) = some [e] := rfl
theorem fr_c0 : frame (.c0, []) = some [0] := rfl
theorem fr_ou (t r p v : W) : frame (.ou, [t, r, p, v]) = some [swap t, swap r, swap p, v] := rfl
theorem sw (x : Dv) : swap (x.w y) = x.val y := swap_swap _
theorem fill_some : ∀ {l t : List Dv}, Fill (l.map some) t → t = l
  | [], _, h => h
  | _ :: _, _, ⟨_, e, h⟩ => by rw [e, fill_some h]
theorem h1_cl (o : X.Ok y) {t l} : Sp (h1 X t l) fun r => Cl X y t (l.map (·.val y)) (r.val y) := (hh_ok o).bind fun _ h => .pure (fill_some h.1 ▸ h.2)
/-- A call on words only. -/
theorem Cl.w (w : Wd X y E C) {t} {l : List Dv} {o : Dv} (h : Cl X y t (l.map (·.val y)) (o.val y)) (ht : plain t l.length = true := by rfl) :
    Hs E C t (l.map (·.w y)) (o.w y) := h.hs w (by rw [fr_words (by rwa [List.length_map]), List.map_map]; exact congrArg some (List.map_congr_left fun _ _ => swap_swap _))
theorem h1_ok (w : Wd X y E C) {t l} (ht : plain t l.length = true := by rfl) : Sp (h1 X t l) fun r => Hs E C t (l.map (·.w y)) (r.w y) := (h1_cl w.toOk).mono fun _ h => h.w w ht
theorem hw_ok (w : Wd X y E C) {t l} (ht : plain t l.length = true := by rfl) :
    Sp (hh X t l) fun r => Fill l r.1 ∧ Hs E C t (r.1.map (·.w y)) (r.2.w y) := (hh_ok w.toOk).mono fun _ h => ⟨h.1, h.2.w w (fill_len h.1 ▸ ht)⟩
theorem isInt_ok (o : X.Ok y) {x} : Sp (isInt X x) fun _ => x.val y = num (ev y x.a).toNat := (eqd_ok o).mono fun _ h => h.trans (val_int _)
theorem Sp.seek {n} : Sp (seek n) fun _ => True := fun _ _ h => ⟨(), n, trivial, h⟩
theorem Sp.here : Sp here fun _ => True := fun s _ h => ⟨s, s, trivial, h⟩
section
variable {x : Hd} {A}
theorem deep0 {t : K} (h : x.t = t) (ht : t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 17 := by decide) : Deep A x := fun e => (ht.2.2 (h ▸ e)).elim
theorem fit8 (h : x.t = 8) : x.Fit ↔ x.i.toNat < 2 ^ 20 ∧ x.j.toNat < 2 ^ 20 ∧ x.k = 0 ∧ x.d = 0 ∧ x.e = 0 := by unfold Hd.Fit; rw [h]; rfl
theorem fit9 (h : x.t = 9) : x.Fit ↔ x.b ≠ 0 ∧ x.a = x.b := by unfold Hd.Fit; rw [h]; rfl
theorem fit10 (h : x.t = 10) : x.Fit ↔ x.i.toNat < 2 ^ 20 ∧ x.j.toNat < 2 ^ 20 ∧ x.d ≠ 0 ∧ x.c = x.d := by unfold Hd.Fit; rw [h]; rfl
theorem fit11 (h : x.t = 11) : x.Fit ↔ x.i.toNat < 2 ^ 20 := by unfold Hd.Fit; rw [h]; rfl
theorem fit0 {t : K} (h : x.t = t) (ht : 12 ≤ t.toNat := by decide) : x.Fit := by
  unfold Hd.Fit; rw [h]; simp only; split <;> first | trivial | omega
end
end PrimeDesign.CircuitLink
