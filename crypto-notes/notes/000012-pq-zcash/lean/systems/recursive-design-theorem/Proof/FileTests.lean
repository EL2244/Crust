import Proof.NodeInterfaces
import RecursiveGate.ShapeKinds
import RecursiveGate.GateAnyCompression
/-! The tests on files; calls inside terms; the claims' values. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn TowerProofs
open DerivationTables (ids)
open LedgerRules.BackendDecider (F Fs)
variable {Y : Fl} {κ : W} {i : ℕ} {x : ByteArray}
theorem lits_id : ∀ i ∈ ids, (0 < i ∧ i < 66 ∧ capE (shapeE i) ≤ 2 ^ (shapeE i)[0]! ∧ zbE (shapeE i) ≤ capE (shapeE i) ∧ decide ((shapeE i)[8]! = 7) = DerivationTables.wide i ∧ (shapeE i)[0]! ≤ 17 ∧ (DerivationTables.kids (S := shpR) i).length ≤ 32) ∧
    ∀ p ∈ DerivationTables.kids (S := shpR) i, p.length ≤ 8 ∧ ∀ j ∈ p, j ∈ ids ∧ j < 32 ∧ shapeE j = shapeE (p.headD 0) := by decide +kernel
theorem rg_ids : (Y.rg κ).ids = ids := rfl
theorem sp_mem (m : i ∈ ids) : DerivationTables.sp (S := shpR) Y.b i ∈ DerivationTables.reg (S := shpR) Y.b := mem_toArray.2 (mem_map_of_mem m)
theorem nodup : ((DerivationTables.reg (S := shpR) Y.b).toList.map (·.id)).Nodup := (by decide : ids.Nodup)
theorem rg_sh (m : i ∈ ids) : (Y.rg κ).sh i = shOf (shapeE i) ∧ (Y.rg κ).C i = Y.b i := ⟨congrArg (fun s : LedgerRules.BackendDecider.Sp => shOf s.e) (spec_mem nodup (sp_mem m)), files_mem nodup (sp_mem m)⟩
variable (h : ok Y = true)
include h
attribute [local irreducible] shOf shB cOkF kOk kwOk
theorem ok_id (κ x) (m : i ∈ ids) : let G := Y.rg κ; (shB (shapeE i) = true ∧ szOk (tv x) G (fx x Y) i = true ∧ (G.s i).zb = zbE (shapeE i) ∧ (G.s i).nb = (shapeE i)[0]! ∧ (G.sh i).isRight = DerivationTables.wide i ∧ G.np i = if i < 5 then 44 else 54) ∧
    (cOkF (G.C i) (G.s i).zb (G.s i).nb = true ∧ ∀ j, 0 < j → j < 2 ^ G.ib i → ∃ zb nb, nb ≤ G.nb i ∧ cOkF (G.C j) zb nb = true) ∧
    (12 ≤ G.nb i ∧ 3 * G.np i < 2000 ∧ (G.kids i).length ≤ 64 ∧ (steps (G.ly i).sg).length < 1024) ∧ ∀ p ∈ G.kids i, ∀ j ∈ p, j ∈ G.ids ∧ j < 2 ^ G.ib i ∧ (G.s j).nb ≤ G.nb i ∧ G.nb j ≤ G.nb i ∧ G.ib j ≤ G.ib i := by
  simp only [ok, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h; obtain ⟨⟨b, c⟩, z, z'⟩ := h.2 _ (sp_mem m)
  simp only [idOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at b; obtain ⟨⟨⟨⟨t, y⟩, u⟩, -⟩, w⟩ := b
  refine ⟨⟨t, z, y.1, y.2.1, y.2.2.trans (lits_id i m).1.2.2.2.2.1, of_decide_eq_true z'⟩, ⟨by rw [(rg_sh m).2]; erw [y.1, y.2.1]; exact c, fun j _ l => ?_⟩, u, fun p a j b => ((w p a).2 j b).1⟩
  show ∃ zb nb, _ ∧ cOkF (files _ j) zb nb = true
  unfold files; cases e : (DerivationTables.reg (S := shpR) Y.b).find? (·.id = j) with
  | none => exact ⟨0, 0, Nat.zero_le _, cOkF_empty⟩
  | some t => have n := Array.mem_of_find?_eq_some e; exact ⟨_, _, dimB_ge n (by have := Array.find?_some e; simp at this; exact this ▸ l), (h.2 t n).1.2⟩
theorem ok_k : kOk Y.k = true ∧ kwOk Y.k = true := by simp only [ok, Bool.and_eq_true] at h; exact h.1
theorem ok_rg (κ) : (Y.rg κ).Ok := ⟨(ok_k h).1, (ok_k h).2, fun i m => have ⟨a, b, c, d⟩ := ok_id h κ .empty m; have e := (lits_id i m).1
  ⟨⟨e.1, by omega, c⟩, (rg_sh m).1 ▸ (shB_ok a.1).2.1, cOkF_ok b.1, fun j p l => let ⟨z, n, x, y⟩ := b.2 j p l; ⟨z, n, x, cOkF_ok y⟩, d⟩⟩
omit h
/-! Calls -/
def ap5 (c : CompiledCircuits.Cf) (u : NodeText.Cu) := c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
variable {c c' : CompiledCircuits.Cf} {σ : ℕ → K} {X : ℕ → List K → List K}
theorem ev_cs : ∀ {t : Tm}, (∀ u ∈ cs' (en c σ X) t, ap5 c' u = ap5 c u) → t.ev (en c' σ X) = t.ev (en c σ X) ∧ cs' (en c' σ X) t = cs' (en c σ X) t
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons a b, k => by have k := forall_mem_append.1 k; simp only [Tm.ev, cs', ev_cs k.1, ev_cs k.2, and_self]
  | .out _ a, k => by simp only [Tm.ev, cs', ev_cs (t := a) k, and_self]
  | .app o a, k => by
    have k := forall_mem_append.1 k; simp only [Tm.ev, cs', ev_cs k.2, and_true]
    cases o <;> first | rfl | (have := k.1 _ (.head _); simp only [ap5, cuo, NodeText.lfK] at this; simp only [sem, en] at this ⊢; rw [this])
theorem v_cs {l : List Tm} (k : ∀ u ∈ l.flatMap (cs' (en c σ X)), ap5 c' u = ap5 c u) : ∀ t ∈ l, t.v (en c' σ X) = t.v (en c σ X) := fun t m =>
  congrArg (·.getD 0 0) (ev_cs fun u n => k u (mem_flatMap.2 ⟨t, m, n⟩)).1
theorem cs_len (ρ ρ') : ∀ t, (cs' ρ t).length = (cs' ρ' t).length
  | .nil => rfl
  | .cons a b => by simp only [cs', length_append, cs_len ρ ρ' a, cs_len ρ ρ' b]
  | .out _ a => cs_len ρ ρ' a
  | .app o a => by simp only [cs', length_append, cs_len ρ ρ' a]; cases o <;> rfl
theorem pu_v {l} (k : pu l = true) (c c' σ) : ∀ t ∈ l, t.v (en c' σ) = t.v (en c σ) := v_cs fun u n => by
  obtain ⟨t, m, n⟩ := mem_flatMap.1 n; rw [length_eq_zero_iff.1 ((cs_len _ _ t).trans (congrArg length (isEmpty_iff.1 (all_eq_true.1 k t m))))] at n; cases n
theorem said_eq {f g : ReadStatement.Cf} : ∀ {l l'}, said f l = said g l' → ∀ u ∈ l, g u = f u
  | [], _, _ => nofun
  | _ :: _, [], e => nomatch e
  | ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ :: _, ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ :: _, e => by
    simp only [said, flatMap_cons, W.l, cons_append, nil_append, flatMap_nil, cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, a, b, c, d, a', b', c', d', e⟩ := e
    refine forall_mem_cons.2 ⟨?_, said_eq e⟩
    generalize f _ = p at *; generalize g _ = q at *; obtain ⟨⟨⟩, ⟨⟩⟩ := p; obtain ⟨⟨⟩, ⟨⟩⟩ := q; simp_all
theorem said_cg {f g : ReadStatement.Cf} {l} (e : ∀ u ∈ l, g u = f u) : said g l = said f l := flatMap_congr fun u m => by rw [e u m]
open Classical in
/-- what is accepted whatever lies outside C, and shows its calls, has them in C -/
theorem on_said {f C z n l} {a : ReadStatement.Cf → Option Shown} (o : ReadStatement.On f C (a · = some z)) (s : ∀ g, a g = some z → ∃ l, z.ctx.drop n = said g l) (e : z.ctx.drop n = said f l) : ∀ u ∈ l, u ∈ C := fun u m => by
  obtain ⟨l', e'⟩ := s (fun u => if u ∈ C then f u else ({ (f u).1 with a := (f u).1.a + 1 }, (f u).2)) (o _ fun _ n => if_pos n)
  by_contra n; have := congrArg (·.1.a) (said_eq (e.symm.trans e') u m); simp [n] at this
/-! Texts -/
def hpO {ρ C} (o t) : (hp x o t).Ok ρ (fun _ => C) (WB ρ.c C) := (hpOk (fun _ h => ⟨rfl, h⟩) t).withKeys _
theorem wp_put {ρ B} (r : Vt) : Wp ρ B (put r) fun y => y = r.1.1 ∧ Sat ρ B r.2 := fun _ z => ⟨rfl, fun t m => z.1 t (mem_append_left _ m), fun t m => z.2 t (mem_append_left _ m)⟩
theorem wp_vf {ρ B} (s d j rk ky a) : Wp ρ B ((tv x).vf s d j rk ky a) fun y => let n := nvOf (gk a 1); let r := ver x ((Sx.un s).getD (shU #[])) d j n; (ky = FrameRows.v4 2 ∧ a = xs j n) ∧ y = r.1.1 ∧ Sat ρ B r.2 :=
  (wp_need _).bind fun _ e => (wp_put _).mono fun _ k => ⟨by
    have := tup_inj (@of_decide_eq_true _ (deq ..) e); cases ky; simp only [Leaf.D.l, FrameRows.v4, cons_append, nil_append, cons.injEq] at this; exact ⟨by simp only [FrameRows.v4, this], this.2.2.2.2⟩, k⟩
attribute [local irreducible] verUL in
theorem ver_ok {G : RecursiveGate.Rg} {ρ C w d j n} {m : Nm} (u : Sx.un (G.sh m.id) = some w) (o : Sx.Ok (G.sh m.id)) (z : Sz (G.sh m.id)) (a : G.key.l = vk ρ (FrameRows.v4 2).l) (b : vk ρ (xs j n) = m.x) : let r := ver x w d j n
    Sat ρ (fun _ => C) r.2 → r.1.1.Ok ρ G (WB ρ.c C) ⟨m.m, m.d, r.1.2.map fun u => (vk ρ u.1, (hpO (x := x) (ρ := ρ) (C := C) j (cs 0)).cl u.2.2), vk ρ r.1.1.v1.l, vk ρ r.1.1.v2.l⟩ :=
  ver_uM G (hpO j _) u (by rwa [Sx.Ok, u] at o) (by rwa [Sz, u] at z) a b _
theorem tv_ok {G : RecursiveGate.Rg} (o : G.Ok) : (tv x).Ok G := fun ρ C => ⟨fun o t => ⟨hpO o t⟩, fun j m f d s rk ky a => (wp_vf _ _ _ _ _ _).mono fun y ⟨⟨e1, e2⟩, e3, k⟩ p q t1 t2 t3 => by
  obtain ⟨z, u⟩ := of_decide_eq_true f; obtain ⟨w, u⟩ := Option.isSome_iff_exists.1 u; rw [u] at e3 k; subst e1 e3
  exact ⟨_, ver_ok (m := ⟨p, q, [], [], []⟩) (t3 ▸ u) (t3 ▸ (o.2.2 j m).2.1) (t3 ▸ z) t1 (e2 ▸ t2) k⟩⟩
/-! Claims -/
theorem F_add {a b : F} : a + b = 0 ↔ φ a = φ b := by rw [← CharTwo.add_eq_zero (a := φ a), ← φ_add, ← φ_0]; exact ⟨congrArg _, φ_inj⟩
theorem el3_get {b o n i} (l : i < n) : (el3 b o n)[i]! = ⟨b (o + 3 * i), b (o + 3 * i + 1), b (o + 3 * i + 2)⟩ := by simp [el3, l]
theorem res_eq (κ) : res Y = resG (Y.rg κ) := rfl
include h
theorem valA_eq (m : i ∈ ids) {A : Fs} : let G := Y.rg κ; A.size = G.np i + 1 → φ (valA G.k G.C (G.nb i + 2) (G.nb i) (G.ib i) A) = mle (Rn (G.np i) fun j => φ A[j]!) (Mx (G.nb i + 2) (G.nb i) (Mt G.k G.C)) := by
  intro G s; obtain ⟨-, b, c, -⟩ := ok_id h κ .empty m; generalize e : valA _ _ _ _ _ A = v
  have t : ∀ a b, b ≤ G.np i → (A.set! (G.np i) v).extract a b = A.extract a b := fun a b l => Array.ext (by simp) fun j u _ => by simp at u ⊢; rw [Array.getElem_setIfInBounds_ne]; omega
  have g : (A.set! (G.np i) v)[G.np i]! = v := by simp [s]
  have := decF_ok (A := A.set! (G.np i) v) (ok_k h).1 ⟨Nat.add_le_add_right c.1 2, by have := c.1; omega⟩ b.2 (by
    rw [decF, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; refine ⟨(Array.size_setIfInBounds ..).trans s, g.trans (e.symm.trans ?_)⟩
    unfold valA; rw [t, t, t, t] <;> first | rfl | (simp only [Rg.np, G]; omega))
  exact (congrArg φ g).symm.trans (this.trans (congrArg (mle · _) (R_cg fun j l => by have : G.np i ≠ j := Nat.ne_of_gt l; simp [getElem!_def, this])))
theorem res_dec (m : i ∈ ids) {b} {u : List K} (e : ∀ j < 10 + 3 * ((Y.rg κ).np i + 1), (b j).toBitVec = u.getD j 0) : res Y i b 0 = 0 ↔ (Y.rg κ).Dec i u := by
  have t : ∀ j < (Y.rg κ).np i + 1, φ (el3 b 10 ((Y.rg κ).np i + 1))[j]! = dE (u.drop 10) j := fun j l => by
    simp only [el3_get l, φ, F.t, dE, getD_eq_getElem?_getD, getElem?_drop, ← add_assoc]; simp only [← getD_eq_getElem?_getD]; rw [e _ (by omega), e _ (by omega), e _ (by omega)]
  rw [res_eq κ, resG, if_pos rfl, F_add, t _ (by omega), valA_eq h m (by simp [el3]), show Rn _ _ = Rn _ _ from R_cg fun j l => t j (by omega)]; rfl
theorem res_tru {ρ B n j b} {y : Vo} (m : n.id ∈ ids) (u : y.Ok ρ (Y.rg κ) B n) (e1 : n.v1 = vk ρ y.v1.l) (e2 : n.v2 = vk ρ y.v2.l) (e : ∀ c < 1536, (b c).toBitVec = (gk (blk j y) c).v ρ) :
    res Y n.id b 1 = 0 ∧ res Y n.id b 2 = 0 ↔ (Y.rg κ).Tru n := by
  obtain ⟨⟨-, -, -, l0, -⟩, f, -⟩ := ok_id h κ .empty m; have o := ((ok_rg h κ).2.2 _ m).2.1; have w := v1_ok o (ok_k h) u; have l1 := (lits_id _ m).1.2.2.2.2.2.1
  have t : ∀ s < 8, 0 < s → ∀ q < 64, (⟨b (192 * s + 3 * q), b (192 * s + 3 * q + 1), b (192 * s + 3 * q + 2)⟩ : F) = fE ρ (g ([[], [y.v1, y.v2, y.al], y.gp, y.xz, y.rl, y.rw, y.s, y.cf].getD s []) q) := fun s a p q l => by
    have : ∀ r < 3, b (192 * s + 3 * q + r) = ⟨(gk (g ([[], [y.v1, y.v2, y.al], y.gp, y.xz, y.rl, y.rw, y.s, y.cf].getD s []) q).l r).v ρ⟩ := fun r v => by
      refine congrArg UInt64.ofBitVec ((e _ (by omega)).trans ?_); rw [blk, gk, get_R, if_pos (by omega), if_neg (by omega)]; congr 4 <;> first | omega | (congr 1; omega)
    rw [this 1 (by omega), this 2 (by omega), show b (192 * s + 3 * q) = _ from this 0 (by omega)]; rfl
  have T : ∀ s < 8, 0 < s → ∀ l, [[], [y.v1, y.v2, y.al], y.gp, y.xz, y.rl, y.rw, y.s, y.cf].getD s [] = l → ∀ k ≤ 64, l.length = k → el3 b (192 * s) k = fs ρ l := fun s a p l v k c d =>
    Array.ext (by simp [el3, fs, d]) fun q r _ => by simp only [el3, Array.size_map, Array.size_range] at r; have := t s a p q (by omega); rw [v] at this; simp [el3, fs, this, g, d, r]
  obtain ⟨-, ⟨-, a2, a3, a4, a5⟩, ⟨a6, a7, -⟩, -⟩ := u; obtain ⟨b3, b4, b5, b2⟩ := RecursiveGate.pt_len n.G o; dsimp only at *
  rw [← a3, len_vs] at b3; rw [← a4, len_vs] at b4; rw [← a5, len_vs] at b5; rw [← a2, len_vs] at b2; rw [res_eq κ]; generalize Y.rg κ = G at *; change _ = (G.s n.id).nb + 8 at b3 b5; change _ → _ = (G.s n.id).nb - 11 + 15 ∧ (G.s n.id).nb - 10 = (G.s n.id).nb - 11 + 1 at b2
  simp only [resG, one_ne_zero, if_false, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, F_add]
  rw [T 1 (by omega) one_pos _ rfl 3 (by omega) rfl, T 3 (by omega) (by omega) _ rfl _ (by omega) b3, T 4 (by omega) (by omega) _ rfl _ (by omega) b4, T 5 (by omega) (by omega) _ rfl _ (by omega) b5,
    T 6 (by omega) (by omega) _ rfl _ le_rfl (fn_of a6).1, T 7 (by omega) (by omega) _ rfl _ (by omega) (fn_of a7).1, (el3_get Nat.one_pos).trans (t 2 (by omega) two_pos 0 (by omega)), Rg.Tru, e1, e2, ← w]
  refine and_congr (Eq.congr rfl (congrArg φ (if_ctx_congr .rfl (fun r => ?_) fun _ => rfl))) (Eq.congr rfl ?_)
  · have := b2 r; rw [T 2 (by omega) two_pos _ rfl _ (by omega) (this.1.trans (by omega))]; rfl
  erw [v2F_g f.1 (by rw [fs_len]; exact b3) (by rw [fs_len]; exact b5), ls_fs, ls_fs, a3, a5]
  exact congrArg _ (funext fun _ => Finset.sum_congr rfl fun q m => congrArg (· * _) ((fs_get ..).trans ((congrFun (fn_of a7).2 q).trans (if_pos (Finset.mem_range.1 m)))))
end ReadStatement.NodeTexts
