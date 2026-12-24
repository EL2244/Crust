import GenericNodeText.RegionWeights
import Region.TwoTableFold
import RecursiveGate.VerifierCut
import RecursiveVerifier.RowsToNode
/-! The claims of a node's text carry the weights of the interface; rank tests. -/
namespace GenericNodeText
open CompiledCircuits TowerField Finset RecursiveVerifier RecursiveVerifier.NodeText RecursiveGate
open TowerProofs (mle trunc eqT)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable {ρ : Env} {G : RecursiveGate.Rg} {i : ℕ} {n : Nm} {y : Vo}
@[reducible] def dim (G : RecursiveGate.Rg) (i : ℕ) : Dm := ⟨G.nb i + 2, G.nb i, G.ib i, G.nq i, RegionReader.nw G.rd, RegionReader.s G.rd⟩
theorem cut_n2 : (dim G i).cut.sum = RegionReader.n2 G.rd := by simp [Dm.cut, RegionReader.n2]; omega
/-- the text's claim c is the claim y -/
def Cr.Is (ρ : Env) (d : Dm) (c : Cr) (y : FF × (ℕ → FF)) : Prop := NodeText.ev ρ c.v = y.1 ∧ ∀ r : List FF, d.cut.sum ≤ r.length → mle (r.take d.cut.sum) (c.W ρ d) = mle (r.take d.cut.sum) y.2
theorem cutR {m a l} (f : ℕ → FF) (h : a + l ≤ m) : ((R m f).drop a).take l = Rn l fun t => f (a + t) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; rw [add_assoc, R_add, List.drop_left' (len_R ..), take_R _ (by omega)]; rfl
theorem W_c0 {h} (e : n.m = vk ρ h) : (c0 (dim G n.id) h).W ρ (dim G i) = G.wt i n 0 ∧ NodeText.ev ρ (c0 (dim G n.id) h).v = dE (n.m.drop 10) (G.np n.id) := by
  have t : vk ρ (h.drop 10) = n.m.drop 10 := e ▸ List.map_drop ..
  have u : vs ρ (els (h.drop 10) (dim G n.id).n1) = R (dim G n.id).n1 (dE (n.m.drop 10)) := by rw [els, vs, map_R, ← t]; exact R_cg fun _ _ => ev_el ..
  refine ⟨W_pt.trans ?_, (ev_el ..).trans (congrArg (dE · _) t)⟩
  simp only [vs_take, vs_drop, u]; dsimp only [Dm.n1]
  rw [take_R _ (by omega), cutR _ (by omega), cutR _ (by omega), R_add (_ + 8), List.drop_left' (len_R ..)]; simp only [RecursiveGate.Rg.wt, if_true, zero_add]; rfl
theorem W_r0 {h} (e : n.m = vk ρ h) (l : RegionReader.n2 G.rd ≤ G.np n.id) : (r0 (dim G n.id) h).Is ρ (dim G i) (dE (n.m.drop 10) (G.np n.id + 1), eqT (Rn (RegionReader.n2 G.rd) (dE (n.m.drop 10)))) := by
  have t : vk ρ (h.drop 10) = n.m.drop 10 := e ▸ List.map_drop ..
  have u : vs ρ (els (h.drop 10) (dim G n.id).pt) = R (G.np n.id) (dE (n.m.drop 10)) := by rw [els, vs, map_R, ← t]; exact R_cg fun _ _ => ev_el ..
  refine ⟨(ev_el ..).trans (congrArg (dE · _) t), fun r _ => congrArg _ ?_⟩
  have := tn_eq (dim G i).cut (R (G.np n.id) (dE (n.m.drop 10))) (by rwa [cut_n2, len_R]); rw [cut_n2, take_R _ l, ← u, vs, ← map_cuts, List.map_map] at this
  rw [Cr.W, r0, List.map_map]; exact this
theorem wz_six {d : Dm} {A B x y z k v u f g} {t : List E} (a : ∀ i < 64, Lw.W ρ f i = A i) (b : ∀ i < 64, fn ρ g i = B i) (c : ∀ i < 4, fn ρ t i = List.getD k i 0) (e : NodeText.ev ρ v = u) :
    Cr.Is ρ d ⟨[f, .tab g, .pt x, .pt y, .pt z, .tab t], v⟩ (u, wz d.nr d.s A B (vs ρ x) (vs ρ y) (vs ρ z) k) := ⟨e, fun r l => by
  have s : d.cut.sum = 12 + (d.nr + d.s + 8) + 2 := by simp [Dm.cut]; omega
  have p : ∀ (q : List FF) n i, i < 2 ^ (q.take n).length → i < 2 ^ n := fun _ _ _ m => m.trans_le (Nat.pow_le_pow_right two_pos (List.length_take_le ..))
  rw [Cr.W, mle_tn _ _ _ rfl l, wz_mle (by simp; omega), s]
  simp (disch := omega) only [Dm.cut, cuts, List.map_cons, List.zipWith_cons_cons, List.prod_cons, List.drop_take, List.take_take, List.drop_drop, min_eq_left, Nat.add_sub_cancel_left, Lw.W, List.zipWith_nil_left, List.prod_nil, mul_one, mul_assoc, ← Nat.add_assoc]
  exact congrArg₂ _ (mle_cg fun i m => a i (p _ _ _ m)) (congrArg₂ _ (mle_cg fun i m => b i (p _ _ _ m)) (congrArg _ (congrArg _ (congrArg _ (mle_cg fun i m => c i (p _ _ _ m))))))⟩
variable {L} (o : y.Ok ρ G L n)
include o
theorem W_c1 : let c := c1 (G.sh n.id).isRight (G.s n.id).nb y; c.W ρ (dim G i) = G.wt i n 1 ∧ c.v = y.v1 ∧ ∀ z ∈ c.sk, NodeText.ev ρ z.2 = ∏ j ∈ range 64, (NodeText.ev ρ z.1 + ptE j) ∧ NodeText.ev ρ z.2 ≠ 0 := by
  obtain ⟨-, ⟨⟨a1, a2⟩, a3, a4, a5, -⟩, ⟨a6, -, a7⟩, -⟩ := o
  have s : trunc 64 (fn ρ y.s) = trunc 64 (pt n.G (G.sh n.id)).s := by rw [(fn_of a6).2]; exact funext fun _ => ite_congr rfl (if_pos ·) fun _ => rfl
  have z : NodeText.ev ρ (y.gp.headD Z) = (pt n.G (G.sh n.id)).gp.headD 0 := by rw [← a3]; cases y.gp; exacts [ev_Z, rfl]
  unfold c1 RecursiveGate.Rg.wt; simp only [one_ne_zero, if_true, if_false]; split
  · exact ⟨by rw [W_wide (by simp), s, a5, ← a3, ← a2, ← a1]; simp only [vs, List.map_append, List.map_drop, List.map_take, List.map_reverse, List.map_cons, List.map_nil, ev_Z, ev_O], rfl, nofun⟩
  · next e => exact ⟨by rw [W_skip (by simp), s, a5, z, vs_take, a4, ← a2, ← a1]; simp only [vs_cons, vs_nil, ev_O]; rfl, rfl, by rintro _ ⟨⟩; dsimp only; rw [z]; exact a7 (Sum.not_isRight.1 e)⟩
theorem W_c2 {ids} (h : ∀ x, eqT (vs ρ ids) x = if x = n.id then 1 else 0) : (c2 ids y).W ρ (dim G i) = G.wt i n 2 := by
  obtain ⟨-, ⟨-, -, a4, -, a5⟩, ⟨-, a6, -⟩, -⟩ := o
  rw [c2, W_glue h fun s l => (congrFun (fn_of a6).2 s).trans (if_pos l), vs_drop, vs_drop, vs_take, a4, a5]; rfl
theorem W_r1 (_ : G.rg n.id) (s : RegionReader.s (G.s n.id).rx = RegionReader.s G.rd) (v : ∀ j < 2, fn ρ y.vr j = dE n.v2 (j + 1)) : let p := pt n.G (G.sh n.id); let P := G.fx n.id; List.Forall₂ (Cr.Is ρ (dim G i)) (r1 (dim G i) y)
    [(dE n.v2 1, P.w3 (RegionReader.nw G.rd) (p.gp.headD 0) p.al p.xz p.rl p.gp.tail p.s)] := by
  obtain ⟨-, ⟨⟨a1, a2⟩, a3, a4, a5, -⟩, ⟨a6, -⟩, -⟩ := o
  have z : NodeText.ev ρ (y.gp.headD Z) = (pt n.G (G.sh n.id)).gp.headD 0 := by rw [← a3]; cases y.gp; exacts [ev_Z, rfl]
  have b := fun j l => (congrFun (fn_of a6).2 j).trans (if_pos l)
  simp only [Fx.w3, s]; rw [← z, ← a5, ← a4, ← a3, ← a2, ← a1, show (vs ρ y.gp).tail = vs ρ y.gp.tail from List.map_tail.symm]
  simp only [← vs_take]
  exact .cons (wz_six (fun _ _ => rfl) b (fun j l => by interval_cases j <;> simp [fn, NodeText.g]) (v 0 (by omega))) .nil
omit o
variable {B : ℕ → NodeText.Cu → Prop}
theorem wp_lo16 (w) : Wp ρ B (lo16 w) fun b => (∀ i < 16, (gk b i).v ρ = RowChecker.bitK ((w.v ρ).toNat.testBit i)) ∧ (w.v ρ).toNat < 2 ^ 16 :=
  (wp_any _).bind fun v _ => (wp_zeros _).bind fun _ h => .pure <| by
    have h := h _ (.head _)
    rw [v_xr] at h; replace h := BitVec.xor_eq_zero_iff.1 h
    rw [v_lin, map_R, R_cg (h := fun i => kmul (RowChecker.bitK (ρ.v (v + i) = 1)) (.twoPow 64 (0 + i))) fun i u => by simp only [gk, get_R, u, if_true, zero_add]; rfl] at h
    have q : ∀ j, (w.v ρ).toNat.testBit j = (j < 16 && ρ.v (v + j) = 1) := fun j => by
      rw [← BitVec.getLsbD, h, BitVec.getLsbD_xor, R, bit_sum (fun i => ρ.v (v + i) = 1) 0 j _ List.nodup_range fun i m => by have := List.mem_range.1 m; omega]; simp
    exact ⟨fun i u => by simp only [q, gk, get_R, u, if_true, decide_true, Bool.true_and]; rfl, Nat.lt_pow_two_of_testBit _ fun j l => by simp [q, l]⟩
theorem wp_ltW (x y) : Wp ρ B (ltW x y) fun l => ((x.v ρ).toNat < 2 ^ 16 ∧ (y.v ρ).toNat < 2 ^ 16) ∧ l.v ρ = RowChecker.bitK ((x.v ρ).toNat < (y.v ρ).toNat) := by
  wp wp_lo16 x with a, ⟨ha, u⟩; wp wp_lo16 y with b, ⟨hb, v⟩
  generalize (x.v ρ).toNat = X at *; generalize (y.v ρ).toNat = Y at *
  refine (wp_fl (fun r l => ∃ j, r = List.range' j (16 - j) ∧ j ≤ 16 ∧ l.v ρ = RowChecker.bitK (X % 2 ^ j < Y % 2 ^ j)) (fun j r l ⟨t, e, _, h⟩ => (wp_mulk ..).bind fun p q => .pure ?_) _ _ ⟨0, rfl, by omega, by simp [Nat.mod_one]; rfl⟩).mono fun l ⟨j, e, c, h⟩ => ⟨⟨u, v⟩, ?_⟩; swap
  · obtain ⟨m, c⟩ : ∃ m, 16 - t = m + 1 := ⟨15 - t, by have := congrArg List.length e; simp at this; omega⟩
    rw [c] at e; cases e; refine ⟨_, by rw [show 16 - (j + 1) = m by omega], by omega, ?_⟩
    rw [← TowerProofs.HiddenFolds.ek_mul] at q; have := Nat.mod_lt X (Nat.two_pow_pos j); have := Nat.mod_lt Y (Nat.two_pow_pos j)
    rw [v_xr, TowerProofs.HiddenFolds.ek_inj q, v_xr, v_xr, ha j (by omega), hb j (by omega), h, Nat.mod_pow_succ, Nat.mod_pow_succ, ← Nat.toNat_testBit, ← Nat.toNat_testBit,
      show ∀ a b c, kmul (RowChecker.bitK a ^^^ RowChecker.bitK b) (RowChecker.bitK c ^^^ RowChecker.bitK b) ^^^ RowChecker.bitK c = RowChecker.bitK (if a = b then c else b) by decide +kernel]
    cases X.testBit j <;> cases Y.testBit j <;> simp <;> congr <;> simp <;> omega
  · rwa [show j = 16 by have := congrArg List.length e; simp at this; omega, Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt v] at h
theorem wp_ge (N x y) : Wp ρ B (ge N x y) fun _ => (y.v ρ).toNat ≤ (x.v ρ).toNat :=
  .ite (fun _ => (wp_ltW ..).bind fun _ e => (wp_zeros _).mono fun _ h => not_lt.1 fun c => by simpa [e.2, c, RowChecker.bitK] using h _ (.head _)) fun _ => wp_geq ..
theorem wp_lt (N x y) : Wp ρ B (lt N x y) fun _ => (x.v ρ).toNat < (y.v ρ).toNat :=
  .ite (fun _ => (wp_ltW ..).bind fun _ e => (wp_zeros _).mono fun _ h => by_contra fun c => by simpa [e.2, c, RowChecker.bitK] using h _ (.head _)) fun _ => wp_less ..
#print axioms W_c1
#print axioms wp_ge
end GenericNodeText
