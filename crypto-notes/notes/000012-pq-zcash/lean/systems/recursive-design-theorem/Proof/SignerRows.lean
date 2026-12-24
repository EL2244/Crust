import Proof.VerifierAgrees
/-! The signature in a signer's row does not depend on answers outside the table's calls. -/
namespace ReadStatement.SignerCheck
open TowerField List WordSigSet
open Leaf (D Dg)
open CompiledCircuits hiding Lay vr vars back
open ChainSigSet (Van VB v_key)
variable {ρ τ : Env}
theorem pos_eq {l} (h : l.map (Rw.val ρ) = l.map (Rw.val τ)) : pos ρ l = pos τ l := by simp only [pos, VB, v_c, v_t, h]
theorem rows_eq : ∀ {l}, l.map (Rw.val ρ) = l.map (Rw.val τ) → ∀ p, (tags ρ (·.tag.1) p l = tags τ (·.tag.1) p l ∧ tags ρ (·.tag.2) p l = tags τ (·.tag.2) p l) ∧ ∀ t, find ρ p t l = find τ p t l
  | [], _, _ => ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
  | r :: l, h, p => by
    have i := rows_eq (cons.inj h).2 p; have e := (cons.inj h).1; simp only [Rw.val, Prod.mk.injEq] at e
    simp only [tags, find, pos_eq h, i, e, VP, VL, and_self, implies_true]
theorem cover_eq {s t x y l} (a : Van ρ (cover s t x y l)) (b : Van τ (cover s t x y l)) (h : ∀ p, tags ρ t p l = tags τ t p l) : x.v ρ = x.v τ ∧ y.v ρ = y.v τ := by
  obtain ⟨a0, a1, a2⟩ := van_cover.1 a; obtain ⟨b0, b1, b2⟩ := van_cover.1 b
  rw [← a2, ← a1, h, h, h, b0, ← b2, ← b1] at a0; exact ⟨((BitVec.xor_left_inj _).1 ((BitVec.xor_left_inj _).1 a0)).symm, by rw [← a1, h, b1]⟩
theorem back_eq {k v d rt} (hd : d < 2 ^ 64) (hv : v ≤ 80) : ∀ ys w bs x, Van ρ (walkT k v d rt ys w bs x) → Van τ (walkT k v d rt ys w bs x) → ys.map (VY ρ) = ys.map (VY τ) → (∀ u ∈ w, u.2.map (Rw.val ρ) = u.2.map (Rw.val τ)) →
    back ρ (V4 ρ k) v d ys w (bs.map (VB ρ)) (VW ρ x) = back τ (V4 τ k) v d ys w (bs.map (VB τ)) (VW τ x)
  | [], _, _, _, _, _, _, _ => rfl
  | y :: r, w, bs, x, a, b, e, q => by
    have m : ∀ {ρ}, Van ρ (walkT k v d rt (y :: r) w bs x) → V4 ρ (putT v (w.headD (0, [])).1 (cutT v (ChainSigSet.kh (ChainSigSet.tP (some y.ctr)) (mapD (ChainSigSet.pin y.ctr) k) (msgI (ChainSigSet.tP (some y.ctr)) r.length bs x y.ctr)))) =
        msg ρ.c (V4 ρ k) v d r.length (bs.map (VB ρ)) (VW ρ x) (y.ctr.v ρ) := fun h => by
      have s := (layer_ok (v_step _ _ _) hd hv (by rw [v_y hv]; exact (put_ok hv (cut_low ..) _ _).1.le (by omega)) (forall_mem_append.1 h).1).1
      rw [v_y hv] at s ⊢; exact put_slack hv (cut_low ..) s
    have z := rows_eq (ρ := ρ) (τ := τ) (l := (w.headD (0, [])).2) (by cases w; rfl; exact q _ (.head _)); have ma := m a; have mb := m b
    simp only [walkT, layer, Van, forall_mem_append, forall_mem_cons, cons_append] at a b
    have i := back_eq hd hv r _ _ _ a.2.2 b.2.2 (cons.inj e).2 fun u m => q u (mem_of_mem_tail m); have c1 := cover_eq a.2.1.1 b.2.1.1 fun p => (z p).1.1; have c2 := cover_eq a.2.1.2.1 b.2.1.2.1 fun p => (z p).1.2
    replace e := (cons.inj e).1; simp only [VY, WordSigSet.Lay.mk.injEq] at e; simp only [v_key, v_up, map_drop] at i
    rw [back, back, i, ← ma, ← mb, show V4 ρ _ = V4 τ _ from D.ext c1.1 c1.2 c2.1 c2.2]; simp only [opens, e, z]
variable {S : Set} (hd : S.d < 2 ^ 64) (hv : S.v ≤ 80)
include hd hv
theorem wit_eq {k m} {w : Wit} (a : Van ρ (zeros S k m w)) (b : Van τ (zeros S k m w)) (p : V4 ρ w.p = V4 τ w.p) (r : V4 ρ w.r = V4 τ w.r) (f : w.fors.map (VT ρ) = w.fors.map (VT τ)) (l : w.lays.map (VY ρ) = w.lays.map (VY τ))
    (q : ∀ u ∈ w.rw, u.2.map (Rw.val ρ) = u.2.map (Rw.val τ)) : w.sig ρ S (V4 ρ m) = w.sig τ S (V4 τ m) := by
  have := back_eq hd hv _ _ _ _ (forall_mem_append.1 (forall_mem_append.1 a).2).2 (forall_mem_append.1 (forall_mem_append.1 b).2).2 l q
  rw [v_fors, v_fors] at this; simp only [Wit.sig, v_mid, v_draw, this]; congr 1
theorem sig_on {c c' q σ} {k m : Dg} (a : (stm S).Met c q σ) (b : (stm S).Met c' (k.l ++ m.l) σ) : WordSigSet.verify c S k m (sigOf S c' σ) = true := by
  have l : ∀ h o, (lays S.v o h).map (VY ⟨σ, c, fun _ _ => []⟩) = (lays S.v o h).map (VY ⟨σ, c', fun _ _ => []⟩) := fun h => by
    induction h with
    | nil => exact fun _ => rfl
    | cons _ _ ih => intro o; simp only [lays, map_cons, ih, VY, vs, map_map]; rfl
  have := wit_eq (ρ := ⟨σ, c, fun _ _ => []⟩) (τ := ⟨σ, c', fun _ _ => []⟩) (k := ⟨vr 0, vr 1, vr 2, vr 3⟩) (m := ⟨vr 4, vr 5, vr 6, vr 7⟩) (w := vars S) hd hv (fun z m => a.1 z.2 (mem_map_of_mem m)) (fun z m => b.1 z.2 (mem_map_of_mem m)) rfl rfl
    (by simp only [vars, VT, vs, map_map, Function.comp_def]; rfl) (l _ _) (forall_mem_map.2 fun _ _ => by simp only [map_map]; rfl)
  exact (show sigOf S c σ = sigOf S c' σ from this) ▸ met_verify S hd hv ⟨a.1, b.2⟩
omit hd hv
attribute [local irreducible] Rel.checkC tableC parts' WordSigSet.stm real WordSigSet.verify verify
theorem _root_.ReadStatement.sigOn (r : RealEq) : SigOn := fun c z i w C k m id n t u s σ a h => by
  obtain ⟨j, l, rfl⟩ := mem_map.1 a; have t := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 t j l)).1).2
  have G : (dial c).G = stm (dial c).Sb := (ite_eq_right (by decide : ¬3 = 1)).trans ((ite_eq_right (by decide : ¬3 = 2)).trans (ite_eq_left rfl))
  have e : ∀ S : Set, S.d = 84 → S.a = 8 → S.k = 26 → S.hs = hs → S.id = toD (setId c) → S.v = 77 → S.z = 11 → S = ⟨⟨84, 8, 26, hs, toD (setId c)⟩, 77, 11⟩ := by rintro ⟨⟨⟩⟩ ⟨⟩ ⟨⟩ ⟨⟩ a b ⟨⟩ ⟨⟩; cases a; cases b; rfl
  replace e := e _ rfl rfl rfl rfl id rfl rfl; rw [G] at t h; generalize (dial c).Sb = S at t h e
  refine ⟨_, fun f x => verify_of (s := sigOf S realC fun n => CompiledCircuits.ev w ((z.d.w i j).2.2.var n)) ?_⟩
  rw [← e]; refine sig_on (by rw [e]; exact (by decide : 84 < 2 ^ 64)) (by rw [e]; exact (by decide : 77 ≤ 80)) (parts_sound (Lg := RecursiveGate.gr (cf f)) (fun _ _ _ _ _ _ _ h => h) u.1
    (fun j l => ⟨fun o => ((u.2.1 j l).1 o).imp fun _ y => ⟨?_, y.2⟩, (u.2.1 j l).2⟩) (tableC_holds ((ite_eq_right (by simp [n])).mp u.2.2)) _ _ _ t).1 h
  have := x (s _ (mem_filterMap.2 ⟨j, mem_range.2 l, ite_eq_left o⟩)); rw [RecursiveGate.gr, ← real_graph _ _ _ _ _ _ _ y.1, ← r, cf, cf]; simp only [this]
#print axioms sigOn
end ReadStatement.SignerCheck
