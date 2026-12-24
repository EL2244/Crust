import WalletProgram.BlockKeeping
import WalletProgram.PlanFeeLaws
/-! A full block counts as full at the host. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} {U : Univ (linkK cf X st).prog}
theorem sec_size (x : FixedLane.Sc) : (TransparentLane.secC.enc x).length ≤ (enc x).size := by
  show _ ≤ (_ ++ FixedLane.ba _ : ByteArray).size; rw [ByteArray.size_append]; exact Nat.le_add_left _ _
theorem u_mono {c n l l' o} (h : l ≤ l') : WalletRules.Form.u ⟨c, n, l, 0, o⟩ ≤ WalletRules.Form.u ⟨c, n, l', 0, o⟩ := by simp only [WalletRules.Form.u, Relay.units, Relay.up]; omega
theorem sum_mono {α} {f g : α → Nat} (h : ∀ a, f a ≤ g a) : ∀ l : List α, (l.map f).sum ≤ (l.map g).sum | [] => Nat.le_refl _ | a :: l => Nat.add_le_add (h a) (sum_mono h l)
theorem sub_sum {l m : List Nat} (h : l <+ m) : l.sum ≤ m.sum := by induction h <;> simp only [sum_cons, sum_nil] <;> omega
theorem units_ge (t : FitH cf X F sp) {g b c} (u : U.ch (b :: c)) (z : g.born ≤ c.length) : (((OnceLinks.txsOf (setup cf X) b).filter (·.sec.all (!·.2.1))).map (·.u (setup cf X))).sum ≤ ((readK cf X st).blk g c b).units := by
  obtain ⟨⟨_, _, v, o⟩, u'⟩ := id u; obtain ⟨_, _, d, -⟩ := OnceLinks.gd_of u' v o; have T := (took t.fit u).2.2 _ _ rfl; rw [blk_eq]; dsimp only; rw [if_neg (by simp; omega)]
  obtain ⟨l, _, _, _, bw, p, -, rfl, A, q, -⟩ := OnceLinks.blk_perm t.tie t.lane d; obtain rfl : resK cf X c b = l := (cons.inj p).1
  generalize eb : map (map fun y : Body W × Nat × W => if st then (y.1, y.2.1, W4.z) else y) _ = B
  have bb : WalletNet.bodies B = WalletNet.bodies (resK cf X c b).1 := by rw [← eb]; cases st <;> simp [WalletNet.bodies, ← map_flatten, Function.comp_def]
  have nz : ∀ y ∈ B.flatten, y.1.n ≠ 0 := fun y m => let ⟨z, a, b⟩ := mem_map.1 (bb ▸ mem_map_of_mem m : y.1 ∈ WalletNet.bodies _); b ▸ T.nz z a
  have wr : FixedLane.wire ⟨b.2.2.toArray⟩ = some bw := by rw [FixedLane.wire, ba_list]; exact A.dec
  have ti := A.tie; simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq] at ti; have rb : readB (setup cf X).c (cutG b.2.2).1 = (bw.tied.map (·.map (bw.y, false, ·)), bw.free.map (bw.y, false, ·) ++ [(bw.y, true, ⟨Lane.vO bw.cb, bw.y, bw.extra, [], bw.cb⟩)]) := by rw [readB, show Cf.dec _ _ = _ from A.dec]; rfl
  have ln : bw.tied.length = B.flatten.length := ((length_map ..).symm.trans ((congrArg (·.1.length) rb).symm.trans ti.1.1)).trans ((length_map ..).trans (((length_map ..).symm.trans (congrArg length bb.symm)).trans (length_map ..)))
  have zz {α β γ} (f : α → Option β → γ) (h : List α) (r : List (Option β)) (e : r.length = h.length) : h.zipIdx.map (fun z => f z.1 r[z.2]?.join) = (h.zip r).map fun z => f z.1 z.2 :=
    ext_getElem (by simp [e]) fun i p q => by simp at p; have : i < r.length := e ▸ p; simp [this]
  refine Nat.le_trans (Nat.le_of_eq (((OnceLinks.order_perm _ _).filter _).map _).sum_nat) ?_; rw [rb, q.trans bb.symm]
  simp only [keep, wr, show (unm (addM cf.d.o B _ _)).1 = B from congrArg (·.1) (addM_kept (d := cf.d) nz).1, Option.bind_some, Option.toList_some, flatMap_singleton, WalletRules.countAll]
  rw [zz (fun (y : Body W × Nat × W) (s : Option FixedLane.Sc) => (⟨y.1.As.length, ((bodyC _).enc y.1).length, (s.map (enc · |>.size)).getD 0, 0, (s.map (·.outs.length)).getD 0⟩ : WalletRules.Form)) _ _ ln]
  rw [map_append, ← append_assoc, filter_append, show filter _ (map _ [_]) = [] from rfl, append_nil]; refine Nat.le_trans (sub_sum (filter_sublist.map _)) ?_
  simp only [WalletNet.bodies, zip_map_left, zip_map_right, map_append, map_map, sum_append]
  refine Nat.add_le_add (sum_mono (fun ⟨y, s⟩ => ?_) _) (sum_mono (fun s => u_mono (sec_size s)) _)
  simp only [Function.comp, OnceLinks.Tx.u, Prod.map, id, Option.map_some, Option.getD_some, body_len]; cases s; exact Nat.le_refl _; exact u_mono (sec_size _)
theorem law_full (t : FitH cf X F sp) (sc : 0 < cf.scale) {g k b c y} (u : U.ch (b :: c)) (z : g.born ≤ c.length) (f : OnceLinks.full (setup cf X) b = true)
    (h : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).chain.head? = some y) : 436 < (env cf st).units y := by
  have e : y.units = ((readK cf X st).blk g c b).units := by rw [viewOf_eq] at h; cases st <;> cases h <;> rfl
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (of_decide_eq_true f) (e ▸ units_ge t u z)) (Nat.le_mul_of_pos_left _ sc)
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_full
