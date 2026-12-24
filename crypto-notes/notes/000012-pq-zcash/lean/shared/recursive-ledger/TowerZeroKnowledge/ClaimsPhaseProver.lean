import TowerZeroKnowledge.MaskedNodeClaims
/-! The claims phase of the masked node: its honest prover is accepted, and its words are all padded. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem rp_ok : ∀ (rl : List (ℕ × ℕ × ℕ)) (b : ℕ) (t : ℕ → K), (∀ i : Fin rl.length, rl[i].1 = b + i ∧ rl[i].2.1 < b + i ∧ rl[i].2.2 < b + i) →
    (∀ m < b, rp rl t m = t m) ∧ ∀ y ∈ rl, rp rl t y.1 = rp rl t y.2.1 * rp rl t y.2.2
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ m => by cases m⟩
  | y :: l, b, t, h => by
    have a : y.1 = b + 0 ∧ y.2.1 < b + 0 ∧ y.2.2 < b + 0 := h ⟨0, by simp⟩
    have i := rp_ok l (b + 1) (Function.update t y.1 (t y.2.1 * t y.2.2)) fun i => by
      have : l[i].1 = b + (i + 1) ∧ l[i].2.1 < b + (i + 1) ∧ l[i].2.2 < b + (i + 1) := h i.succ
      omega
    rw [show rp (y :: l) t = rp l (Function.update t y.1 (t y.2.1 * t y.2.2)) from rfl]
    refine ⟨fun m k => by rw [i.1 m (by omega), Function.update_of_ne (by omega)], List.forall_mem_cons.mpr ⟨?_, i.2⟩⟩
    rw [i.1 _ (by omega), i.1 _ (by omega), i.1 _ (by omega), Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
namespace Mk
variable {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {enc : List K → Msg} {ε : ℝ}
theorem Y_sy (hA : A.OK) (V V') : Sy ((Z.Y N).q V) ((Z.Y N).q V') fun u v a b => a = b ∧ TS (Z.Y N).I ((Z.Y N).E V V') True u v := by
  have m : (Z.Y N).E V V' → A.vec P.n (V 0 3) = A.vec P.n (V' 0 3) := fun e => funext₂ fun c i => by
    unfold Clms.vec; cases y : A.fa c i with | none => rfl | some m => exact funext (e.2 m (hA.2.2 _ _ _ y).1)
  refine .chal fun c => .send (by simp [pdw]) (Sy.bind (rT_sy0 (E1 := (Z.Y N).E V V') fun e => by rw [m e]) ?_)
  rintro _ _ q _ _ ⟨rfl, -, u⟩
  refine .chal fun k => .send (by simp [pdw]) (.chal fun be => .ret ⟨rfl, (TS.pdEq fun e => by simp only [e.1]).app (u.app ((TS.pdEq fun e => congrArg _ (funext fun j => ?_)).app .nil))⟩)
  split_ifs; swap; rfl
  unfold Clms.kt; split_ifs with l
  · simp only [ip_push', e.2 j l]
  · simp only [ip_push', e.1]
theorem yok (h : Z.OK N ε) (r : Z.Rp) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) : Z.YOK N enc := by
  refine ⟨fun V ρ e z H => ?_, IP.safe_chal0 le_rfl fun _ _ => RL.any _ fun _ => IP.safe_chal0 le_rfl fun _ _ => IP.safe_chal0 le_rfl fun _ => by simp [IP.Safe], Y_sy h.hA⟩
  have lf := (h.lf _ z).2; have lr := r.lf _ z
  simp only [Y, e]; unfold pre
  generalize P.val ρ 3 = d at *
  refine .chal fun c => TaggedProvers.sendP hd fun y cy => Fq.bind (mq_fq hd _ (fun m rs => ⟨Deg.sum _ fun i _ => Deg.cmul _ (ip_T 0 _ _ m rs).1, by simp only [(ip_T 0 _ _ m rs).2, mul_add, sum_add_distrib]⟩) _ _ ?_) ?_
  · rw [M_v, cy 0 one_pos]; exact sum_congr rfl fun i m => by rw [H i (mem_range.mp m)]; rfl
  rintro _ ⟨a, w⟩ ⟨rfl, la, u⟩
  replace la : a.length = A.off 8 := by simpa using la
  refine .chal fun k => TaggedProvers.sendP hd fun f cf => .chal fun be => ?_
  dsimp only at u cf ⊢
  generalize List.ofFn c.1 = η at *
  have o := rp_ok Z.rl _ (fun m => if m < A.nf + 1 then ip P.n (A.kt η a m) d else 0) r.ord
  have t1 : ∀ m < A.nf + 1, pm P.n Z.sw Z.k2 (N.dK f) d m = ip P.n (A.kt η a m) d := fun m l => by rw [cf m (by omega), o.1 m (by omega), if_pos l]
  have t2 : pm P.n Z.sw Z.k2 (N.dK f) d (A.nf + 1) = 0 := by rw [cf _ (by omega), o.1 _ (by omega), if_neg (by omega)]
  have t3 : ∀ x ∈ Z.rl.map fun t => (M Z.sw Z.k2 (N.dK f) t.1 + mul Z.sw Z.sp Z.k2 (N.dK f) t.2.1 t.2.2 : AV K P.n), x.1 d = 0 := List.forall_mem_map.mpr fun t m => by
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    have b : Z.rl[i].1 = A.nf + 2 + i ∧ Z.rl[i].2.1 < A.nf + 2 + i ∧ Z.rl[i].2.2 < A.nf + 2 + i := r.ord ⟨i, l⟩
    rw [add_v, M_v, mul_v, lr _ m, add_zero, cf _ (by omega), cf _ (by omega), cf _ (by omega), o.2 _ m, CharTwo.add_self_eq_zero]
  refine .ret ⟨⟨rfl, rfl, rfl, ?_⟩, fun x m => (List.mem_append.mp m).elim (t3 x) fun m => ?_⟩
  · simp only [add_v, sum_v, smul_v, M_v, t2, add_zero]
    rw [sum_congr rfl fun m l => by rw [t1 m (mem_range.mp l)]]
    simp only [ip, sum_mul, mul_sum, mul_assoc]; exact sum_comm
  obtain rfl := List.mem_singleton.mp m
  simp only [add_v, sum_v, smul_v, M_v, t2, mul_zero, add_zero, u, cy 0 one_pos, t1 _ (Nat.lt_succ_self _)]
  rw [Clms.kt, if_neg (lt_irrefl _), ip_push']
  refine CharTwo.add_eq_zero.mpr (congrArg (· + _) (sum_congr rfl fun i m => congrArg _ ?_))
  rw [pv_eq _ _ _ _ _ _ _ (fun _ _ => rfl) (fun x m => t3 x (pv_mem _ _ _ _ _ _ (h.cov i) x m)), tvl_prod _ _ _ (lf i), ← (h.fl i).2]
  have := A.mle_tens a (A.vec P.n d i) 8 la.ge
  rw [← la, List.take_length] at this
  refine Eq.trans (b := mle a (A.Tb i) * mle a (A.tens (A.vec P.n d i) 8)) (by simp [ip, mle]) ?_
  rw [this]; refine congrArg _ (prod_congr rfl fun j _ => ?_)
  unfold Clms.vec
  cases y : A.fa i j with
  | none => rfl
  | some m =>
    obtain ⟨l, rfl⟩ := h.hA.2.2 _ _ _ y
    rw [Option.elim_some, Option.elim_some, t1 m (by omega), Clms.kt, if_pos l, ip_push', mle_eq, ip]
end Mk
#print axioms Mk.yok
end TowerProofs
