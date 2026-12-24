import Proof.GameShares
import Proof.TwoStageIdeal
/-! A program on the cipher, run on bundles. -/
open Finset Classical
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
namespace ReadStatement
open TowerProofs Rows
variable {X α : Type} [Fintype X] {J : ℕ} (b : Bun ((D × D) ⊕ X) Out In J) (r : ∀ k, b.Real (.inl k))
noncomputable def sim : ℕ → Pg α → OP (In ⊕ ({k // b.Real k} × Out)) (In × (Fin J → Out)) (Option α)
  | n + 1, .ask u k => .ask (.inl (ow b (zc u)).1) fun e => sim n (k (cmp (fun _ _ => eO.symm (e.2 (ow b (zc u)).2)) u))
  | n + 1, .inv m y k => .ask (.inr (⟨_, r (eW m.1, eW m.2)⟩, eO y)) fun e => sim n (k (eO.symm (epsilon fun x => let o := b.own (.inl (eW m.1, eW m.2), x); o.1 = e.1 ∧ e.2 o.2 = eO y)))
  | _, .done a => .ret a
  | _, _ => .ret none
def At (C : Set Call) (D : Finset (In × (Fin J → Out))) : Prop := (∀ u ∈ C, ∃ s, ((ow b (zc u)).1, s) ∈ D) ∧ ∀ e ∈ D, ∃ z, e.1 = (ow b z).1 ∧ ∀ u, zc u = z → u ∈ C
variable {b} (ω : b.ideal.Ω)
include r
theorem cell_ow (k x) : b.cell ω (b.own (.inl k, x)).1 (b.own (.inl k, x)).2 = ω (.inl k) x := congrArg (fun p => ω p.1 p.2) (b.own_pt _ x (r k))
omit r in
theorem At.add {C D z s} {S : Set Call} (a : At b C D) (h : ∀ u, u ∈ S ↔ zc u = z) : At b (C ∪ S) (insert ((ow b z).1, s) D) := ⟨fun u m => m.elim (fun m => (a.1 u m).imp fun _ => mem_insert_of_mem) fun e => ⟨s, (h u).1 e ▸ mem_insert_self ..⟩,
  (forall_mem_insert ..).2 ⟨⟨z, rfl, fun u e => .inr ((h u).2 e)⟩, fun e m => (a.2 e m).imp fun _ => .imp_right fun k u q => .inl (k u q)⟩⟩
theorem sim_ok : ∀ n (P : Pg α), (sim b r n P).run (b.ideal.ans ω) = (P.log (res ω) n).2 ∧ ((sim b r n P).calls (b.ideal.ans ω)).length ≤ n ∧
    ∀ C D, At b C D → At b (C ∪ (P.log (res ω) n).1) (b.ideal.log ω (sim b r n P) D)
  | n + 1, .ask u k => by
    have := sim_ok n (k (cmp (res ω ·) u))
    simp only [sim, OP.run, OP.calls, Ideal.log, Pg.log, Bun.src, show b.cell ω (ow b (zc u)).1 (ow b (zc u)).2 = _ from cell_ow r ω ..]
    exact ⟨this.1, Nat.succ_le_succ this.2.1, fun C D a => by have := this.2.2 _ _ (a.add (S := {u}) (s := b.cell ω (ow b (zc u)).1) fun _ => zc_one.eq_iff.symm); rwa [Set.union_assoc] at this⟩
  | n + 1, .inv m y k => by
    have := sim_ok n (k ((res ω m).symm y)); set x := (ω (.inl (eW m.1, eW m.2)))⁻¹ (eO y) with hx
    have e : (epsilon fun t => let o := b.own (.inl (eW m.1, eW m.2), t); o.1 = (b.own (.inl (eW m.1, eW m.2), x)).1 ∧ b.cell ω (b.own (.inl (eW m.1, eW m.2), x)).1 o.2 = eO y) = x := by
      have ⟨p, q⟩ := epsilon_spec (p := fun t => let o := b.own (.inl (eW m.1, eW m.2), t); o.1 = (b.own (.inl (eW m.1, eW m.2), x)).1 ∧ b.cell ω (b.own (.inl (eW m.1, eW m.2), x)).1 o.2 = eO y) ⟨x, rfl, by simp [cell_ow r, hx]⟩
      exact (Equiv.Perm.inv_eq_iff_eq.2 ((cell_ow r ω ..).symm.trans ((congrArg (b.cell ω · _) p).trans q)).symm).symm
    simp only [sim, OP.run, OP.calls, Ideal.log, Pg.log, Bun.src, ← hx, e]
    refine ⟨this.1, Nat.succ_le_succ this.2.1, fun C D a => ?_⟩
    refine (congrArg (At b · _) (Set.union_assoc ..)).mp (this.2.2 _ _ (a.add (z := ⟨x.lo, x.hi, eW m.1, eW m.2⟩) fun u => ⟨?_, fun q => ?_⟩))
    · rintro ⟨rfl, rfl⟩; rw [show x = ⟨(zc u).cv, (zc u).ct⟩ from Equiv.Perm.inv_eq_iff_eq.2 rfl]; rfl
    · obtain rfl : (u.p, u.q) = m := Prod.ext (eW.injective (congrArg In.m0 q)) (eW.injective (congrArg In.m1 q))
      exact ⟨rfl, eO.injective ((res_st ω u).trans (by rw [q]; exact Equiv.apply_symm_apply ..))⟩
  | 0, .ask .. | 0, .inv .. | 0, .done _ | _ + 1, .done _ => ⟨rfl, Nat.zero_le _, fun _ _ a => (Set.union_empty _).symm ▸ a⟩
omit r
/-- the ciphers of the model are ours and padding -/
noncomputable def eC : Ci ((D × D) ⊕ X) Out ≃ Ciph × Ci X Out := (Equiv.sumArrowEquivProdArrow ..).trans (.prodCongr (.arrowCongr (eW.prodCongr eW).symm eO.symm.permCongr) (.refl _))
noncomputable instance : Fintype W := .ofFinite W
theorem marg {B : Ciph × W → Prop} [DecidablePred B] {t : ℝ} (h : ∑ κ, (#{ω : b.ideal.Ω | B (res ω, κ)} : ℝ) ≤ t * Fintype.card W * Fintype.card b.ideal.Ω) : (Nat.card {x // B x} : ℝ) ≤ t * Nat.card (Ciph × W) := by
  have p : (0 : ℝ) < Nat.card (Ci X Out) := by exact_mod_cast Nat.card_pos
  have e : Nat.card {x // B x} * Nat.card (Ci X Out) = ∑ κ, #{ω : b.ideal.Ω | B (res ω, κ)} := by
    simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; rw [← Nat.card_sigma, ← Nat.card_prod]
    exact Nat.card_congr ⟨fun x => ⟨x.1.1.2, eC.symm (x.1.1.1, x.2), (congrArg (fun y : Ciph × _ => B (y.1, x.1.1.2)) (eC.apply_symm_apply (x.1.1.1, x.2))).mpr x.1.2⟩, fun y => (⟨((eC y.2.1).1, y.1), y.2.2⟩, (eC y.2.1).2), fun x => by simp, fun y => by simp⟩
  refine le_of_mul_le_mul_right ?_ p
  rw [← Nat.cast_mul, e, Nat.cast_sum]; refine h.trans_eq ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr eC]; simp only [Nat.card_prod, Nat.cast_mul]; ring
variable (b)
noncomputable def snd (Q : ℕ) (o : Option (List ByteArray × (W → Pg Unit))) (κ : W) := sim b r Q (o.elim (.done ()) (·.2 κ))
variable {b}
include r
theorem sees (P : Adv2) (Q κ) {o} (m : o ∈ (P.log (res ω) Q).2) : let A := sim b r Q P
    A.run (b.ideal.ans ω) = o ∧ At b ((P.log (res ω) Q).1 ∪ ((o.2 κ).log (res ω) Q).1) (b.ideal.log ω (snd b r Q o κ) (b.ideal.log ω A ∅)) :=
  ⟨(sim_ok r ω Q P).1.trans m, (sim_ok r ω Q _).2.2 _ _ (by simpa using (sim_ok r ω Q P).2.2 ∅ ∅ ⟨nofun, nofun⟩)⟩
theorem world1 (R0) (R : List ByteArray → W → _ → Prop) (u v : ℝ) (c : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) (r0 : ¬ R0 ∅) (s0 : b.ideal.Step R0 (2 ^ 131) u v) (s : ∀ fl κ, b.ideal.Step (R fl κ) (2 ^ 131) u v)
    (k : ∀ D fl, ¬ R0 D → ∃ S : Finset W, S.card ≤ c * D.card ∧ ∀ κ ∉ S, ¬ R fl κ D) : Le (fun fl κ E C => ∀ D, Sees b E C D → R fl κ D) (2 * u + c / 2 ^ 256) (2 * v) := fun P Q q => by
  have := b.ideal.two (R := fun o => R (o.elim [] (·.1))) hu hv r0 s0 (fun _ _ => s _ _) (fun _ _ => k _ _) (show Q + Q ≤ _ by omega) _ (snd b r Q) (fun ω => (sim_ok r ω Q P).2.1) fun _ _ ω => (sim_ok r ω Q _).2.1
  refine marg (b := b) ((sum_le_sum fun κ _ => Nat.cast_le.2 (card_le_card fun ω m => ?_)).trans (this.trans_eq ?_))
  · obtain ⟨o, m, h⟩ := (mem_filter.1 m).2; have ⟨e, a⟩ := sees r ω P Q κ m
    exact mem_filter.2 ⟨mem_univ _, by rw [e]; exact h _ ⟨ω, rfl, b.ideal.log_gr ω _ _ (b.ideal.log_gr ω _ _ nofun), a⟩⟩
  · rw [← Nat.card_eq_fintype_card (α := W), card_W]; push_cast; ring
/-- an event that is rare given each final log -/
theorem world2 {B : Ciph → Set Call → Prop} {v : ℝ} (h : ∀ (Q : ℕ) D, Q ≤ 2 ^ 120 → #D ≤ Q + Q → (#{ω ∈ b.ideal.con D | ∃ C, At b C D ∧ B (res ω) C} : ℝ) ≤ Q ^ 2 * v * #(b.ideal.con D)) : Le (fun _ _ => B) 0 v := fun P Q q => by
  refine marg (b := b) ((sum_le_card_nsmul _ _ (Q ^ 2 * v * Fintype.card b.ideal.Ω) fun κ _ => ?_).trans_eq (by simp only [card_univ, nsmul_eq_mul]; ring))
  let f := fun ω => b.ideal.log ω (snd b r Q ((sim b r Q P).run (b.ideal.ans ω)) κ) (b.ideal.log ω (sim b r Q P) ∅)
  have s : ∀ ω, ∀ x ∈ b.ideal.con (f ω), f x = f ω := fun ω x m => by
    have := b.ideal.same (sim b r Q P) ∅ (b.ideal.mem_con.2 fun e n => b.ideal.mem_con.1 m e (b.ideal.sub_log ω _ _ n))
    simp only [f, this.1, this.2]; exact (b.ideal.same _ _ m).2
  refine b.ideal.fib f (fun ω => b.ideal.mem_con.2 (b.ideal.log_gr ω _ _ (b.ideal.log_gr ω _ _ nofun))) s fun ω => le_trans (Nat.cast_le.2 (card_le_card fun x m => ?_)) (h Q _ q ?_)
  · obtain ⟨c, o, m, h⟩ := mem_filter.1 m; have ⟨e, a⟩ := sees r x P Q κ m
    exact mem_filter.2 ⟨c, _, by rw [← s ω x c]; simp only [f, e]; exact a, h⟩
  · exact (b.ideal.log_card ..).trans (add_le_add ((b.ideal.log_card ..).trans (by simpa using (sim_ok r ω Q P).2.1)) (sim_ok r ω Q _).2.1)
end ReadStatement
