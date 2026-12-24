import TowerBytes.NarrowSliceEnd
import TowerBytes.LeafFormatMenu
import TowerProofs.LeafPlacing
import TowerProofs.LeafStepHalfWeight
/-! Step K with PLACING: any menu of leaf formats with different cids is one event; classical weight 3/4, or 1/2 if no two caps are consecutive; quantum n = T / 2^256. -/
set_option maxRecDepth 20000
open Finset Classical Function
theorem TowerProofs.Ideal.capW {Qy Ent : Type} {I : TowerProofs.Ideal Qy Ent} {R D0 Q} {r u w : ℝ} (a : 1 ≤ r) (b : 0 ≤ u) (d : 1 / 2 ≤ w) (h : D0.card + Q ≤ 2 ^ 130 → I.Rare R D0 Q (r ^ 2 * (u + w * (D0.card + Q) ^ 2 / 2 ^ 256))) : I.Rare R D0 Q (r ^ 2 * (u + w * (D0.card + Q) ^ 2 / 2 ^ 256)) := by
  refine (le_total _ _).elim h fun c => .one (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (le_add_of_nonneg_of_le b ?_))
  have : (2 ^ 130 : ℝ) ≤ D0.card + Q := by exact_mod_cast c
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul d (pow_le_pow_left₀ (by positivity) this 2) (by positivity) (by linarith)) (by positivity)); norm_num
namespace TowerProofs.SliceQuantum
section
open FamilyFormats Leaf
variable (κ : FamilyFormats.Par) (hK : κ.J + 1 ≤ 2 ^ 16) (S : FamilyFormats.St → Prop) {β : Type} (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β)
theorem liftS_ok (ω : (wS κ hK S).Ω) : ((liftK κ A).calls ((wS κ hK S).ans ω)).length = (A.calls (pair (ω none))).length ∧ ∀ D g, seen A (ω none) g → prim κ (· ∈ (wS κ hK S).log ω (liftK κ A) D) g := by
  induction A with
  | ret => exact ⟨rfl, nofun⟩
  | ask q k ih =>
    have s : Shows κ ((wS κ hK S).ans ω q) (pair (ω none) q) ∧ (q = .inl (pair (ω none) q).1 ∨ q = .inr (pair (ω none) q).2) := by
      cases q; exacts [⟨⟨rfl, cell_own κ hK ω _⟩, .inl rfl⟩, ⟨⟨rfl, (cell_own _ hK ω _).trans (Equiv.apply_symm_apply ..)⟩, .inr rfl⟩]
    have e : (epsilon fun g => Shows κ ((wS κ hK S).ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) = pair (ω none) q := by
      have := epsilon_spec (p := fun g => Shows κ ((wS κ hK S).ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) ⟨_, s⟩
      generalize epsilon (α := FamilyFormats.St × FamilyFormats.St) _ = g at this
      have y : g.2 = ω none g.1 := primS (hJ := hK) (S := S) (B := (· = (wS κ hK S).ans ω q)) (by rintro _ rfl; rfl) ⟨_, rfl, this.1⟩
      obtain rfl | rfl := this.2; exacts [Prod.ext rfl y, Prod.ext ((Equiv.eq_symm_apply _).2 y.symm) rfl]
    refine ⟨by simp only [liftK, OP.calls, e, List.length_cons, (ih _).1], fun D g ⟨c, m, x⟩ => ?_⟩
    obtain rfl | m := List.mem_cons.1 m
    · exact ⟨_, (wS κ hK S).calls_log ω (liftK κ (.ask q k)) D _ (.head _), x ▸ s.1⟩
    · simp only [liftK, Ideal.log, e]; exact (ih _).2 _ g ⟨c, m, x⟩
theorem plainS {i : Fintype (Unit → Pm)} {R : Finset (FamilyFormats.St × FamilyFormats.Cell κ) → Prop} {Q b} (h : (wS κ hK S).Rare (¬ R ·) ∅ Q b) (a : ∀ P, (A.calls (pair P)).length ≤ Q) :
    PrU (fun P : Unit → Pm => ¬ ∃ ω : (wS κ hK S).Ω, ω none = P () ∧ let D := (wS κ hK S).log ω (liftK κ A) ∅; (∀ g, seen A (P ()) g → prim κ (· ∈ D) g) ∧ R D) ≤ b := by
  have u := perm_unif κ hK
  have k := h _ (liftK κ A) fun ω => (liftS_ok κ hK S A ω).1.trans_le (a _)
  rw [Ideal.PrC_empty] at k
  have : Nonempty (wS κ hK S).Ω := ⟨fun _ => 1⟩
  exact (PrU_le (wS κ hK S) (π := fun ω _ => ω none) (by convert u) _).trans ((Ideal.Pr_mono _ fun ω n => Ideal.ever_end _ ω _ _ fun r => n ⟨ω, rfl, (liftS_ok κ hK S A ω).2 _, r⟩).trans k)
end
namespace Lf
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
open HashProofs.CompressedOracleModel TowerField Rows TowerProofs.BlakeCipher FamilyFormats
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {ι : Type} {l : ι → Lf} (h : ∀ j, (l j).Ok) (ne : Injective fun j => (l j).cid) {x T : ℕ} (u : ∀ j, x ≤ 4 + (l j).nl.mx) (v : x ≤ 12)
def Bm (x : ℕ) (j : ι) : Log FamilyFormats.St (FamilyFormats.Cell κ0) → FamilyFormats.St × FamilyFormats.Cell κ0 → Prop := (l j).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (l j).tree) fun _ => Φ8 (h j)
theorem hb (j B e) (b : Bm h x j B e) : ∃ L, FamilyFormats.Tx κ0 B (l j).cid L e.1 := have ⟨_, _, _, ⟨L, t, _⟩, _⟩ := b; ⟨L, Tx.alt (π := κ0) (C := {(l j).cid}) (h := (l j).hd) t⟩
theorem hB (j B z) : (#{y | Bm h x j B (z, y)} : ℝ) ≤ 1 / 2 ^ (128 + x) * Fintype.card (FamilyFormats.Cell κ0) := by unfold Bm; convert (l j).N.fmt.bad_density (ε := 1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (l j).tree) (fun _ => Φ8 (h j)) (by positivity) B z
theorem h0 : κ0.J + 1 ≤ 2 ^ 16 := show 63 + 1 ≤ _ by norm_num
include ne u
theorem rec_know {F D} (b : ¬ RM κ0 (fun j => (l j).cid) (fun j => (l j).hd) (Bm h x) (dbF ∅ (¬ SqK κ0 ·) (fill (FamilyFormats.sq κ0) F) D)) (j) : KnowU (h j) (record (FamilyFormats.sq κ0) (SqK κ0) F ∅ D) := by
  have w : ∀ {z}, SqK κ0 z → ¬ FamilyFormats.Wf κ0 z := fun k w => by have := w.1.2; rw [k] at this; omega
  replace b := mt (rec_strip fitEmpty (evtM ne (hb h)) (fun _ _ _ k => LM_none (w k)) fun _ _ ⟨_, _, b⟩ k => have ⟨_, t⟩ := hb h _ _ _ b; w k t.step.1) b
  exact knowU _ fun f a e => (e.acc (π := (l j).κ) Lf.hK (law_k (κ := κ0) fitEmpty)).imp fun _ k => ⟨k, (l j).N.fmt.readout (ver := fun _ => FamilyFormats.up (l j).tree) (fun _ _ => id) (fun y => b (rb_rm (j := j) y)) (FamilyFormats.up_safe (safeY (h j) (u j)).2) k⟩
include v
/-- MENU, classical: S holds the last step of each cap -/
theorem menuC {S} {C : Type} [Fintype C] [Nonempty C] {col : FamilyFormats.St → C} (a : ∀ z, S z → IsStep κ0 z) (b : ∀ j z, IsStep κ0 z → jj κ0 z = (l j).ncap - 1 → S z) (c : ∀ y z, S y → S z → col y = col z → jj κ0 z + 1 ≠ jj κ0 y)
    (D0) (Q : ℕ) (ω0) (g : ω0 ∈ (wS κ0 h0 S).con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf κ0 e.1) : (wS κ0 h0 S).Rare (fun D => ¬ ∀ j, KnowU (h j) D) D0 Q (ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + (1 - 1 / (2 * Fintype.card C)) * (#D0 + Q) ^ 2 / 2 ^ 256)) := by
  have k : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  refine Ideal.capW rho1 (by positivity) (by linarith [one_div_le_one_div_of_le two_pos (show (2 : ℝ) ≤ 2 * Fintype.card C by linarith)]) fun q => Ideal.rare _ (fun _ => id) fun A n => (Ideal.PrC_mono _ fun ω m => not_imp_comm.1 fun r j => ?_).trans
    ((fineM (hd := fun j => (l j).hd) ne (hb h) (hB h) h0 rfl (epsX (show 128 + x ≤ _ by omega)) S a col c A g o q n).trans_eq (by ring))
  exact knowU _ fun f a e => (e.accS (π := (l j).κ) (hJ := h0) (b j) (Ideal.log_gr (wS κ0 h0 S) ω _ _ ((Ideal.mem_con _).1 m)) [] [] (loc (h j)) rfl (by rintro _ ⟨⟩; exact ⟨fun z s j d => .start s j d, fun _ _ => rfl⟩)).imp fun _ k =>
    ⟨k, (l j).N.fmt.readout (ver := fun _ => FamilyFormats.up (l j).tree) (fun _ _ => id) (fun y => r (rb_rm (j := j) y)) (FamilyFormats.up_safe (safeY (h j) (u j)).2) k⟩
/-- MENU, quantum -/
theorem menuQ : (pr fun F => ¬ QB T (fun D => let D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) := record (FamilyFormats.sq κ0) (SqK κ0) F ∅ D; ¬ ∀ j, KnowU (h j) D) ((1 + 1 / 2 ^ 10) * (1 / 2 ^ (128 + x))) (T / 2 ^ 256)) ≤ 1 / 2 ^ 257 := by
  have E := evtM (hd := fun j => (l j).hd) ne (hb (x := x) h)
  refine qb_cap (room (n := 0) v le_rfl (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (Nw := NM κ0 _ _ (Bm h x)) (δ := 1 / 2 ^ 10) E (FamilyFormats.wt _) (by positivity) (by positivity) (by norm_num) (by positivity) ksq_shape (densM ne (hb h) (hB h) (by positivity)) (fun _ _ _ _ => rfl) (FamilyFormats.cardK _) (room (d := 10) v le_rfl (by dsimp only; omega)).1 (SqK κ0))
  rw [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_one_div (T : ℝ)] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b j => ?_
  · unfold dbF; simp [db, RM]
  exact rec_know h ne u b j
omit h ne u v
def QK1 (T : ℕ) (E : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QB T (fun D => E (record (FamilyFormats.sq κ0) (SqK κ0) F ∅ D)) ((1 + 1 / 2 ^ 10) * e) (T / 2 ^ 256)) ≤ 1 / 2 ^ 257
theorem QK1.imp {e E P} (k : QK1 T P e) (g : ∀ D, E D → P D) : QK1 T E e := (pr_mono fun _ => mt fun u => u.imp fun _ => g _).trans k
end Lf
end TowerProofs.SliceQuantum
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
open SliceQuantum.Lf (κ0)
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
/-- the lanes of the images in U -/
noncomputable abbrev lfU (U : (famA τ ρ adv).ι → Prop) (j : Subtype U × _root_.Fin 2) : Lf := ((famA τ ρ adv).t j.1).lf j.2
/-- S holds the steps that read seeds; steps of S with one colour are not consecutive -/
def ShownU (U : (famA τ ρ adv).ι → Prop) (S : FamilyFormats.St → Prop) {C : Type} (col : FamilyFormats.St → C) : Prop :=
  (∀ z, S z → FamilyFormats.IsStep κ0 z) ∧ (∀ j z, FamilyFormats.IsStep κ0 z → FamilyFormats.jj κ0 z = (lfU U j).ncap - 1 → S z) ∧ ∀ y z, S y → S z → col y = col z → FamilyFormats.jj κ0 z + 1 ≠ FamilyFormats.jj κ0 y
attribute [local irreducible] opn gs tLanes pinF mK DownKU in
/-- End: step K as one event for any set U of admissible images of margin x whose lanes have different cids -/
theorem FinM (U : (famA τ ρ adv).ι → Prop) (ne : Injective fun j => (lfU U j).cid) {x} (u : ∀ i, U i → x ≤ mK (opn i.1)) (v : x ≤ 12) : let E := fun D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) => ¬ ∀ i, U i → DownKU i D
    (∀ {S} {C : Type} [Fintype C] [Nonempty C] {col : FamilyFormats.St → C}, ShownU U S col → ∀ D0 (Q : ℕ), ∀ ω ∈ (FamilyFormats.wS κ0 Lf.h0 S).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf κ0 e.1) →
      (FamilyFormats.wS κ0 Lf.h0 S).Rare E D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + (1 - 1 / (2 * Fintype.card C)) * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧ ∀ T, Lf.QK1 T E (1 / 2 ^ (128 + x)) := by
  have h : ∀ j, (lfU U j).Ok := fun j => ((hkA j.1.1).2 j.2 (j.2.2.trans_eq (nl2 _).symm)).1
  have u : ∀ j, x ≤ 4 + (lfU U j).nl.mx := fun j => (u _ j.1.2).trans (mK_le _ j.2.2)
  have k : ∀ D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0), (∀ j, Lf.KnowU (h j) D) → ∀ i, U i → DownKU i D := fun D k i a => downKU i fun j b => k (⟨i, a⟩, ⟨j, b.trans_eq (nl2 _)⟩)
  exact ⟨fun p D0 Q ω a b => (Lf.menuC h ne u v p.1 p.2.1 p.2.2 D0 Q ω a b).imp fun D => mt (k D), fun T => Lf.QK1.imp (P := fun D => ¬ ∀ j, Lf.KnowU (h j) D) (Lf.menuQ h ne u v) fun D => mt (k D)⟩
theorem shownU_all (U : (famA τ ρ adv).ι → Prop) : ShownU U (FamilyFormats.IsStep κ0) fun z => _root_.Fin.ofNat 2 (FamilyFormats.jj κ0 z) := ⟨fun _ => id, fun _ _ a _ => a, fun y z _ _ c => by have c : FamilyFormats.jj κ0 y % 2 = FamilyFormats.jj κ0 z % 2 := congrArg Fin.val c; omega⟩
theorem shownU_cap {U : (famA τ ρ adv).ι → Prop} (n : ∀ j k, (lfU U j).ncap - 1 + 1 ≠ (lfU U k).ncap - 1) : ShownU U (fun z => FamilyFormats.IsStep κ0 z ∧ ∃ j, FamilyFormats.jj κ0 z = (lfU U j).ncap - 1) fun _ => () :=
  ⟨fun _ a => a.1, fun j _ a b => ⟨a, j, b⟩, fun _ _ ⟨_, k, a⟩ ⟨_, j, b⟩ _ => a ▸ b ▸ n j k⟩
variable (i : (famA τ ρ adv).ι)
abbrev Shown (S : FamilyFormats.St → Prop) {C : Type} (col : FamilyFormats.St → C) := ShownU (· = i) S col
attribute [local irreducible] opn gs tLanes pinF DownKU cids mL in
/-- one image -/
theorem FinGradedP (c : cids (opn i.1) = true) : (∀ {S} {C : Type} [Fintype C] [Nonempty C] {col : FamilyFormats.St → C}, Shown i S col → ∀ D0 (Q : ℕ), ∀ ω ∈ (FamilyFormats.wS κ0 Lf.h0 S).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf κ0 e.1) →
      (FamilyFormats.wS κ0 Lf.h0 S).Rare (¬ DownKU i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (opn i.1))) + (1 - 1 / (2 * Fintype.card C)) * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧ ∀ T, Lf.QK1 T (¬ DownKU i ·) (1 / 2 ^ (128 + mK (opn i.1))) := by
  have n := cids_ne (a := (adv i.1).1) (f := pinF (opn i.1) (adv i.1).2) c
  simpa only [forall_eq] using FinM (· = i) (by rintro ⟨⟨_, rfl⟩, _ | _ | _, _⟩ ⟨⟨_, rfl⟩, _ | _ | _, _⟩ e <;> first | rfl | omega | exact (n e).elim | exact (n e.symm).elim) (x := mK (opn i.1)) (by rintro _ rfl; rfl) ((min_le_left ..).trans (by unfold mL; omega))
namespace EndTheorem.LeafPlacing
variable {Ω : Type} [Fintype Ω] (ptr : ReferenceVerifier.Tm → ℕ) (pa : Array Q → ℕ) (S : FamilyFormats.St → Prop)
noncomputable abbrev wK := FamilyFormats.wS ((famA τ ρ adv).t i).κ2 ((famA τ ρ adv).t i).hK S
variable (X : TShort.LgShort → Ob → TLanes.Lv × List (List Dg × ByteArray)) (Y : ((famA τ ρ adv).t i).toBt.Lg → List (List Dg × ByteArray) → TLanes.Lv)
section
variable (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i S).Ω) (A : P3 Rows.In (Rows.In × GSeal.Cell) Qc (Rows.In × BlakeCipher.Cell ((famA τ ρ adv).t i).π) (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell ((famA τ ρ adv).t i).κ2) Blk)
noncomputable def out : Blk := (A.p1 ((wH i).ans h) ((wK i S).ans k)).run (GSeal.ideal.ans g)
noncomputable def aG := (A.p1 ((wH i).ans h) ((wK i S).ans k)).bind (vG i ptr pa)
noncomputable def aH := (A.p2 (GSeal.ideal.ans g) ((wK i S).ans k) ∅).bind fun z => vH i X z.1 (GSeal.ideal.log g (vG i ptr pa z.1) z.2)
noncomputable def aK := (A.p3 (GSeal.ideal.ans g) ((wH i).ans h) ∅ ∅).bind fun z => let u := GSeal.ideal.log g (vG i ptr pa z.1.1) z.1.2; vK i X Y z.1.1 u ((wH i).log h (vH i X z.1.1 u) z.2)
/-- the block passes under the real hashes, and a listed word has no witness decoded from the calls of Keccak-f -/
def Wins : Prop := let x := out i S g h k A; let e := fun y : SliceQuantum.Ty => ∃ w, DecK (hkA i) ((wK i S).log k (aK i ptr pa X Y g h A) ∅) y.1 w ∧ Cel (opn i.1) y.1 y.2 w
  ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true ∧ ¬ ((∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o)
end
variable {i S X Y}
attribute [local irreducible] opn gs tLanes pinF chkAt in
/-- q calls of A; blocks of at most N objects and lists of N words, c calls a check under G; w bounds the op lists and calls of the leaf programs -/
theorem calls {ptr pa g h k A q N c w} (s : Small i X Y) (a : P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) A q)
    (b : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) : (aG i ptr pa S h k A).Dp Any (N * c + q) ∧ (aH i ptr pa S X g k A).Dp Any (N * N * (opn i.1).R.op.size + q) ∧
    (aK i ptr pa X Y g h A).Dp Any ((N + N * ((N + N * (opn i.1).nb) * w)) * w + q) := by
  refine ⟨(a.to (f := GSeal.ideal.ans g)).1.bind fun x u => (OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (u.2.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using u.2.1)),
    ((a.to (g := (wH i).ans h)).2.1 _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_flatMap.2 fun e _ => List.forall_mem_map.2 fun v _ => ?_)).le (Nat.mul_le_mul_right _ (fm_len u.2.1 fun e m => by simpa using (s.1 _ e).2.trans (u.2.2 e m).1)),
    ((a.to (h := (wK i S).ans k)).2.2 _ _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y _ => dK ?_,
      List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => (OP.Dp.ask fun _ => .ret trivial).le (b 0).1⟩))).le (Nat.mul_le_mul_right _ ?_)⟩
  · rw [cli, GSeal.ImagePinning.gd]; split; swap; exact .ret trivial
    refine dH ?_; rw [nodeCheck]; split; exacts [run_dp _ _ _ _, .ret trivial]
  · rw [leaf, KeccakPrograms.ByteWires.check]; split; exacts [.ret trivial, (ph1_dp _ _ _).le (b _).1.le]
  · rw [List.length_map, List.length_append, List.length_map]
    exact Nat.add_le_add u.1 (fm_len u.2.1 fun e m => fm_len (by have := s.1 (GSeal.ideal.log g (vG i ptr pa x.1.1) x.1.2) e; have l := (u.2.2 e m).1; rw [List.length_append]; exact Nat.add_le_add (this.1.trans l) ((s.2 _ _).trans (Nat.mul_le_mul_right _ (this.2.trans l)))) fun y _ => by simpa using (b _).2)
variable {ptr pa} {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i S).Ω} (f : Finds i X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f)
include f eg eh ek
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt GotA Im.cli Im.leaf in
theorem core_join {x u0 v0 w0 u v w} (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ev : (wH i).log h (vH i X x u) v0 = v) (ew : (wK i S).log k (vK i X Y x u v) w0 = w) (r : ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true)
    (z : DownI i u ∧ (opn i.1).DownC _ v ∧ DownKA i w) : let e := fun y : SliceQuantum.Ty => ∃ a, DecK (hkA i) w y.1 a ∧ Cel (opn i.1) y.1 y.2 a; (∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ch : ∀ e ∈ x.2, ∀ a ∈ (X u e).2, ∀ c ∈ ((opn i.1).cli a.1 a.2).calls Rows.E, prim _ (· ∈ v) c := fun e m a l c n => by
    subst ev; obtain ⟨v, s⟩ : ∃ v, (wH i).log h (BlakeCipher.up _ (fw ((opn i.1).cli a.1 a.2))) v ⊆ (wH i).log h (vH i X x u) v0 := (wH i).log_seq h _ v0 _ (List.mem_flatMap.2 ⟨e, m, List.mem_map_of_mem l⟩)
    rw [← eh, ← fw_calls] at n; obtain ⟨d, o, rfl⟩ := List.mem_map.1 n
    exact ((BlakeCipher.up_ok _ _ h _).2 v d o).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i S).log k (vK i X Y x u v) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i S).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftS_ok _ _ S p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ev ew
  refine ⟨((FinA.2.2.2 i).2.2 ptr pa _ _ r).1 _ (fun b m c n => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n)) z.2.2, fun o s => ?_⟩
  have a := And.right <| f.1 _ _ (z.1 ptr pa o ((chkAt_eq i.2.el.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 o s)) ▸ OP.runs_of_calls _ _ (cg o s)))
  have b := And.right <| f.2 _ _ ((z.2.1 (X u o).2).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  obtain ⟨W, -, c, d⟩ := z.2.2 [] ((X u o).1 ++ Y v (X u o).2)
  refine a.mono fun y q => (d y (.inr ?_)).imp fun _ q => ⟨c _ q.1, q.2⟩
  obtain ⟨l, ln, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := b y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (ch o s a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun j n => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, s, List.mem_flatMap.2 ⟨_, p, List.mem_map_of_mem (List.mem_range.2 n)⟩⟩)) _ ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (r.2 j n).symm)⟩⟩
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre vG vH vK DownI DownKA DownC Im.claim Im.block in
theorem winsSeal (A) (w : Wins i ptr pa S X Y g h k A) : ¬ DownI i (GSeal.ideal.log g (aG i ptr pa S h k A) ∅) ∨ ¬ (opn i.1).DownC _ ((wH i).log h (aH i ptr pa S X g k A) ∅) ∨ ¬ DownKA i ((wK i S).log k (aK i ptr pa X Y g h A) ∅) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ := P3.logs GSeal.ideal (wH i) (wK i S) g h k A (vG i ptr pa) (vH i X) (vK i X Y)
  exact w.2 (core_join f eg eh ek a b c w.1 z)
attribute [local irreducible] opn gs tLanes pinF Wins DownI DownKU DownU DownKA DownC aG aH aK chkAt mG mH mK cids in
/-- FinYGradedN in the world wS: weight 3/4 (every seed step shown) or 1/2 (shown_cap) at K. n = all calls of A and of the validators; each level is charged a budget of n or more, never a part of n -/
theorem FinYGradedP {C : Type} [Fintype C] [Nonempty C] {col : FamilyFormats.St → C} (p : Shown i S col) (u : cids (opn i.1) = true) (s : Small i X Y) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) :
    let I := opn i.1; let n := q + (N * c + N * N * I.R.op.size + (N + N * ((N + N * I.nb) * w)) * w); ∀ nG nH nK : ℕ, n ≤ nG → nG ≤ nH → nH ≤ nK →
    (∀ o, (aG i ptr pa S h k (A o)).Dp Any n ∧ (aH i ptr pa S X g k (A o)).Dp Any n ∧ (aK i ptr pa X Y g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownM τ ρ adv (mG I) ·) (fun o => GSeal.ideal.log g (aG i ptr pa S h k (A o)) ∅) nG → IH (wH i) (¬ I.DownU _ ·) (fun o => (wH i).log h (aH i ptr pa S X g k (A o)) ∅) nH →
      IH (wK i S) (¬ DownKU i ·) (fun o => (wK i S).log k (aK i ptr pa X Y g h (A o)) ∅) nK → (pr fun o => Wins i ptr pa S X Y g h k (A o)) ≤
      nG * (1 / 2 ^ (128 + mG I)) + nG ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (nH * (1 / 2 ^ (128 + mH I) + 1 / 2 ^ 215) + 5 / 6 * nH ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (nK * (1 / 2 ^ (128 + mK I)) + (1 - 1 / (2 * Fintype.card C)) * nK ^ 2 / 2 ^ 256))) := by
  intro I n nG nH nK _ _ _
  refine ⟨fun o => ?_, fun a b c => ?_⟩
  · have := calls (ptr := ptr) (pa := pa) (g := g) (h := h) (k := k) s (d o) e
    exact ⟨this.1.le (by dsimp only [n, I]; omega), this.2.1.le (by dsimp only [n, I]; omega), this.2.2.le (by dsimp only [n, I]; omega)⟩
  have F := FinGraded (τ := τ) (ρ := ρ) (adv := adv)
  have hb := ((FinGradedN i u).1 ∅ nH (fun _ m => (Finset.notMem_empty _ m).elim) fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim).1
  have hc := (FinGradedP i u).1 p ∅ nK k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c v => (winsSeal f eg eh ek (A c) v).imp (mt fun z => z i le_rfl) (.imp (mt fun z => z.wide.1) (mt fun z => z.wide))).trans (add_le_add (a.le (F.2.1 _ nG)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
end EndTheorem.LeafPlacing
#print axioms FinM
#print axioms FinGradedP
#print axioms EndTheorem.LeafPlacing.FinYGradedP
end TowerProofs.ByteImages.FTwoLanes
