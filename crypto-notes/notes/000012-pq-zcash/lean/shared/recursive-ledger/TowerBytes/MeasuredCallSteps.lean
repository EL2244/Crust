import TowerBytes.NarrowSliceEnd
import TowerProofs.IndexedChildQuantum
import TowerProofs.MeasuredCallsBound
/-! The steps against programs of q quantum queries and c measured calls to a random FUNCTION (QH, amp). Each step has its own full q and c. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {q c d x : ℕ}
theorem cO {Y : Type} [Fintype Y] (f : Out → Y) (i : Injective f) : 2 ^ 259 ≤ Fintype.card Y := ((Nat.pow_le_pow_right two_pos (by omega)).trans BlakeCipher.card_O.ge).trans (Fintype.card_le_of_injective f i)
theorem FamilyFormats.cC {π : FamilyFormats.Par} : 2 ^ 259 ≤ Fintype.card (FamilyFormats.Bn π × FamilyFormats.Bn π) := ((Nat.pow_le_pow_right two_pos (by omega)).trans FamilyFormats.card_S.ge).trans (by convert Fintype.card_le_of_injective (fun y : FamilyFormats.St => ((fun _ => y, fun _ => y) : FamilyFormats.Bn π × FamilyFormats.Bn π)) fun _ _ u => congrFun (Prod.mk.inj u).1 0)
theorem FamilyFormats.hyb2 {π C h Bad Bad' T ok f} (hf : ∀ x y, (FamilyFormats.sig π).dg (x, f x y) = (FamilyFormats.sig π).dg (x, y)) : ∃ B, Hyb (fun D => FamilyFormats.R2 π C h Bad Bad' (dbF ∅ ok f D)) B T (((0 : ℕ) + (2 : ℕ) * T) * (1 / 2 ^ 256)) :=
  ⟨_, hyb_of (FamilyFormats.evtAlt π C h Bad Bad') (FamilyFormats.wt π) hf (fun _ e m b => Or.imp (fun b => .inr ⟨e, m, b⟩) (fun b => .inr ⟨e, m, b⟩) b) (fun _ _ b => b.2) fun _ _ g _ m => by
    rw [Sig.reach_insert (fun l => g (mem_union_left _ l)) m, Sig.reach_insert (σ := FamilyFormats.sig (π.alt C h)) (fun l => g (mem_union_right _ l)) m]⟩
theorem d2 : (1 / 2 ^ d : ℝ) ≤ 2 := (SliceQuantum.epsX d.zero_le).trans (by norm_num)
theorem roomBound {n a T : ℕ} {ε : ℝ} (e : 1 / 2 ^ (128 + x) ≤ ε) (h : n ≤ 2 ^ a * (T + 1)) (u : (T + 1) * 2 ^ (a + 2 * d + x) ≤ 2 ^ 126) : (n : ℝ) ≤ (1 / 2 ^ d) ^ 2 * (ε / (1 / 2 ^ 256)) / 4 := by
  have h : (n : ℝ) * ((2 ^ d) ^ 2 * 2 ^ x) ≤ 2 ^ 126 := by rw [← pow_mul, ← pow_add]; exact_mod_cast (Nat.mul_le_mul_right _ h).trans (le_trans (le_of_eq (by ring)) u)
  refine ((le_div_iff₀ (by positivity)).2 h).trans (le_trans (le_of_eq ?_) (show (1 / 2 ^ d) ^ 2 * (1 / 2 ^ (128 + x) / (1 / 2 ^ 256)) / 4 ≤ _ by gcongr)); rw [pow_add]; field_simp; norm_num
theorem GSeal.AllImagesLog.FM.knowC {M : GSeal.AllImagesLog.FM} {α} {p : M.X → IOP _ _ _ α} {Φ} {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) : QH q c (fun D => ¬ M.Know p Φ (db ∅ D)) (amp q c ε ((q + c) / 2 ^ 256)) := by
  refine QH.imp (rb_qh GSeal.AllImagesLog.wt e0 (fun B x => M.fmt.bad_density (M.ver p) (fun x T a => Φ x ((M.N x.1).ins x.2 T) a) e0 B x) (cO (fun y => (y, fun _ => y)) fun _ _ u => (Prod.mk.inj u).1)) fun D c => by_contra fun n => c fun x a ⟨r, y0, d, y, a1, a2, a3, a4, e⟩ => ?_
  obtain ⟨rest, suf, k⟩ := exacc (fun _ _ _ => db_fun) e [] [] ⟨fun z s e f => .start (a1.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, M.fi0])) a2) (a3.mono fun z y k => ent z y (.inl k))
    (ent _ _ (.inr (by simp [jj, sd, (M.N _).sid0])) a4) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send k, M.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) (.send k)⟩
theorem ChildLayoutSteps.knowHC {N : ChildLayoutSteps.HF} {α} {p : IOP (List K) ChildLayoutSteps.Cell (List K) α} {Φ} {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 0 ≤ ε) : QH q c (fun D => ¬ N.Know p Φ (db ∅ D)) (amp q c ε ((q + c) / 2 ^ 256)) :=
  QH.imp (rb_qh N.wt e0 (fun B x => N.fmt.bad_density (fun _ => norm p default) (fun _ => Φ) e0 B x) (cO (fun y _ => y) fun _ _ u => congrFun u 0))
    fun D c => by_contra fun n => c fun a t => (t.acc (fun _ _ _ => db_fun) [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (norm_safe _ s) k⟩
namespace SliceQuantum
def QGC (q c : ℕ) (E : TShort.LgShort → Prop) (e : ℝ) : Prop := QH q c (fun D => E (db ∅ D)) (amp q c e ((q + c) / 2 ^ 256))
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel in
theorem Fam.stepGC (F : Fam) (S : F.ι → Prop) (l : ∀ i, S i → ∀ j, Law (F.t i).toTL ((F.t i).gd j) (F.s i j) x) : QGC q c (¬ F.KnowS S ·) (1 / 2 ^ (128 + x)) := by
  let Φ := fun (x : F.M.X) T (a : Σ x : F.M.X, List TowerField.K × (F.s x.1 x.2.i).O) => S x.1 ∧ ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)
  have a : ∀ y, (F.p y).Safe (1 / 2 ^ (128 + x)) (Φ y) [] := fun y => (IOP.safe_bind _ _ _).mpr <| by
    by_cases c : S y.1 ∧ ((F.t y.1).gd y.2.i).adm y.2.n y.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((l y.1 c.1 y.2.i).safe _ _ c.2)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  have b : ∀ D, F.M.Know F.p Φ D → F.KnowS S D := fun D k i s R c u r => by
    obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := ((F.ok i).2 x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f ⟨s, a⟩ _ rfl rfl⟩
  exact (FM.knowC a (by positivity)).imp fun D => mt (b _)
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
/-- as QHB, QKB; 2^-d = the slack of the table F -/
def QHC (t : TL) (d q c : ℕ) (E : t.toBt.Lg → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QH q c (fun D => E (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D)) (amp q c ((1 + 1 / 2 ^ d) * (e + 1 / 2 ^ 215)) ((2 + 3 * (q + c)) / 2 ^ 256))) ≤ 1 / 2 ^ 257
def QKC (t : TL) (d q c : ℕ) (E : t.LgK → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QH q c (fun D => E (record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅ D)) (amp q c ((1 + 1 / 2 ^ d) * e) (2 * (q + c) / 2 ^ 256))) ≤ 1 / 2 ^ 257
variable {t : TL} (h : t.Ok)
include h
theorem stepHC (n : t.n = 0) (l : ∀ y, t.bat y → x ≤ (t.vk y).f.X) (u : (q + c + 1) * 2 ^ (33 + 2 * d + x) ≤ 2 ^ 126) : t.QHC d q c (¬ t.KnowH ·) (1 / 2 ^ (128 + x)) := by
  have m : t.π.J + 1 = 2 ^ 22 := show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 = _ by rw [n]; rfl
  have e : (1 / 2 ^ (128 + x) : ℝ) ≤ 1 / 2 ^ (128 + x) + 1 / 2 ^ 215 := le_add_of_nonneg_right (by positivity)
  refine le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := q + c) (δ := 1 / 2 ^ d) (Nw := fun B n => t.NN.Bad1 t.p t.ΦH (1 / 2 ^ (128 + x)) ((sig t.π).Reach B ((sig t.π).W n.1)) n) (Evt.rb (BlakeCipher.wt t.π) _) (BlakeCipher.wt t.π) (by positivity) (by positivity) d2 (by positivity) sq_shape
      (fun B x => NF.bad1_dens (by positivity) (cc0 h) ((sig t.π).Reach B ((sig t.π).W x)) x) (fun _ _ _ _ => rfl) (cardH _) (roomBound (a := 33) e (by rw [m]; omega) u) (SqB t.π))
  obtain ⟨_, y⟩ := rb_hyb (T := q + c) (ok := (¬ SqB t.π ·)) (f := fill (BlakeCipher.sq t.π) F) (BlakeCipher.wt t.π) fun _ _ => rfl
  have := fun z => mass_bound_calls z (by positivity) k y (big (cO (fun y => (fun _ => y, fun _ => y)) fun _ _ u => congrFun (Prod.mk.inj u).1 0) (by omega))
  rw [mul_one_div, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_add] at this
  refine (this ?_).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db] using Sig.not_rb_empty
  replace b := mt (rec_strip fitEmpty (Evt.rb (BlakeCipher.wt t.π) _) (fun _ _ _ k => L1_none t.π (by rw [k]; rfl)) fun _ _ b k => NF.bad1_cl _ _ b (by rw [k]; rfl)) b
  exact knowH_of h (fun ⟨_, _⟩ m ⟨_, _⟩ m' u => by cases u; cases rec_fun m m'; rfl) (fun c => b (.inl c)) (fun e m x => b (.inr ⟨e, m, .inr x⟩)) (NF.know (safeH h l) (law_b fitEmpty) b)
theorem stepKC (n : t.nL = 2) (ne : (t.lf 0).cid ≠ (t.lf 1).cid) (l : ∀ j < 2, x ≤ 4 + (t.lf j).nl.mx) (u : (q + c + 1) * 2 ^ (18 + 2 * d + x) ≤ 2 ^ 126) : t.QKC d q c (fun D => ¬ ∀ j u, Lf.KnowU (h.2 j u).1 D) (1 / 2 ^ (128 + x)) := by
  have h0 := (h.2 0 (by omega)).1; have h1 := (h.2 1 (by omega)).1
  have E := FamilyFormats.evtAlt (t.lf 0).κ {(t.lf 1).cid} (t.lf 1).hd ((t.lf 0).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (t.lf 0).tree) fun _ => Lf.Φ8 h0) ((t.lf 1).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (t.lf 1).tree) fun _ => Lf.Φ8 h1)
  have w : ∀ {l : Lf} {z}, SqK l.κ z → ¬ FamilyFormats.Wf l.κ z := fun k w => by have := w.1.2; rw [k] at this; omega
  refine le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := q + c) (δ := 1 / 2 ^ d) E (FamilyFormats.wt _) (by positivity) (by positivity) d2 (by positivity) ksq_shape (FamilyFormats.one_lane (N := (t.lf 0).N) (N' := (t.lf 1).N) (fun _ _ => ne) (by positivity)) (fun _ _ _ _ => rfl) (FamilyFormats.cardK _) (roomBound (a := 18) le_rfl (by dsimp only; omega) u) (SqK (t.lf 0).κ))
  obtain ⟨_, y⟩ := FamilyFormats.hyb2 (T := q + c) (ok := (¬ SqK (t.lf 0).κ ·)) (f := fill (FamilyFormats.sq (t.lf 0).κ) F) fun _ _ => rfl
  have := fun z => mass_bound_calls z (by positivity) k y (big FamilyFormats.cC (by omega))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _), Nat.cast_ofNat, Nat.cast_add] at this
  refine (this ?_).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db, FamilyFormats.R2] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩
  replace b := mt (rec_strip fitEmpty E (fun _ _ _ k f m => (mem_union.1 m).elim (FamilyFormats.L1_none (t.lf 0).κ (w k) f) (FamilyFormats.L1_none (t.lf 1).κ (w k) f))
    fun _ _ b k => b.2.elim (fun ⟨_, _, _, c, _⟩ => w k ((t.lf 0).N.chain_w c).1) fun ⟨_, _, _, c, _⟩ => w (l := t.lf 1) k ((t.lf 1).N.chain_w c).1) b
  have := FamilyFormats.know_of (N := (t.lf 0).N) (N' := (t.lf 1).N) Lf.hK (fun _ => (Lf.safeY h0 (l 0 two_pos)).2) (fun _ => (Lf.safeY h1 (l 1 one_lt_two)).2) (law_k fitEmpty) b
  exact fun | 0, _ => Lf.knowU _ this.1 | 1, _ => Lf.knowU _ this.2 | _ + 2, u => by omega
end TL
end SliceQuantum
namespace ByteImages.FTwoLanes
open SliceQuantum TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι)
/-- the three bounds for events G, H, K of one image; H and K ask for room (at margin 8, d = 4: q + c < 2^77 for H, 2^92 for K; d = 10: 2^65 for H, 2^80 for K) -/
def Cs (G : TShort.LgShort → Prop) (H : ((famA τ ρ adv).t i).toBt.Lg → Prop) (K : ((famA τ ρ adv).t i).LgK → Prop) : Prop := let I := opn i.1; let t := (famA τ ρ adv).t i; ∀ q c, QGC q c (¬ G ·) (1 / 2 ^ (128 + mG I)) ∧ ∀ d,
  ((q + c + 1) * 2 ^ (33 + 2 * d + mH I) ≤ 2 ^ 126 → t.QHC d q c (¬ H ·) (1 / 2 ^ (128 + mH I))) ∧ ((q + c + 1) * 2 ^ (18 + 2 * d + mK I) ≤ 2 ^ 126 → t.QKC d q c (¬ K ·) (1 / 2 ^ (128 + mK I)))
attribute [local irreducible] opn gs tLanes pinF okDisj cids mG mK DownU DownKU DownI QH amp in
/-- End: any events that follow from the events of the three steps -/
theorem FinQEnd (u : cids (opn i.1) = true) {G H K} (g : ∀ D, DownM τ ρ adv (mG (opn i.1)) D → G D) (h : ∀ D, (opn i.1).DownU _ D → H D) (k : ∀ D, DownKU i D → K D) : Cs i G H K := have ⟨_, _, _, o⟩ := i.2.el.2
  fun _ _ => ⟨QH.imp (Fam.stepGC _ _ lawM) fun _ => mt fun z => g _ (downM z), fun _ => ⟨fun r => (pr_mono fun _ => mt fun y => y.imp fun _ => mt fun z => h _ (downU o z)).trans (stepHC (hkA i) EndTheorem.n0 (fun y _ => mH_le y) r),
    fun r => (pr_mono fun _ => mt fun y => y.imp fun _ => mt fun z => k _ (downKU i z)).trans (stepKC (hkA i) (nl2 _) (cids_ne u) mK_le r)⟩⟩
#print axioms FinQEnd
#print axioms ChildLayoutSteps.knowHC
end ByteImages.FTwoLanes
end TowerProofs
