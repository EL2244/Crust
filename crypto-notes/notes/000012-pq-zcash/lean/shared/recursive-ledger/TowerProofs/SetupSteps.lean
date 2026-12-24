import TowerProofs.ShortTowerLanes
import TowerProofs.TwoLeafLayouts
/-! The steps stepH0 and stepKb given the set-up calls: the batch's format digest and the cids may be true digests. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher.NF
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem rfC0 {π n0 α} {N : NF π n0} {p : N.X → IOP (List K) (Cell0 n0) (List K) α} {Φ ε rd} (T : N.Tagged rd) (he : 1 / 2 ^ 168 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40) (hJ : π.J + 1 ≤ 2 ^ 40) {D0} (h0 : ¬ N.RF p Φ ε D0) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130)
    {β} (A : OP (In ⊕ (D × D) × Out) (In × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => N.RF p Φ ε ((ideal π hJ).log ω A D0)) ≤ ρ ^ 2 * (Q * (ε + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  refine fine T (two π hJ) rfl rfl rho1 e0 c0 (fun q => ?_) h0 q0 A hQ
  rcases q with z | ⟨k, y⟩
  · exact .inl ⟨(own π z).1, fun _ => rfl⟩
  · refine .inr fun D hD => ?_
    have := (bun π).inv_set (ν := ε + 1 / 2 ^ 215) (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 (by positivity) (Wf ·.hi) (k := .inl k) rfl y
      (wf_density.trans (mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right (by positivity))) (by positivity))) (D.image fun e => (e.1, (post π e.1).symm e.2)) (card_image_le.trans_lt hD)
    have e : (pw π hJ).con D = (bun π).ideal.con (D.image fun e => (e.1, (post π e.1).symm e.2)) := by rw [Pw.map_con]; ext; rw [Pw.mem_con, Ideal.mem_con]
    rw [e]
    exact le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨(mf.mp m).1, forall_mem_image.mpr (mf.mp m).2.1, own_wf π (srt_wf π (mf.mp m).2.2)⟩)) this
end TowerProofs.BlakeCipher.NF
namespace TowerProofs.SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
/-- D0: any calls off the batch's slice, with no collision among them and no zero digest -/
theorem stepH0 {t : TL} (h : t.Ok) {D0 : t.toBt.Lg} (o : ∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) (c : ¬ (sig t.π).Col (· ∈ D0)) {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((ideal t.π (hJ h)).ans ω)).length ≤ Q) :
    (ideal t.π (hJ h)).PrC D0 (fun ω => ¬ t.KnowH ((ideal t.π (hJ h)).log ω A D0)) ≤ ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (NF.rfC0 (N := t.NN) (p := t.p) (Φ := fun x T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o)))
    (nf_tagged _ _ _ _ _ _ h.1.1.2) (by norm_num) ((Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := h.1.1.1; rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega))) _
    (fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2) q0 A hQ)
  have g := Ideal.log_gr (ideal t.π (hJ h)) ω A D0 ((Ideal.mem_con _).1 m)
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← g e m, ← g e' m', u, u'])) a
  obtain ⟨tr, a, f⟩ := NF.knowF (fun x => by
    unfold p; split; swap; trivial
    have o := h.1.2 x ‹_›; exact IOP.Safe.mono (eps o.un.1) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)) (law _ _ g) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
/-- D0: any true calls of other kinds than step, column, node -/
theorem knowSetup {π : FamilyFormats.Par} (hK) {I} (e : FamilyFormats.ideal π hK = I) (k : π.kf = false) {N : FamilyFormats.KFm π} {α} {p : N.X → IOP _ _ _ α} {Φ} (s : ∀ f, (p f).Safe (1 / 2 ^ 132) (Φ f) []) {D0 ω0} (g : ω0 ∈ I.con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130)
    (A : OP _ _ β) (hQ : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) : I.PrC D0 (fun ω => ¬ N.Know p Φ (I.log ω A D0)) ≤ ρ ^ 2 * (Q * (1 / 2 ^ 132) + 3 / 4 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  subst e
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c fun f a e => (e.acc hK (FamilyFormats.law _ hK (Ideal.log_gr _ ω _ _ ((Ideal.mem_con _).1 m)))).imp fun _ k =>
      ⟨k, N.fmt.readout (ver := fun f => FamilyFormats.up (p f)) (fun _ _ => id) n (FamilyFormats.up_safe (s f)) k⟩).trans
    (FamilyFormats.fine _ hK k (by norm_num) (fun B x => by convert N.fmt.bad_density _ Φ (show (0 : ℝ) ≤ 1 / 2 ^ 132 by positivity) B x) (fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1) ?_ q0 A hQ)
  rintro (⟨e, e', m, m', n, c, -⟩ | ⟨e, m, _, _, _, c, _⟩); swap; exact o e m (N.chain_w c).1
  have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g
  exact n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
theorem stepK0 {t : TL} (h : t.Ok) {D0 : t.LgK} {ω0} (g : ω0 ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) :
    (FamilyFormats.ideal t.κ2 t.hK).PrC D0 (fun ω => ¬ KnowK h ((FamilyFormats.ideal t.κ2 t.hK).log ω A D0)) ≤ t.wK * (ρ ^ 2 * (Q * (1 / 2 ^ 132) + 3 / 4 * (#D0 + Q) ^ 2 / 2 ^ 256)) := by
  have a := fun e : t.Same => knowSetup t.hK rfl rfl (N := N2 e) (fun j => Lf.safe (h.2 j j.2).1) g o q0 A hQ
  have b := fun j u => knowSetup (π := (t.lf j).κ) Lf.hK (I := FamilyFormats.ideal t.κ2 t.hK) rfl rfl (N := (t.lf j).N) (fun _ => Lf.safe (h.2 j u).1) g o q0 A hQ
  clear g hQ ω0; generalize FamilyFormats.ideal t.κ2 t.hK = I at a b ⊢
  exact lanes h (P := I.PrC D0) (fun i => I.PrC_mono fun ω _ => i ω) (I.PrC_or _) (by simp [Ideal.PrC]) (fun e => (I.PrC_mono fun _ _ => mt (knowK h)).trans (a e)) fun j u => (I.PrC_mono fun _ _ => mt (Lf.know _)).trans (b j u)
/-- two lanes, any places of the tops -/
theorem stepKb {t : TL} (h : t.Ok) (n : t.nL = 2) {D0 : t.LgK} {ω0} (g : ω0 ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) :
    (FamilyFormats.ideal t.κ2 t.hK).PrC D0 (fun ω => ¬ KnowK h ((FamilyFormats.ideal t.κ2 t.hK).log ω A D0)) ≤ ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have k := fun ω0 g => FamilyFormats.knowLayouts (π := (t.lf 0).κ) (C := {(t.lf 1).cid}) (h := (t.lf 1).hd) (N := (t.lf 0).N) (N' := (t.lf 1).N) Lf.hK rfl (fun _ => Lf.safe (h.2 0 (by omega)).1) (fun _ => Lf.safe (h.2 1 (by omega)).1) (by norm_num) (D0 := D0) (ω0 := ω0) g o q0 A
  rw [show FamilyFormats.ideal (t.lf 0).κ Lf.hK = FamilyFormats.ideal t.κ2 t.hK from rfl] at k
  exact (Ideal.PrC_mono _ fun _ _ => mt fun x => knowL h fun | 0, _ => Lf.know _ x.1 | 1, _ => Lf.know _ x.2 | _ + 2, u => by omega).trans (k _ g hQ)
#print axioms stepKb
#print axioms stepK0
#print axioms stepH0
end TowerProofs.SliceQuantum.TL
