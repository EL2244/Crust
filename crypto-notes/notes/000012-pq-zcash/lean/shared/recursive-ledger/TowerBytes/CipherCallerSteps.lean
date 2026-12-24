import TowerBytes.MeasuredCallSteps
import TowerBytes.StepKPlacing
import TowerProofs.QuantumOpenCipher
/-! Steps H, K and the child for cipher callers (Slc.QE): forward and backward quantum queries and forward calls to a uniform Keccak-f, or a uniform cipher under BLAKE3. Each step alone, with its full q, b, c. -/
set_option maxRecDepth 20000
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {q b c d x T : ℕ}
section
variable {X Y : Type} [Fintype X] [Fintype Y] {e n : ℝ}
theorem qi {P : DB X Y → Prop} {Bd} (hP : ¬ P fun _ => none) (e0 : 0 ≤ e) (i : InstEntry P T e n) (k : Hyb P Bd T n) (N : 8 * ((T : ℝ) / Fintype.card Y) ≤ n) : QI T P e n := ⟨P, Bd, hP, fun _ => id, i, k, e0, N⟩
theorem rec_has {sq : X → Y → X ⊕ X} {J F D u y} (h : D u = some y) : ∃ e ∈ record sq J F ∅ D, e.1 = u ∧ e.2.1 = if J u then F u else y.1 := by
  unfold record dbF; split; exacts [⟨(u, F u, F u), mem_union_left _ (mem_image_of_mem _ (mf.2 ⟨mem_univ _, ‹_›⟩)), rfl, rfl⟩, ⟨(u, fill sq F u y), mem_union_right _ (by simp [db, *]; exact ⟨_, _, rfl, rfl⟩), rfl, rfl⟩]
variable [Nonempty Y]
theorem rb_qi {σ : Sig X Y} {Bad} (W : σ.Wt (1 / 2 ^ 256) 1 0) (e0 : 0 ≤ e) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ e * Fintype.card Y) (N : 2 ^ 259 ≤ Fintype.card Y) : QI T (fun D => σ.Rb Bad (db ∅ D)) e (T / 2 ^ 256) := by
  have k := (Evt.rb W Bad).inst2 (T := T) (ok := fun _ => True) (f := fun _ y => y) W e0 (fun _ _ => rfl) fun D x _ => hB (σ.Reach (· ∈ D) (σ.W x)) x
  obtain ⟨B, h⟩ := rb_hyb (T := T) (ok := fun _ => True) (f := fun _ y => y) (Bad := Bad) W fun _ _ => rfl
  have := qi (by unfold dbF; simpa [db] using Sig.not_rb_empty) e0 k h (big N le_rfl)
  unfold dbF at this; simpa [div_eq_mul_inv] using this
end
theorem GSeal.AllImagesLog.FM.knowI {M : GSeal.AllImagesLog.FM} {α} {p : M.X → IOP _ _ _ α} {Φ} {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) : QI T (fun D => ¬ M.Know p Φ (db ∅ D)) ε (T / 2 ^ 256) := by
  refine QI.imp (rb_qi GSeal.AllImagesLog.wt e0 (fun B x => M.fmt.bad_density (M.ver p) (fun x T a => Φ x ((M.N x.1).ins x.2 T) a) e0 B x) (cO (fun y => (y, fun _ => y)) fun _ _ u => (Prod.mk.inj u).1)) fun D c => by_contra fun n => c fun x a ⟨r, y0, d, y, a1, a2, a3, a4, e⟩ => ?_
  obtain ⟨rest, suf, k⟩ := exacc (fun _ _ _ => db_fun) e [] [] ⟨fun z s e f => .start (a1.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, M.fi0])) a2) (a3.mono fun z y k => ent z y (.inl k))
    (ent _ _ (.inr (by simp [jj, sd, (M.N _).sid0])) a4) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send k, M.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) (.send k)⟩
theorem ChildLayoutSteps.knowHI {N : ChildLayoutSteps.HF} {α} {p : IOP (List K) ChildLayoutSteps.Cell (List K) α} {Φ} {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 0 ≤ ε) : QI T (fun D => ¬ N.Know p Φ (db ∅ D)) ε (T / 2 ^ 256) :=
  QI.imp (rb_qi N.wt e0 (fun B x => N.fmt.bad_density (fun _ => norm p default) (fun _ => Φ) e0 B x) (cO (fun y _ => y) fun _ _ u => congrFun u 0))
    fun D c => by_contra fun n => c fun a t => (t.acc (fun _ _ _ => db_fun) [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (norm_safe _ s) k⟩
/-- the loss under the root: amplitude with the look-ups, the 2c/|cell| of the read-out, the bad tables -/
noncomputable def los (q b c e n ν β : ℝ) : ℝ := (amp q c e n + b * (4 * √(2 * ν))) ^ 2 + c / 2 ^ 258 + β
theorem Slc.QE.los {K V X Y I W : Type} [Fintype V] [Nonempty Y] {M : Slc K V X Y I W} [Fintype K] [Fintype X] [Fintype Y] [Fintype I] {Gd δ e n ν β} (N : 2 ^ 259 ≤ Fintype.card Y)
    (h : M.QE q b c Gd δ ((amp q c e n + b * (4 * √(2 * ν))) ^ 2 + 2 * c / Fintype.card Y + β)) : M.QE q b c Gd δ (los q b c e n ν β) := fun O H _ _ φ t L G o r u => (h O H φ t L G o r u).trans (by
  have : (2 * 2 ^ 258 : ℝ) ≤ Fintype.card Y := by rw [← pow_succ']; exact_mod_cast N
  unfold TowerProofs.los; rw [← mul_div_mul_left (c : ℝ) (2 ^ 258) two_ne_zero]; gcongr)
/-- BLAKE3's cipher: key = message block, block = (cv, counter words) -/
def inP (p : (D × D) × Out) : In := ⟨p.2.lo, p.2.hi, p.1.1, p.1.2⟩
theorem inP_inj : Injective inP := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ e => by cases e; rfl
theorem isg_cT {t : D} (h : BlakeCipher.IsG t) : t = ChildLayoutSteps.cT t.c := by rw [ChildLayoutSteps.cT, ← h.1.1, ← h.1.2.1, ← h.2.2]
/-- slices: IV words and the flags word of node calls (2^-192); zero capacity (2^-256) -/
noncomputable def slH (π : BlakeCipher.Par) : Slc (D × D) Out In (BlakeCipher.Cell π) (Fin (π.J + 1)) (BlakeCipher.Bn π) := ⟨fun p => ∃ t, p.2.hi = ChildLayoutSteps.cT t ∧ t.toNat / 65536 = 0x71700001, fun p => BlakeCipher.own π (inP p), (BlakeCipher.own_inj π).comp inP_inj, BlakeCipher.SqB π, .refl _, fun p => (BlakeCipher.outp p.2.lo).symm⟩
noncomputable def slC (w : K → Prop) : Slc (D × D) Out In ChildLayoutSteps.Cell (Fin 257) Unit := ⟨fun p => ∃ t, p.2.hi = ChildLayoutSteps.cT t ∧ w t, fun p => ChildLayoutSteps.own (inP p), ChildLayoutSteps.own_inj.comp inP_inj, fun _ => False, (Equiv.prodUnique _ _).symm, fun _ => .refl _⟩
noncomputable def slK (κ : FamilyFormats.Par) : Slc Unit FamilyFormats.St FamilyFormats.St (FamilyFormats.Cell κ) (Fin (κ.J + 1)) (FamilyFormats.Bn κ) := ⟨fun p => FamilyFormats.d4 p.2 21 = ⟨0, 0, 0, 0⟩, fun p => FamilyFormats.own κ p.2, fun _ _ e => Prod.ext rfl (FamilyFormats.own_inj κ e), BlakeCipher.SqK κ, .refl _, fun _ => .refl _⟩
/-- the child: w = the counters that go to the oracle -/
def QCE (w : K → Prop) (q b c : ℕ) (G : Finset (In × ChildLayoutSteps.Cell) → Prop) (e : ℝ) : Prop := (slC w).QE q b c (fun _ L D => G (db ∅ D) ∧ ∀ x, L x → (slC w).S x.1 → ChildLayoutSteps.prim (· ∈ db ∅ D) (inP x.1, BlakeCipher.outp x.1.2.lo x.2))
  (2 * (q + b + c) * √(1 / 2 ^ 192)) (los q b c e ((q + c : ℕ) / 2 ^ 256) (1 / 2 ^ 192) 0)
theorem qce {w G e} (h : QI (q + c) (fun D => ¬ G (db ∅ D)) e ((q + c : ℕ) / 2 ^ 256)) : QCE w q b c G e :=
  ((slC w).cipher (fun _ => (Fmt.card_mono fun _ x => x.imp fun _ y => y.1).trans ChildLayoutSteps.sl_density) (@pr_false _ (_) _ fun _ u => u h).le fun _ _ _ a u => ⟨not_not.1 a, fun x l s => (u x l s).imp fun _ y => ⟨mem_union_right _ (mf.2 ⟨mem_univ _, y.1⟩), congrArg _ (by simpa [Slc.rd, slC] using y.2)⟩⟩).los (cO (fun y _ => y) fun _ _ u => congrFun u 0)
namespace SliceQuantum
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel in
theorem Fam.stepGI (F : Fam) (S : F.ι → Prop) (l : ∀ i, S i → ∀ j, Law (F.t i).toTL ((F.t i).gd j) (F.s i j) x) : QI T (fun D => ¬ F.KnowS S (db ∅ D)) (1 / 2 ^ (128 + x)) (T / 2 ^ 256) := by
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
  exact (FM.knowI a (by positivity)).imp fun D => mt (b _)
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
variable {t : TL} (h : t.Ok)
include h
theorem stepHI (n : t.n = 0) (l : ∀ y, t.bat y → x ≤ (t.vk y).f.X) (u : (T + 1) * 2 ^ (33 + 2 * d + x) ≤ 2 ^ 126) : (pr fun F => ¬ QI T (fun D => ¬ t.KnowH (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D)) ((1 + 1 / 2 ^ d) * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215)) ((2 + 3 * T) / 2 ^ 256)) ≤ 1 / 2 ^ 257 := by
  have m : t.π.J + 1 = 2 ^ 22 := show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 = _ by rw [n]; rfl
  have e : (1 / 2 ^ (128 + x) : ℝ) ≤ 1 / 2 ^ (128 + x) + 1 / 2 ^ 215 := le_add_of_nonneg_right (by positivity)
  refine le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ d) (Nw := fun B n => t.NN.Bad1 t.p t.ΦH (1 / 2 ^ (128 + x)) ((sig t.π).Reach B ((sig t.π).W n.1)) n) (Evt.rb (BlakeCipher.wt t.π) _) (BlakeCipher.wt t.π) (by positivity) (by positivity) d2 (by positivity) sq_shape
      (fun B x => NF.bad1_dens (by positivity) (cc0 h) ((sig t.π).Reach B ((sig t.π).W x)) x) (fun _ _ _ _ => rfl) (cardH _) (roomBound (a := 33) e (by rw [m]; omega) u) (SqB t.π))
  obtain ⟨_, y⟩ := rb_hyb (T := T) (ok := (¬ SqB t.π ·)) (f := fill (BlakeCipher.sq t.π) F) (BlakeCipher.wt t.π) fun _ _ => rfl
  have := fun z => qi z (by positivity) k y (big (cO (fun y => (fun _ => y, fun _ => y)) fun _ _ u => congrFun (Prod.mk.inj u).1 0) (by omega))
  rw [mul_one_div, Nat.cast_ofNat, Nat.cast_ofNat] at this
  refine (this ?_).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db] using Sig.not_rb_empty
  replace b := mt (rec_strip fitEmpty (Evt.rb (BlakeCipher.wt t.π) _) (fun _ _ _ k => L1_none t.π (by rw [k]; rfl)) fun _ _ b k => NF.bad1_cl _ _ b (by rw [k]; rfl)) b
  exact knowH_of h (fun ⟨_, _⟩ m ⟨_, _⟩ m' u => by cases u; cases rec_fun m m'; rfl) (fun c => b (.inl c)) (fun e m x => b (.inr ⟨e, m, .inr x⟩)) (NF.know (safeH h l) (law_b fitEmpty) b)
end TL
namespace Lf
open TowerProofs.BlakeCipher FamilyFormats
variable {ι : Type} {l : ι → Lf} (h : ∀ j, (l j).Ok) (ne : Injective fun j => (l j).cid) (u : ∀ j, x ≤ 4 + (l j).nl.mx) (v : (T + 1) * 2 ^ (18 + 2 * d + x) ≤ 2 ^ 126)
include ne u v in
theorem menuI : (pr fun F => ¬ QI T (fun D => let D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) := record (FamilyFormats.sq κ0) (SqK κ0) F ∅ D; ¬ ∀ j, KnowU (h j) D) ((1 + 1 / 2 ^ d) * (1 / 2 ^ (128 + x))) (T / 2 ^ 256)) ≤ 1 / 2 ^ 257 := by
  have E := evtM (hd := fun j => (l j).hd) ne (hb (x := x) h)
  refine le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (Nw := NM κ0 _ _ (Bm h x)) (δ := 1 / 2 ^ d) E (FamilyFormats.wt _) (by positivity) (by positivity) TowerProofs.d2 (by positivity) ksq_shape (densM ne (hb h) (hB h) (by positivity)) (fun _ _ _ _ => rfl) (FamilyFormats.cardK _) (roomBound (a := 18) le_rfl (by dsimp only; omega) v) (SqK κ0))
  have := fun z => qi z (by positivity) k (hyb_of (f := fill (FamilyFormats.sq κ0) F) E (FamilyFormats.wt _) (fun _ _ => rfl) (fun _ e m b => ⟨e, m, b⟩) (fun _ _ b => .inr b.2) (st_m ne (hb h))) (big FamilyFormats.cC le_rfl)
  rw [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_one_div (T : ℝ)] at this
  refine (this ?_).imp fun D => not_imp_comm.1 fun b j => ?_
  · unfold dbF; simp [db, RM]
  exact rec_know h ne u b j
end Lf
end SliceQuantum
namespace ByteImages.FTwoLanes
open SliceQuantum TL Im TowerProofs.BlakeCipher
open SliceQuantum.Lf (κ0)
/-- the record has G and shows every called pair on the slice -/
def QHE (π : Par) (d q b c : ℕ) (G : Finset (In × Cell π) → Prop) (e : ℝ) : Prop := (slH π).QE q b c (fun F L D => let R := record (BlakeCipher.sq π) (SqB π) F ∅ D; G R ∧ ∀ x, L x → nH (prim π (· ∈ R)) (inP x.1, x.2))
  (2 * (q + b + c) * √(1 / 2 ^ 192)) (los q b c ((1 + 1 / 2 ^ d) * (e + 1 / 2 ^ 215)) ((2 + 3 * (q + c : ℕ)) / 2 ^ 256) (1 / 2 ^ 192) (1 / 2 ^ 257))
def QKE (κ : FamilyFormats.Par) (d q b c : ℕ) (G : Finset (FamilyFormats.St × FamilyFormats.Cell κ) → Prop) (e : ℝ) : Prop := (slK κ).QE q b c (fun F L D => let R := record (FamilyFormats.sq κ) (SqK κ) F ∅ D; G R ∧ ∀ x, L x → FamilyFormats.zc (FamilyFormats.prim κ (· ∈ R)) (x.1.2, x.2))
  (2 * (q + b + c) * √(1 / 2 ^ 256)) (los q b c ((1 + 1 / 2 ^ d) * e) ((q + c : ℕ) / 2 ^ 256) (1 / 2 ^ 256) (1 / 2 ^ 257))
theorem qhe {π G e} (h : (pr fun F => ¬ QI (q + c) (fun D => ¬ G (record (BlakeCipher.sq π) (SqB π) F ∅ D)) ((1 + 1 / 2 ^ d) * (e + 1 / 2 ^ 215)) ((2 + 3 * (q + c : ℕ)) / 2 ^ 256)) ≤ 1 / 2 ^ 257) : QHE π d q b c G e :=
  ((slH π).cipher (fun _ => (Fmt.card_mono fun _ x => x.imp fun _ y => y.1).trans ChildLayoutSteps.sl_density) (Ev := fun F D => ¬ G (record (BlakeCipher.sq π) (SqB π) F ∅ D)) (by convert h) fun _ _ _ a v => ⟨not_not.1 a, fun x l s =>
    have ⟨_, y, z⟩ := v x l ⟨_, isg_cT s.1, s.2⟩; have ⟨e, m, p, w⟩ := rec_has y; ⟨e, m, p, (congrFun w _).trans ((Equiv.symm_apply_eq _).1 z)⟩⟩).los (cO (fun y => (fun _ => y, fun _ => y)) fun _ _ u => congrFun (Prod.mk.inj u).1 0)
theorem qke {κ G e} (h : (pr fun F => ¬ QI (q + c) (fun D => ¬ G (record (FamilyFormats.sq κ) (SqK κ) F ∅ D)) ((1 + 1 / 2 ^ d) * e) ((q + c : ℕ) / 2 ^ 256)) ≤ 1 / 2 ^ 257) : QKE κ d q b c G e :=
  ((slK κ).cipher (fun _ => (Fmt.card_mono fun _ x => x).trans (FamilyFormats.d4_density true ⟨0, 0, 0, 0⟩)) (Ev := fun F D => ¬ G (record (FamilyFormats.sq κ) (SqK κ) F ∅ D)) (by convert h)
    fun _ _ _ a v => ⟨not_not.1 a, fun x l s => have ⟨_, y, z⟩ := v x l s; have ⟨e, m, p, w⟩ := rec_has y; ⟨e, m, p, (congrFun w _).trans z⟩⟩).los FamilyFormats.cC
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
attribute [local irreducible] opn gs tLanes pinF okDisj mK mH DownU DownKU QI QHE QKE
/-- step G's premise for hash callers and for the extractor with look-up steps -/
theorem FinGI : QI T (fun D => ¬ DownM τ ρ adv x (db ∅ D)) (1 / 2 ^ (128 + x)) (T / 2 ^ 256) := (Fam.stepGI _ _ lawM).imp fun _ => mt downM
/-- End, step H -/
theorem FinHE (i : (famA τ ρ adv).ι) (u : x ≤ mH (opn i.1)) (r : (q + c + 1) * 2 ^ (33 + 2 * d + x) ≤ 2 ^ 126) {G} (g : ∀ D, (opn i.1).DownU _ D → G D) : QHE ((famA τ ρ adv).t i).π d q b c G (1 / 2 ^ (128 + x)) := have ⟨_, _, _, o⟩ := i.2.el.2
  qhe ((pr_mono fun _ => mt fun y => y.imp fun _ => mt fun z => g _ (downU o z)).trans (stepHI (hkA i) EndTheorem.n0 (fun y _ => u.trans (mH_le y)) r))
/-- End, step K: one event for a set U of images whose lanes have different cids -/
theorem FinKE (U : (famA τ ρ adv).ι → Prop) (ne : Injective fun j => (lfU U j).cid) (u : ∀ i, U i → x ≤ mK (opn i.1)) (r : (q + c + 1) * 2 ^ (18 + 2 * d + x) ≤ 2 ^ 126) {G} (g : ∀ D, (∀ i, U i → DownKU i D) → G D) : QKE κ0 d q b c G (1 / 2 ^ (128 + x)) := by
  have h : ∀ j, (lfU U j).Ok := fun j => ((hkA j.1.1).2 j.2 (j.2.2.trans_eq (nl2 _).symm)).1
  have u : ∀ j, x ≤ 4 + (lfU U j).nl.mx := fun j => (u _ j.1.2).trans (mK_le _ j.2.2)
  have k : ∀ D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0), (∀ j, Lf.KnowU (h j) D) → ∀ i, U i → DownKU i D := fun D k i a => downKU i fun j b => k (⟨i, a⟩, ⟨j, b.trans_eq (nl2 _)⟩)
  exact qke ((pr_mono fun _ => mt fun y => y.imp fun _ => mt fun z => g _ (k _ z)).trans (Lf.menuI h ne u r))
attribute [local irreducible] cids in
theorem lf_inj (i : (famA τ ρ adv).ι) (c : cids (opn i.1) = true) : Injective fun j => (lfU (· = i) j).cid := by
  have n := cids_ne (a := (adv i.1).1) (f := pinF (opn i.1) (adv i.1).2) c
  rintro ⟨⟨_, rfl⟩, _ | _ | _, _⟩ ⟨⟨_, rfl⟩, _ | _ | _, _⟩ e <;> first | rfl | omega | exact (n e).elim | exact (n e.symm).elim
#print axioms FinHE
#print axioms FinKE
#print axioms qce
end ByteImages.FTwoLanes
end TowerProofs
