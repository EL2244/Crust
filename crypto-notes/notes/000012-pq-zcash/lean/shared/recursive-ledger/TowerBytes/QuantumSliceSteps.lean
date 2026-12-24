import TowerBytes.AttackerEveryAdvice
/-! Steps H and K against quantum callers of a random FUNCTION on the slice, joined to acceptance. The squeeze table F is uniform and known to all; all but a 2^-256 share of the F are samplers. Each step has its own full number of queries. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
variable {In Bn : Type} [Fintype In] [Fintype Bn] [Nonempty Bn]
theorem Evt.instabT {Out : Type} [Fintype Out] [Nonempty Out] {σ : Sig In Out} {D0 ok} {f : In → Out → Out} {R Nw L p ε w w0 v v0 T} (E : Evt σ R Nw L w w0) (W : σ.Wt p v v0) (e0 : 0 ≤ ε) (hf : ∀ x y, σ.dg (x, f x y) = σ.dg (x, y))
    (hB : ∀ D x, #D ≤ #D0 + T → (#{y | Nw D (x, f x y)} : ℝ) ≤ ε * Fintype.card Out) : Instab (fun D => R (dbF D0 ok f D)) T (ε + (w0 + w * (#D0 + T)) * p) := by
  intro D x h s
  have := W.p0
  have z : size (fun x => if ok x then (D x).map (f x) else none) ≤ size D := card_le_card fun a m => by by_cases o : ok a <;> simp_all
  have c : #(dbF D0 ok f D) ≤ #D0 + T := by unfold dbF; exact (db_card D0 _).trans (Nat.add_le_add_left (z.trans s.le) _)
  have l : (#(L (dbF D0 ok f D) x) : ℝ) ≤ w0 + w * (#D0 + T) := by exact_mod_cast (E.card _ x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _)
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), flips]
  simp only [dbF_update h, show update D x none = D from h ▸ update_eq_self x D]
  split_ifs with o
  · rw [add_mul]
    refine le_trans ?_ (add_le_add (hB (dbF D0 ok f D) x c) ((Sig.hit_card W.hp x (L (dbF D0 ok f D) x)).trans (by gcongr)))
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans (card_union_le _ _))
    rw [mf] at m
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun n => mf.mpr ⟨mem_univ _, by_contra fun b => m.2 ?_⟩)
    have g : σ.dg (x, f x y) ∉ L (dbF D0 ok f D) x := fun k => n (mf.mpr ⟨mem_univ _, hf x y ▸ k⟩)
    exact ⟨fun r => (E.into _ _ g r).resolve_right b, E.keep _ _ g⟩
  · simp; positivity
theorem instab_or {P P' : (In → Option Bn) → Prop} {T I I'} (h : Instab P T I) (h' : Instab P' T I') : Instab (fun D => P D ∨ P' D) T (I + I') := fun D x a b => by
  refine le_trans ?_ (add_le_add (h D x a b) (h' D x a b)); rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card fun y m => by simp only [mem_union, mf, mem_univ, true_and] at m ⊢; tauto).trans (card_union_le _ _))) (by positivity)
theorem rng {ι C : Type} [Fintype ι] {_ : Fintype C} (f : ι → C) {_ : DecidablePred fun S => ∃ B, S = f B} : #{S | ∃ B, S = f B} ≤ Fintype.card ι :=
  (card_le_card fun S m => have ⟨l, e⟩ := (mf.1 m).2; mem_image.2 ⟨l, mem_univ _, e.symm⟩).trans card_image_le
theorem most {sq : In → Bn → In ⊕ In} {σ : Sig In (Bn × Bn)} {Bad : Log In (Bn × Bn) → In × Bn × Bn → Prop} {p ε δ : ℝ} {w w0 b T : ℕ} (W : σ.Wt p w w0) (p0 : 0 < p) (d0 : 0 ≤ δ) (d1 : δ ≤ 2) (e0 : 0 ≤ ε)
    (hs : ∀ x, (∀ y, sq x y = .inr x) ∨ (∀ y, ∃ u, sq x y = .inl u) ∧ ∀ u, (#{y | sq x y = .inl u} : ℝ) ≤ p * Fintype.card Bn) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Bn × Bn))
    (hf : ∀ x y c c', σ.dg (x, y, c) = σ.dg (x, y, c')) (cb : Fintype.card In * Fintype.card (Bn × Bn) ≤ 2 ^ b) (n : ((b + (b + 1) * T + 257 : ℕ) : ℝ) ≤ δ ^ 2 * (ε / p) / 4) (J : In → Prop) :
    (pr fun F : In → Bn => ¬ Instab (fun D => σ.Rb Bad (dbF ∅ (¬ J ·) (fill sq F) D)) T ((1 + δ) * ε + (w0 + w * T) * p)) ≤ 1 / 2 ^ 257 := by
  have s := samplers sq p0 d0 d1 e0 hs (Bad := fun (l : Fin T → Option (In × Bn × Bn)) e => Bad (σ.Reach (fun a => ∃ i, l i = some a) (σ.W e.1)) e) (fun l x => hB (σ.Reach (fun a => ∃ i, l i = some a) (σ.W x)) x) (M := 2 ^ ((b + 1) * T)) fun x =>
    (rng _).trans ((by
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul, Fintype.card_option, Fintype.card_prod]; exact Nat.pow_le_pow_left (by have := Nat.two_pow_pos b; omega) _))
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans (Fmt.card_mono fun F => mt fun k => ?_) (s.trans ?_))
  · simpa using (Evt.rb W Bad).instabT (D0 := ∅) (T := T) (ok := (¬ J ·)) (f := fill sq F) W (by positivity) (fun _ _ => hf ..) fun D x c => by
      convert k (fun i => D.toList[i]?) x with a
      rw [← mem_toList, List.mem_iff_getElem?]; exact ⟨fun ⟨i, e⟩ => ⟨⟨i, (List.getElem?_eq_some_iff.1 e).1.trans_le (by simpa using c)⟩, e⟩, fun ⟨i, e⟩ => ⟨i, e⟩⟩
  rw [← mul_assoc, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : (Fintype.card In : ℝ) ≤ 2 ^ b := by exact_mod_cast (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans cb
  have x := (pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le (Real.exp_le_exp.2 n))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; refine le_trans ?_ x
  rw [pow_add, pow_add, Nat.cast_pow, Nat.cast_ofNat]; gcongr
/-- a party and a validator make T queries; outcome o occurs only if the oracle holds the k cells L o. If Ok o D holds on each database that has these cells, the pairs (o, D) that are not Good have mass at most b + 2k/|cell| -/
def QJ {Out X : Type} [Fintype Out] [Nonempty Out] (T : ℕ) (Ok Good : X → (In → Option Out) → Prop) (b : ℝ) : Prop := ∀ (H O : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O] (φ : In → H) (q : List (Step In Out H))
  (M : O → (In → H) →ₗ[ℝ] (In → H)) (L : O → Finset (In × Out)) (k : ℕ) (x : O → X), ∑ x, ‖φ x‖ ^ 2 ≤ 1 → q.length = T → (∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) →
  (∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ o, #(L o) ≤ k) → (∀ o D, ∀ e ∈ L o, D e.1 ≠ some e.2 → M o (runT D φ q) = 0) → (∀ o D, (∀ e ∈ L o, D e.1 = some e.2) → Ok (x o) D) →
  ∑ o, ∑ D with ¬ Good (x o) D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ b + 2 * k / Fintype.card Out
theorem qj {X T} {P} {Ok Good : X → (In → Option Bn) → Prop} {I} (hP : ¬ P fun _ => none) (I0 : 0 ≤ I) (h : Instab P T I) (g : ∀ x D, Ok x D → ¬ P D → Good x D) : QJ T Ok Good (8 * T ^ 2 * I) :=
  fun _ _ _ _ _ φ q M L _ _ a b c d e f r o => b ▸ qbridge hP I0 φ a q (b ▸ h) c d M e L f r fun y D u => g _ D (o y D u)
theorem SliceQuantum.TL.c0 {t : SliceQuantum.TL} (h : t.Ok) : #t.π.C0 ≤ 2 ^ 40 := (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by have := h.1.1.1; rw [card_univ, Fintype.card_fin, card_range]; omega))
section
open Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem BlakeCipher.cardH (π : BlakeCipher.Par) : Fintype.card Rows.In * Fintype.card (BlakeCipher.Bn π × BlakeCipher.Bn π) ≤ 2 ^ (1024 + 1024 * (π.J + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_congr BlakeCipher.eI, Fintype.card_congr BlakeCipher.eO, BlakeCipher.card_D, Fintype.card_fin, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
theorem FamilyFormats.cardK (π : FamilyFormats.Par) : Fintype.card FamilyFormats.St * Fintype.card (FamilyFormats.Bn π × FamilyFormats.Bn π) ≤ 2 ^ (1600 + 3200 * (π.J + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, BlakeCipher.card_K, Fintype.card_fin, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
namespace SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
theorem recH {t : TL} (h : t.Ok) {F D} (n : ¬ (sig t.π).Rb (t.NN.Bad1 t.p (fun x T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o))) (1 / 2 ^ 132)) (dbF ∅ (¬ SqB t.π ·) (fill (BlakeCipher.sq t.π) F) D)) :
    t.KnowH (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D) := by
  replace n := mt (rec_strip fitEmpty (Evt.rb (BlakeCipher.wt t.π) _) (fun _ _ _ k => L1_none t.π (by rw [k]; rfl)) fun _ _ b k => NF.bad1_cl _ _ b (by rw [k]; rfl)) n
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by obtain ⟨_, c⟩ := e; obtain ⟨_, c'⟩ := e'; cases u; cases u'; cases rec_fun m m'; exact v.symm.trans v')) a
  obtain ⟨tr, a, f⟩ := NF.know (fun x => by
    unfold p; split; swap; trivial
    have o := h.1.2 x ‹_›; exact IOP.Safe.mono (eps o.un.1) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)) (law_b fitEmpty) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
theorem recK {l : Lf} (h : l.Ok) {F D} (n : ¬ (FamilyFormats.sig l.κ).Rb (l.N.fmt.Bad (1 / 2 ^ 132) (fun _ => FamilyFormats.up l.tree) fun _ => Lf.Φ h) (dbF ∅ (¬ SqK l.κ ·) (fill (FamilyFormats.sq l.κ) F) D)) : Lf.Know h (record (FamilyFormats.sq l.κ) (SqK l.κ) F ∅ D) :=
  have n := mt (rec_strip fitEmpty (Evt.rb (FamilyFormats.wt l.κ) _) (fun _ _ _ k => FamilyFormats.L1_none l.κ fun w => by have := w.1.2; rw [k] at this; omega) fun _ _ ⟨_, _, _, c, _⟩ k => by have := (l.N.chain_w c).1.1.2; rw [k] at this; omega) n
  Lf.know h fun _ _ e => (e.acc Lf.hK (law_k fitEmpty)).imp fun _ k => ⟨k, l.N.fmt.readout (ver := fun _ => FamilyFormats.up l.tree) (fun _ _ => id) n (FamilyFormats.up_safe (Lf.safe h)) k⟩
theorem mostK {l : Lf} (h : l.Ok) {T : ℕ} (t : T ≤ 2 ^ 70) : (pr fun F => ¬ Instab (fun D => (FamilyFormats.sig l.κ).Rb (l.N.fmt.Bad (1 / 2 ^ 132) (fun _ => FamilyFormats.up l.tree) fun _ => Lf.Φ h) (dbF ∅ (¬ SqK l.κ ·) (fill (FamilyFormats.sq l.κ) F) D)) T
    ((1 + 1 / 2 ^ 10) * (1 / 2 ^ 132) + ((0 : ℕ) + (1 : ℕ) * T) * (1 / 2 ^ 256))) ≤ 1 / 2 ^ 257 :=
  most (FamilyFormats.wt l.κ) (by positivity) (by positivity) (by norm_num) (by positivity) ksq_shape (fun B x => by convert l.N.fmt.bad_density (ε := 1 / 2 ^ 132) _ _ (by positivity) B x) (fun _ _ _ _ => rfl)
    (FamilyFormats.cardK _) ((Nat.cast_le.2 (show _ ≤ 2 ^ 100 by dsimp only; omega)).trans (by norm_num)) _
end SliceQuantum.TL
namespace ByteImages.FTwoLanes.EndTheorem
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) {T : ℕ}
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em in
theorem n0 {I : Im} {a : ListProofImage.Ad σ} {f} : (I.tLanes a f).n = 0 := rfl
attribute [local irreducible] opn gs tLanes pinF okDisj Im.cli in
/-- H: batches that pass on the record decode to lane tables -/
theorem FinQH (q : T ≤ 2 ^ 66) : let I := opn i.1; let t := (famA τ ρ adv).t i; (pr fun F => let r := record (BlakeCipher.sq t.π) (SqB t.π) F ∅
    ¬ QJ T (fun (V : List (List Dg × ByteArray)) D => ∀ v ∈ V, (I.cli v.1 v.2).Runs (prim t.π (· ∈ r D)) true) (fun V D => ∃ L, GotH i (r D) V L ∧ ∀ v ∈ V, ∀ j y, v.1[j]? = some y → t.EvBase RealK L (j % 2, y))
      (8 * T ^ 2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ 132 + 1 / 2 ^ 215) + ((2 : ℕ) + (3 : ℕ) * T) * (1 / 2 ^ 256)))) ≤ 1 / 2 ^ 257 := by
  intro I t; obtain ⟨_, _, _, o⟩ := i.2.el.2; have n : t.π.J + 1 = 2 ^ 22 := show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 = _ by rw [show t.n = 0 from n0]; rfl
  exact (pr_mono fun F => mt fun k => qj (by unfold dbF; simpa [db] using Sig.not_rb_empty) (by positivity) k fun V D a b => (downH o (recH (hkA i) b) V).imp fun L x => ⟨⟨x.1, x.2.1⟩, fun v m j y e => x.2.2 _ ⟨v, m, a v m, j, e, rfl⟩⟩).trans
    (most (BlakeCipher.wt t.π) (by positivity) (by positivity) (by norm_num) (by positivity) sq_shape (NF.bad1_dens (ε := 1 / 2 ^ 132) (by positivity) (TL.c0 (hkA i))) (fun _ _ _ _ => rfl) (cardH _) ((Nat.cast_le.2 (show _ ≤ 2 ^ 100 by rw [n]; omega)).trans (by norm_num)) _)
attribute [local irreducible] opn gs tLanes pinF okDisj Cel in
theorem dk {D} (k : KnowK (hkA i) D) : DownKA i D := by simpa only [DownKA, DownK, cel] using downK (I := opn i.1) (hkA i) (kp_eq _) (downList k)
attribute [local irreducible] opn gs tLanes pinF okDisj Cel in
/-- K: bare leaves and lane tables that pass on the record decode to witnesses -/
theorem FinQK (q : T ≤ 2 ^ 70) : let I := opn i.1; let t := (famA τ ρ adv).t i; (pr fun F => let r := record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅
    ¬ QJ T (fun (x : List (ℕ × ByteArray) × TLanes.Lv × List SliceQuantum.Ty) D => ∀ y ∈ x.2.2, I.Bare (FamilyFormats.prim _ (· ∈ r D)) x.1 y ∨ t.EvBase (FamilyFormats.prim _ (· ∈ r D)) x.2.1 y) (fun x D => ∀ y ∈ x.2.2, ∃ w, DecK (hkA i) (r D) y.1 w ∧ Cel I y.1 y.2 w)
      (8 * T ^ 2 * (2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ 132) + ((0 : ℕ) + (1 : ℕ) * T) * (1 / 2 ^ 256))))) ≤ 1 / 2 ^ 257 + 1 / 2 ^ 257 := by
  intro I t; have n : t.nL = 2 := nl2 _; have h := hkA i
  refine (pr_or fun F c => not_and_or.1 fun k => c ?_).trans (add_le_add (mostK (h.2 0 (n ▸ two_pos)).1 q) (mostK (h.2 1 (n ▸ one_lt_two)).1 q))
  refine qj (by unfold dbF; simpa [db] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩) (by positivity) (two_mul (_ : ℝ) ▸ instab_or k.1 k.2) fun x D a b y m => ?_
  have : DownKA i (record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅ D) := (dk i (knowL h fun | 0, _ => recK _ (not_or.1 b).1 | 1, _ => recK _ (not_or.1 b).2 | _ + 2, u => absurd (u.trans_eq n) (by omega)))
  obtain ⟨W, -, u, v⟩ := this x.1 x.2.1; exact (v y (a y m)).imp fun _ z => ⟨u _ z.1, z.2⟩
/-- H: below 1 at 1.41 x 2^64 (64.49 bits); K: at 0.999 x 2^64 -/
theorem bitsQ : 8 * (1.41 * 2 ^ 64) ^ 2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ 132 + 1 / 2 ^ 215) + (2 + 3 * (1.41 * 2 ^ 64)) * (1 / 2 ^ 256)) < (1 : ℝ) ∧ 8 * (0.999 * 2 ^ 64) ^ 2 * (2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ 132) + 0.999 * 2 ^ 64 * (1 / 2 ^ 256))) < (1 : ℝ) := by norm_num
#print axioms FinQH
#print axioms FinQK
end ByteImages.FTwoLanes.EndTheorem
end
end TowerProofs
