import TowerBytes.QuantumSliceSteps
import TowerBytes.QuantumAcceptance
import TowerBytes.LevelMarginEnd
/-! The graded steps against quantum callers of a random FUNCTION (QB: 8 T^2 (e + n), and 4 T^2 (e + 2 n) for programs), joined to acceptance (QJ). Each step has its own full number T of queries; T is not capped. K: the lanes do not add. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
variable {In Bn : Type} [Fintype In] [Fintype Bn] [Nonempty Bn]
/-- most, for any event with a flip set -/
theorem mostE {sq : In → Bn → In ⊕ In} {σ : Sig In (Bn × Bn)} {R L} {Nw : Log In (Bn × Bn) → In × Bn × Bn → Prop} {p ε δ : ℝ} {w w0 v v0 b T : ℕ} (E : Evt σ R (fun D => Nw (· ∈ D)) L w w0) (W : σ.Wt p v v0) (p0 : 0 < p) (d0 : 0 ≤ δ) (d1 : δ ≤ 2) (e0 : 0 ≤ ε)
    (hs : ∀ x, (∀ y, sq x y = .inr x) ∨ (∀ y, ∃ u, sq x y = .inl u) ∧ ∀ u, (#{y | sq x y = .inl u} : ℝ) ≤ p * Fintype.card Bn) (hB : ∀ B x, (#{y | Nw B (x, y)} : ℝ) ≤ ε * Fintype.card (Bn × Bn))
    (hf : ∀ x y c c', σ.dg (x, y, c) = σ.dg (x, y, c')) (cb : Fintype.card In * Fintype.card (Bn × Bn) ≤ 2 ^ b) (n : ((b + (b + 1) * T + 257 : ℕ) : ℝ) ≤ δ ^ 2 * (ε / p) / 4) (J : In → Prop) :
    (pr fun F : In → Bn => ¬ InstEntry (fun D => R (dbF ∅ (¬ J ·) (fill sq F) D)) T ((1 + δ) * ε) ((w0 + w * T) * p)) ≤ 1 / 2 ^ 257 := by
  have s := samplers sq p0 d0 d1 e0 hs (Bad := fun (l : Fin T → Option (In × Bn × Bn)) e => Nw (fun a => ∃ i, l i = some a) e) (fun l x => hB (fun a => ∃ i, l i = some a) x) (M := 2 ^ ((b + 1) * T)) fun x =>
    (rng _).trans ((by
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul, Fintype.card_option, Fintype.card_prod]; exact Nat.pow_le_pow_left (by have := Nat.two_pow_pos b; omega) _))
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans (Fmt.card_mono fun F => mt fun k => ?_) (s.trans ?_))
  · exact E.inst2 (T := T) (ok := (¬ J ·)) (f := fill sq F) W (by positivity) (fun _ _ => hf ..) fun D x c => by
      convert k (fun i => D.toList[i]?) x with a
      rw [← mem_toList, List.mem_iff_getElem?]; exact ⟨fun ⟨i, e⟩ => ⟨⟨i, (List.getElem?_eq_some_iff.1 e).1.trans_le (by simpa using c)⟩, e⟩, fun ⟨i, e⟩ => ⟨i, e⟩⟩
  rw [← mul_assoc, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : (Fintype.card In : ℝ) ≤ 2 ^ b := by exact_mod_cast (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans cb
  have x := (pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le (Real.exp_le_exp.2 n))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; refine le_trans ?_ x
  rw [pow_add, pow_add, Nat.cast_pow, Nat.cast_ofNat]; gcongr
/-- a bound on the mass of P gives QJ -/
theorem QP.qj {X T b} {P} {Ok Good : X → (In → Option Bn) → Prop} (h : QP T P b) (g : ∀ x D, Ok x D → ¬ P D → Good x D) : QJ T Ok Good b := by
  intro H O _ _ _ φ q M L k x h0 l hA hU hM hk rd o
  have a := qbridge (P := fun _ => False) (I := 0) id le_rfl φ h0 q ByteImages.FTwoLanes.QuantumJoin.inst0 hA hU M hM L hk rd (Good := fun o D => ∀ e ∈ L o, D e.1 = some e.2) fun _ _ h _ => h
  have c : ∑ o, ∑ D with P D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ mass P (runC φ q) := by
    rw [sum_comm, mass]; simp only [sum_filter]; exact sum_le_sum fun D _ => by split_ifs; exacts [hM _, le_rfl]
  rw [mul_zero, zero_add] at a
  refine le_trans ?_ (add_le_add (c.trans (h H φ q h0 l.le hA hU)) a)
  rw [← sum_add_distrib]; refine sum_le_sum fun y _ => ?_
  simp only [sum_filter]; rw [← sum_add_distrib]; refine sum_le_sum fun D _ => ?_
  have p : 0 ≤ ∑ x, ‖M y (runC φ q D) x‖ ^ 2 := by positivity
  split_ifs with u v w w v w w <;> try linarith
  exact (u (g _ D (o y D w) v)).elim
theorem qb_cap {Z T} [Fintype Z] {E : Z → (In → Option Bn) → Prop} {e n c : ℝ} (i : 1 / 2 ^ 140 ≤ e) (n0 : 0 ≤ n) (c0 : 0 ≤ c) (h : T ≤ 2 ^ 69 → (pr fun F => ¬ QB T (E F) e n) ≤ c) : (pr fun F => ¬ QB T (E F) e n) ≤ c :=
  (le_total _ _).elim h fun l => (pr_false fun _ u => u (qb_one i n0 l)).trans_le c0
theorem room {n x d : ℕ} {ε : ℝ} (u : x ≤ 12) (e : 1 / 2 ^ (128 + x) ≤ ε) (h : n * 4 ^ d ≤ 2 ^ 114) : (n : ℝ) ≤ (1 / 2 ^ d) ^ 2 * (ε / (1 / 2 ^ 256)) / 4 ∧ 1 / 2 ^ 140 ≤ (1 + 1 / 2 ^ d) * ε := by
  replace e : 1 / 2 ^ 140 ≤ ε := (SliceQuantum.epsX (by omega)).trans e
  have h : (n : ℝ) * (2 ^ d) ^ 2 ≤ 2 ^ 114 := by rw [← pow_mul, mul_comm d, pow_mul]; exact_mod_cast h
  refine ⟨?_, e.trans (le_mul_of_one_le_left (le_trans (by positivity) e) (le_add_of_nonneg_right (by positivity)))⟩
  rw [div_pow, one_pow, div_mul_eq_mul_div, div_right_comm, le_div_iff₀ (by positivity)]; refine h.trans ?_
  rw [one_mul, div_div_eq_mul_div, div_one]; linarith
section
open Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
namespace SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
/-- the cells of the batch's slice are a random function; F = the table of squeezes, uniform and known to all; all but a 2^-257 share of the F give the bounds -/
def QHB (t : TL) (T : ℕ) (E : t.toBt.Lg → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QB T (fun D => E (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D)) ((1 + 1 / 2 ^ 6) * (e + 1 / 2 ^ 215)) ((2 + 3 * T) / 2 ^ 256)) ≤ 1 / 2 ^ 257
/-- the same for Keccak's cells; F = the table of seeds -/
def QKB (t : TL) (T : ℕ) (E : t.LgK → Prop) (e : ℝ) : Prop := (pr fun F => ¬ QB T (fun D => E (record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅ D)) ((1 + 1 / 2 ^ 10) * e) (2 * T / 2 ^ 256)) ≤ 1 / 2 ^ 257
variable {t : TL} (h : t.Ok) {x T : ℕ} {Y : Type}
theorem QHB.imp {e E P} (k : t.QHB T P e) (g : ∀ D, E D → P D) : t.QHB T E e := (pr_mono fun _ => mt fun u => u.imp fun _ => g _).trans k
theorem QKB.imp {e E P} (k : t.QKB T P e) (g : ∀ D, E D → P D) : t.QKB T E e := (pr_mono fun _ => mt fun u => u.imp fun _ => g _).trans k
include h
/-- the step for event H -/
theorem stepHB (n : t.n = 0) (l : ∀ y, t.bat y → x ≤ (t.vk y).f.X) (u : x ≤ 12) : t.QHB T (¬ t.KnowH ·) (1 / 2 ^ (128 + x)) := by
  have m : t.π.J + 1 = 2 ^ 22 := show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 = _ by rw [n]; rfl
  have e : (1 / 2 ^ (128 + x) : ℝ) ≤ 1 / 2 ^ (128 + x) + 1 / 2 ^ 215 := le_add_of_nonneg_right (by positivity)
  refine qb_cap (room (n := 0) u e (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 6) (Nw := fun B n => t.NN.Bad1 t.p t.ΦH (1 / 2 ^ (128 + x)) ((sig t.π).Reach B ((sig t.π).W n.1)) n) (Evt.rb (BlakeCipher.wt t.π) _) (BlakeCipher.wt t.π) (by positivity) (by positivity) (by norm_num) (by positivity) sq_shape
      (fun B x => NF.bad1_dens (by positivity) (cc0 h) ((sig t.π).Reach B ((sig t.π).W x)) x) (fun _ _ _ _ => rfl) (cardH _) (room u e (by rw [m]; omega)).1 (SqB t.π))
  rw [mul_one_div, Nat.cast_ofNat, Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db] using Sig.not_rb_empty
  replace b := mt (rec_strip fitEmpty (Evt.rb (BlakeCipher.wt t.π) _) (fun _ _ _ k => L1_none t.π (by rw [k]; rfl)) fun _ _ b k => NF.bad1_cl _ _ b (by rw [k]; rfl)) b
  exact knowH_of h (fun ⟨_, _⟩ m ⟨_, _⟩ m' u => by cases u; cases rec_fun m m'; rfl) (fun c => b (.inl c)) (fun e m x => b (.inr ⟨e, m, .inr x⟩)) (NF.know (safeH h l) (law_b fitEmpty) b)
variable (n : t.nL = 2) (ne : (t.lf 0).cid ≠ (t.lf 1).cid) (l : ∀ j < 2, x ≤ 4 + (t.lf j).nl.mx)
include n ne l
/-- the step for event K, two lanes with different cids -/
theorem stepKUB : t.QKB T (fun D => ¬ ∀ j u, Lf.KnowU (h.2 j u).1 D) (1 / 2 ^ (128 + x)) := by
  have u : x ≤ 12 := by have := l 0 two_pos; have := GeneratorTree.mx8 (s := (t.lf 0).nl); omega
  have h0 := (h.2 0 (by omega)).1; have h1 := (h.2 1 (by omega)).1
  have E := FamilyFormats.evtAlt (t.lf 0).κ {(t.lf 1).cid} (t.lf 1).hd ((t.lf 0).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (t.lf 0).tree) fun _ => Lf.Φ8 h0) ((t.lf 1).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (t.lf 1).tree) fun _ => Lf.Φ8 h1)
  have w : ∀ {l : Lf} {z}, SqK l.κ z → ¬ FamilyFormats.Wf l.κ z := fun k w => by have := w.1.2; rw [k] at this; omega
  refine qb_cap (room (n := 0) u le_rfl (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 10) E (FamilyFormats.wt _) (by positivity) (by positivity) (by norm_num) (by positivity) ksq_shape (FamilyFormats.one_lane (N := (t.lf 0).N) (N' := (t.lf 1).N) (fun _ _ => ne) (by positivity)) (fun _ _ _ _ => rfl) (FamilyFormats.cardK _) (room (d := 10) u le_rfl (by dsimp only; omega)).1 (SqK (t.lf 0).κ))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _), Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db, FamilyFormats.R2] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩
  replace b := mt (rec_strip fitEmpty E (fun _ _ _ k f m => (mem_union.1 m).elim (FamilyFormats.L1_none (t.lf 0).κ (w k) f) (FamilyFormats.L1_none (t.lf 1).κ (w k) f))
    fun _ _ b k => b.2.elim (fun ⟨_, _, _, c, _⟩ => w k ((t.lf 0).N.chain_w c).1) fun ⟨_, _, _, c, _⟩ => w (l := t.lf 1) k ((t.lf 1).N.chain_w c).1) b
  have := FamilyFormats.know_of (N := (t.lf 0).N) (N' := (t.lf 1).N) Lf.hK (fun _ => (Lf.safeY h0 (l 0 two_pos)).2) (fun _ => (Lf.safeY h1 (l 1 one_lt_two)).2) (law_k fitEmpty) b
  exact fun | 0, _ => Lf.knowU _ this.1 | 1, _ => Lf.knowU _ this.2 | _ + 2, u => by omega
theorem stepKB : t.QKB T (fun D => ¬ ∀ j u, Lf.KnowBlock (h.2 j u).1 D) (1 / 2 ^ (128 + x)) := (stepKUB h n ne l).imp fun _ => mt fun k j u => (k j u).wide
theorem stepKJ {Ok Good : Y → t.LgK → Prop} (g : ∀ y D, Ok y D → (∀ j u, Lf.KnowBlock (h.2 j u).1 D) → Good y D) : (pr fun F => let r := record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅
    ¬ QJ T (fun y D => Ok y (r D)) (fun y D => Good y (r D)) (4 * T ^ 2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ (128 + x)) + 2 * (2 * T / 2 ^ 256)))) ≤ 1 / 2 ^ 257 :=
  (pr_mono fun _ => mt fun k => k.2.qj fun y _ a b => g y _ a (not_not.1 b)).trans (stepKB h n ne l)
end SliceQuantum.TL
namespace ByteImages.FTwoLanes.EndTheorem
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (T : ℕ)
attribute [local irreducible] opn gs tLanes pinF chkAt GotA Im.claim mG in
/-- G: objects of images with margin x that pass on the database have their claims met by what the database decodes to -/
theorem FinQGImage (x ptr pa) : QJ T (fun (y : (famA τ ρ adv).ι × Ob) D => x ≤ mG (opn y.1.1) ∧ (chkAt y.1.1 ptr pa y.2).Runs (GSeal.prim (· ∈ db ∅ D)) true)
    (fun y D => ∃ L V, GotA y.1 (db ∅ D) y.2 L V ∧ (opn y.1.1).claim (fun z => ((famA τ ρ adv).t y.1).EvBase RealK L z ∨ (opn y.1.1).EvC RealB V z) y.2) (4 * T ^ 2 * (1 / 2 ^ (128 + x) + 2 * (T / 2 ^ 256))) :=
  (FinGraded.2.2.1 x T).2.qj fun y _ a b => not_not.1 b y.1 a.1 ptr pa _ a.2
variable (i : (famA τ ρ adv).ι)
/-- the three bounds for events G, H, K of one image -/
def Qs (T : ℕ) (G : TShort.LgShort → Prop) (H : ((famA τ ρ adv).t i).toBt.Lg → Prop) (K : ((famA τ ρ adv).t i).LgK → Prop) : Prop := let I := opn i.1; let t := (famA τ ρ adv).t i
  QGB T (¬ G ·) (1 / 2 ^ (128 + mG I)) ∧ t.QHB T (¬ H ·) (1 / 2 ^ (128 + mH I)) ∧ t.QKB T (¬ K ·) (1 / 2 ^ (128 + mK I))
attribute [local irreducible] opn gs tLanes pinF okDisj cids mG mK DownC DownKA QGB QHB QKB in
/-- The three steps against quantum calls: the events G, H, K on the recorded database -/
theorem FinQThree (c : cids (opn i.1) = true) : Qs i T (DownM τ ρ adv (mG (opn i.1))) ((opn i.1).DownC _) (DownKA i) := have ⟨_, _, _, o⟩ := i.2.el.2
  ⟨FinGraded.2.2.1 _ T, (stepHB (hkA i) n0 (fun y _ => mH_le y) (min_le_right ..)).imp fun _ => mt (downH o), (stepKB (hkA i) (nl2 _) (cids_ne c) mK_le).imp fun _ => mt fun z => downKA i (know_block _ z)⟩
attribute [local irreducible] opn gs tLanes pinF okDisj cids mG mH mK DownC DownKA DownI QGB QHB QKB in
theorem qs (T : ℕ) (c : cids (opn i.1) = true) {G H K} (g : ∀ D, DownI i D → G D) (h : ∀ D, (opn i.1).DownC _ D → H D) (k : ∀ D, DownKA i D → K D) : Qs i T G H K := have ⟨x, y, z⟩ := FinQThree T i c
  ⟨x.imp fun _ => mt fun d => g _ (d i le_rfl), y.imp fun _ => mt (h _), z.imp fun _ => mt (k _)⟩
attribute [local irreducible] opn gs tLanes pinF okDisj Im.cli in
/-- H: batches that pass on the record decode to lane tables -/
theorem FinQHBatch (c : cids (opn i.1) = true) : let I := opn i.1; let t := (famA τ ρ adv).t i; (pr fun F => let r := record (BlakeCipher.sq t.π) (SqB t.π) F ∅
    ¬ QJ T (fun (V : List (List Dg × ByteArray)) D => ∀ v ∈ V, (I.cli v.1 v.2).Runs (prim t.π (· ∈ r D)) true) (fun V D => ∃ L, GotH i (r D) V L ∧ ∀ v ∈ V, ∀ j y, v.1[j]? = some y → t.EvBase RealK L (j % 2, y))
      (4 * T ^ 2 * ((1 + 1 / 2 ^ 6) * (1 / 2 ^ (128 + mH I) + 1 / 2 ^ 215) + 2 * ((2 + 3 * T) / 2 ^ 256)))) ≤ 1 / 2 ^ 257 :=
  (pr_mono fun _ => mt fun k => k.2.qj fun V _ a b => (not_not.1 b V).imp fun _ x => ⟨⟨x.1, x.2.1⟩, fun v m j _ e => x.2.2 _ ⟨v, m, a v m, j, e, rfl⟩⟩).trans (FinQThree T i c).2.1
attribute [local irreducible] opn gs tLanes pinF okDisj Cel cids mK in
/-- K: bare leaves and lane tables that pass on the record decode to witnesses -/
theorem FinQKLeaf (c : cids (opn i.1) = true) : let I := opn i.1; let t := (famA τ ρ adv).t i; (pr fun F => let r := record (FamilyFormats.sq t.κ2) (SqK t.κ2) F ∅
    ¬ QJ T (fun (x : List (ℕ × ByteArray) × TLanes.Lv × List SliceQuantum.Ty) D => ∀ y ∈ x.2.2, I.Bare (FamilyFormats.prim _ (· ∈ r D)) x.1 y ∨ t.EvBase (FamilyFormats.prim _ (· ∈ r D)) x.2.1 y) (fun x D => ∀ y ∈ x.2.2, ∃ w, DecK (hkA i) (r D) y.1 w ∧ Cel I y.1 y.2 w)
      (4 * T ^ 2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ (128 + mK I)) + 2 * (2 * T / 2 ^ 256)))) ≤ 1 / 2 ^ 257 :=
  (pr_mono fun _ => mt fun k => k.2.qj fun x _ a b y m => have ⟨_, _, u, v⟩ := not_not.1 b x.1 x.2.1; (v y (a y m)).imp fun _ z => ⟨u _ z.1, z.2⟩).trans (FinQThree T i c).2.2
#print axioms FinQThree
#print axioms FinQGImage
#print axioms FinQHBatch
#print axioms FinQKLeaf
end ByteImages.FTwoLanes.EndTheorem
end
end TowerProofs
