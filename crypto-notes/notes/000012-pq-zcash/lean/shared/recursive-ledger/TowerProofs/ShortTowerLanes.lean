import TowerProofs.GameLadder
import TowerProofs.ShakeLeafWeights
import TowerProofs.ProgramEmbedding
import TowerProofs.SealCommitment
/-! The short tower with lanes: several leaf formats; a slot of a batch or seal holds one leaf program or the union of several; items are typed by place. A format under G is any data d and reading s with Law. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs
theorem FamilyFormats.Ex.cv {k J C C' h h'} (e : h = h') {N : FamilyFormats.KFm ⟨k, J, C, h⟩} {N' : FamilyFormats.KFm ⟨k, J, C', h'⟩} {f f'} (a : N.ncap f = N'.ncap f' ∧ N.ix f = N'.ix f' ∧ N.hh f = N'.hh f' ∧ N.nb f = N'.nb f') {B α p st zs rts} {o : α}
    (x : FamilyFormats.Ex B N f p st zs rts o) : FamilyFormats.Ex B N' f' p st zs rts o := by
  subst e
  induction x with
  | ret => exact .ret
  | step s j m e _ ih => exact .step s j m (a.1 ▸ e) fun c g => a.1 ▸ ih c g
  | free m _ ih => exact .free m ih
  | read m q u o _ ih =>
    refine .read m (by unfold FamilyFormats.KFm.tq at q ⊢; rwa [← a.2.1, ← a.2.2.1]) u ?_ ih
    unfold FamilyFormats.KFm.tp at o ⊢; rw [← a.2.1, ← a.2.2.1, ← a.2.2.2]
    change FamilyFormats.Path _ _ _ _ _ _ (FamilyFormats.d4 _ (4 * (1 + _ % FamilyFormats.ns ⟨k, J, C, h⟩)))
    generalize FamilyFormats.d4 _ _ = d at o; clear q ih; generalize N.hh f _ = n at o
    induction o with
    | col c e =>
      refine .col ?_ e; clear e; generalize N.nb f _ = n at c
      induction c with
      | first a b m => exact .first a b m
      | next _ a b m ih => exact .next ih a b m
    | node _ a b m ih => exact .node ih a b m
namespace SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
/-- lanes 0..nL-1 with their leaves; item r of a slot of batch x has lane la x r, and its leaf program stands in the batch's program by em x r -/
structure TL extends Nt where
  nL : ℕ
  lf : ℕ → Lf
  la : Fin (n + 1) → ℕ → ℕ
  em : Fin (n + 1) → ℕ → KeccakPrograms.Emb
abbrev Ty := ℕ × Dg
abbrev Md := Rows.Client × List Q
def Inj (B : Rows.In × Rows.Out → Prop) : Prop := ∀ r S S' d, Dig B r S d → Dig B r S' d → S = S'
namespace TL
variable (t : TL)
/-- k holds the leaf programs of the lanes la -/
def Un (k : Vk) (la : ℕ → ℕ) (em : ℕ → KeccakPrograms.Emb) : Prop := 4 ≤ k.f.X ∧ k.P.ncall ≤ 64 * k.f.neu ∧ ∀ r < k.ni, la r < t.nL ∧ (em r).ok k.P (t.lf (la r)).KP r = true
/-- the lanes of item J, from the lanes f of the slots -/
def lz (k : Vk) (la : ℕ → ℕ) (em : ℕ → KeccakPrograms.Emb) (f : ℕ → ℕ → TowerField.K) (J : ℕ) : ℕ → TowerField.K := f (J / k.ni) ∘ (em (J % k.ni)).lam (t.lf (la (J % k.ni))).KP
def Rows (k : Vk) (la : ℕ → ℕ) (S : List Q) (f : ℕ → ℕ → TowerField.K) : Prop := ∀ J, 2 * J < k.f.ns → la (J % k.ni) < t.nL ∧ (t.lf (la (J % k.ni))).Row RealK (item S J) (f J)
structure OkU (x : Fin (t.n + 1)) : Prop where
  good : (t.vk x).GoodU (t.q x) (t.vk x).f.lv.tail (t.lv x).1 (t.lv x).2
  un : t.Un (t.vk x) (t.la x) (t.em x)
  num : t.rk x < 65536 ∧ 0 < t.ns x ∧ t.ns x ≤ 65536
  lay : (after (t.body x)).isEmpty = true ∧ okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false = true
  agr : ∃ vid th ptr V, agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) (t.vk x).ref = true
  shp : shp (t.ns x) (t.vk x).ref = true
  tag : ∃ G C, Tag.tagK t.VT [t.fd x] (t.ns x) (t.body x) G C = true
def Ok : Prop := ((t.n < 2 ^ 16 ∧ ∀ x l r, t.tbl x l = .inr r → l = 1) ∧ ∀ x, t.bat x → t.OkU x) ∧ ∀ j < t.nL, (t.lf j).Ok ∧ True
/-- the tops stand at the same places of all caps: then the leaves are one family of formats, else their bounds add -/
def Same : Prop := ∀ j < t.nL, (t.lf j).hd = (t.lf 0).hd ∧ ∀ i < t.nL, (t.lf i).cid = (t.lf j).cid → i = j
noncomputable def wK : ℝ := if t.Same then 1 else t.nL
def KnowH (D : t.toBt.Lg) : Prop := Inj (prim t.π (· ∈ D)) ∧ ∀ x S, t.Pass (prim t.π (· ∈ D)) x S → ∃ f, t.Dec D x f ∧ t.Rows (t.vk x) (t.la x) S (t.lz (t.vk x) (t.la x) (t.em x) f)
/-- the statement S of batch x covers y -/
def Cov (x : Fin (t.n + 1)) (S : List Q) (y : Ty) : Prop := ∃ J, 2 * J < t.ns x ∧ y = (t.la x (J % (t.vk x).ni), item S J)
noncomputable abbrev κ2 : FamilyFormats.Par := ⟨false, 63, (Finset.range t.nL).image fun j => (t.lf j).cid, (t.lf 0).hd⟩
abbrev LgK := Finset (FamilyFormats.St × FamilyFormats.Cell t.κ2)
theorem hK : t.κ2.J + 1 ≤ 2 ^ 16 := show 63 + 1 ≤ _ by norm_num
variable {t} (h : t.Ok)
@[reducible] noncomputable def N2 (h : t.Same) : FamilyFormats.KFm t.κ2 := ⟨Fin t.nL, fun j => (t.lf j).cid, fun i j e => Fin.ext ((h j j.2).2 i i.2 e), fun j => Finset.mem_image_of_mem _ (Finset.mem_range.2 j.2), fun j => (t.lf j).ncap, fun _ i => i,
  fun j _ => (t.lf j).hh + 1, fun j _ => (t.lf j).nb⟩
def DecK (D : t.LgK) (j : ℕ) (w : ℕ → TowerField.K) : Prop := ∃ u : j < t.nL, Lf.Dec (h.2 j u).1 D w ∨ ∃ e tr a, (N2 e).fmt.Acc (· ∈ D) ⟨j, u⟩ (FamilyFormats.up (t.lf j).tree) [] tr a ∧ w = Lf.ex (h.2 j u).1 ((N2 e).fmt.tabs (· ∈ D) ⟨j, u⟩ tr) a
def KnowK (D : t.LgK) : Prop := ∀ j < t.nL, ∀ y ln, (t.lf j).Row (FamilyFormats.prim t.κ2 (· ∈ D)) y ln → ∃ w, DecK h D j w ∧ (t.lf j).Cell y w
theorem knowK {e D} (k : (N2 e).Know (fun j => (t.lf j).tree) (fun j => Lf.Φ (h.2 j j.2).1) D) : KnowK h D := fun j u y _ r =>
  have ⟨_, x⟩ := r.ex (h.2 j u).1; have ⟨_, a, f⟩ := k ⟨j, u⟩ _ (x.cv (e j u).1 ⟨rfl, rfl, rfl, rfl⟩); ⟨_, ⟨u, .inr ⟨e, _, _, a, rfl⟩⟩, f y rfl⟩
theorem knowL {D : t.LgK} (k : ∀ j u, Lf.Know (h.2 j u).1 D) : KnowK h D := fun j u y l r => (k j u y l r).imp fun _ x => ⟨⟨u, .inl x.1⟩, x.2⟩
/-- P = any monotone, subadditive weight -/
theorem lanes {Ω} {P : (Ω → Prop) → ℝ} (m : ∀ {E F}, (∀ ω, E ω → F ω) → P E ≤ P F) (o : ∀ E F, P (fun ω => E ω ∨ F ω) ≤ P E + P F) (z : P (fun _ => False) = 0) {D : Ω → t.LgK} {b} (a : t.Same → P (fun ω => ¬ KnowK h (D ω)) ≤ b)
    (k : ∀ j u, P (fun ω => ¬ Lf.Know (h.2 j u).1 (D ω)) ≤ b) : P (fun ω => ¬ KnowK h (D ω)) ≤ t.wK * b := by
  unfold wK; split; exact (a ‹_›).trans (one_mul b).ge
  have : ∀ n (l : n ≤ t.nL), P (fun ω => ∃ j, ∃ u : j < n, ¬ Lf.Know (h.2 j (u.trans_le l)).1 (D ω)) ≤ n * b := fun n => by
    induction n with
    | zero => exact fun _ => (m fun _ ⟨_, u, _⟩ => Nat.not_lt_zero _ u).trans (by simp [z])
    | succ n i => exact fun l => (m fun _ ⟨j, u, x⟩ => (Nat.lt_succ_iff_lt_or_eq.1 u).imp (⟨j, ·, x⟩) fun e => by subst e; exact x).trans ((o _ _).trans ((add_le_add (i (Nat.le_of_succ_le l)) (k n l)).trans (by push_cast; linarith)))
  exact (m fun _ n => by_contra fun c => n (knowL h fun j u => by_contra fun x => c ⟨j, u, x⟩)).trans (this _ le_rfl)
theorem Un.rows {k : Vk} {la em} (u : t.Un k la em) (e : k.f.ns = k.ni * 2 ^ (k.f.gg + 4)) {x} {f : ℕ → ℕ → TowerField.K} (y : ∀ J < 2 ^ (k.f.gg + 3), k.P.Sat (f J) (Vk.pubK (dK0 x) (k.ni * J)) (k.wval (f J) (Vk.pubK (dK0 x) (k.ni * J))) ∧
    ∀ t < 64 * k.f.neu, (KeccakPrograms.gate (f J) t).2 = KeccakPerm.f (KeccakPrograms.gate (f J) t).1) : t.Rows k la (words dK0 k.f x) (t.lz k la em f) := fun J m => by
  rw [show k.f.gg + 4 = k.f.gg + 3 + 1 from rfl, pow_succ, ← mul_assoc] at e
  have v := u.2.2 _ (Nat.mod_lt J (Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at e; omega)); have w := y _ (Nat.div_lt_of_lt_mul (show J < k.ni * 2 ^ (k.f.gg + 3) by rw [show k.f.gg + 3 = k.f.gg + 3 from rfl]; omega))
  have := Lf.row_of (S := words dK0 k.f x) v.2 w.1 w.2 u.2.1 fun i _ => by rw [Nat.div_add_mod]; simp [words, R, show 2 * J + i < k.f.ns by omega]
  exact ⟨v.1, by rwa [Nat.div_add_mod] at this⟩
theorem eps {X} (e : 4 ≤ X) : (1 / 2 ^ (128 + X) : ℝ) ≤ 1 / 2 ^ 132 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
include h
theorem regd {x} (b : t.bat x) : Regd t.NN t.VT (t.kid x) := have o := h.1.2 x b
  ModelParams.regd t.fd t.inj id Function.injective_id t.ro t.tbl (l := [x]) ⟨o.num.1, o.num.2.1, o.num.2.2, by simp⟩ o.lay.1 (List.forall_mem_singleton.2 o.lay.2) o.tag
theorem pass_ex {B x S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.Pass B x S) : ∃ o, Ex B t.NN x (t.p x) (t.NN.fd x) [] 0 [] [] o ∧ words dK0 (t.vk x).f o.1 = S := by
  obtain ⟨b, tv, pub, Z, fd, f, u, s, i, e⟩ := a
  obtain ⟨w, -⟩ | ⟨n, -⟩ := s; swap; exact absurd rfl n
  cases w; cases t.NN.fd_inj (a₂ := x) i
  have o := h.1.2 x b; obtain ⟨_, _, _, _, g⟩ := o.agr; have sp := o.shp
  simp only [Bt.shp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at sp
  obtain ⟨v, m⟩ : ∃ v, .stm 1 v (t.vk x).f.ns ∈ (t.vk x).ref := by obtain ⟨i, m, k⟩ := sp.2; cases i <;> simp at k; exact ⟨_, k.1 ▸ k.2 ▸ m⟩
  obtain ⟨ρ, y, -, k⟩ := agree_sound (par := []) (cell_ex fn) Z g e
  obtain ⟨r, c⟩ := Vk.runU (C := cx0 1024 tv ρ y) o.good
  refine ⟨(y, r), by rw [p, if_pos b]; exact run_ex (cx0_std 1024 _ _ _) c (fun _ _ _ _ m => of_decide_eq_true (sp.1 _ m)) _ _ _ _ _ k, ?_⟩
  have s := hi_stm _ _ _ _ _ _ k m; have n := hi_len _ _ _ _ _ _ k m
  dsimp only at s n; rw [← s]; rw [← s, List.length_take] at n
  exact List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this]
theorem hJ : t.π.J + 1 ≤ 2 ^ 40 := by have := h.1.1.1; show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 ≤ _; omega
variable {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
include q0
/-- Keccak-f ideal, all lanes in one world -/
theorem stepK (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) : (FamilyFormats.ideal t.κ2 t.hK).Pr (fun ω => ¬ KnowK h ((FamilyFormats.ideal t.κ2 t.hK).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (3 / 4) Q :=
  lanes h (Ideal.Pr_mono _) (Ideal.Pr_or _) (by simp [Ideal.Pr]) (fun e => (Ideal.Pr_mono _ fun _ => mt (knowK h)).trans (FamilyFormats.KFm.knowK' (N := N2 e) _ rfl (fun j => Lf.safe (h.2 j j.2).1) (by norm_num) q0 A hQ))
    fun j u => (Ideal.Pr_mono (t.lf j).I fun _ => mt (Lf.know _)).trans (FamilyFormats.KFm.knowK' (N := (t.lf j).N) _ rfl (fun _ => Lf.safe (h.2 j u).1) (by norm_num) q0 A hQ)
/-- caps of one length: weight 1/2 -/
theorem stepK' {n} (e : ∀ j < t.nL, (t.lf j).ncap - 1 = n) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((FamilyFormats.ideal1 t.κ2 t.hK n).ans ω)).length ≤ Q) :
    (FamilyFormats.ideal1 t.κ2 t.hK n).Pr (fun ω => ¬ KnowK h ((FamilyFormats.ideal1 t.κ2 t.hK n).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (1 / 2) Q := by
  refine lanes h (Ideal.Pr_mono _) (Ideal.Pr_or _) (by simp [Ideal.Pr]) (fun s => (Ideal.Pr_mono _ fun _ => mt (knowK h)).trans (FamilyFormats.KFm.knowK1 (N := N2 s) _ rfl (fun j => ?_) (fun j => Lf.safe (h.2 j j.2).1) (by norm_num) q0 A hQ))
    fun j u => by cases e j u; exact Lf.step0' (h.2 j u).1 q0 A hQ
  have := e j j.2 ▸ Lf.loc (l := t.lf j) (h.2 j j.2).1
  generalize (t.lf j).tree = p, 0 = i at this ⊢
  induction p generalizing i with
  | ret | rej => trivial
  | send _ _ ih | read _ _ _ ih => exact fun m => ih m _ (this m)
  | commit _ _ ih => exact ih _ this
  | coin _ _ ih => exact ⟨this.1, fun c => ih c _ (this.2 c)⟩
/-- BLAKE3's cipher ideal, all batch formats -/
theorem stepH (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((ideal t.π (hJ h)).ans ω)).length ≤ Q) : (ideal t.π (hJ h)).Pr (fun ω => ¬ t.KnowH ((ideal t.π (hJ h)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q := by
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c ?_).trans (NF.rfC (N := t.NN) (p := t.p) (Φ := fun x T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o)))
    (nf_tagged _ _ _ _ _ _ h.1.1.2) (by norm_num) ((Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := h.1.1.1; rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega))) q0 _ A hQ)
  have g := Ideal.log_gr (ideal t.π (hJ h)) ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← g e m, ← g e' m', u, u'])) a
  obtain ⟨tr, a, f⟩ := NF.knowF (fun x => by
    unfold p; split; swap; trivial
    have o := h.1.2 x ‹_›; exact IOP.Safe.mono (eps o.un.1) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)) (law _ _ g) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
end TL
/-- a format under G, as the check reads it: the list is k n items (item J of lane ty J), then words that are no items; ch = the batch that a client verifies, mc = clients -/
structure GD (n : ℕ) where
  fd : Rows.D
  (id skip k mc : ℕ)
  (ty dp nw : ℕ → ℕ)
  adm : ℕ → List Dg → Bool
  stm : ℕ → List Dg → List Q
  tv : ℕ → List (List Q) → Q
  ref : Unit → List ReferenceVerifier.Ins
  ch : Fin n
def GD.its {c} (d : GD c) (n : ℕ) (L : List Dg) : List Ty := (L.take (d.k * n)).zipIdx.map fun y => (d.ty y.2, y.1)
/-- its tree, extractors (lanes of a leaf, client with its statements), the check Mid of a client in clear, and R y u: the item u stands behind the listed word y (u = y, or a lift) -/
structure GS where
  O : Type
  p : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (List TowerField.K × O)
  lv : List (Tab (List TowerField.K)) → List TowerField.K × O → ℕ → ℕ → TowerField.K
  md : ℕ → List Dg → List (Tab (List TowerField.K)) → List TowerField.K × O → ℕ → Md
  Mid : (Rows.In × Rows.Out → Prop) → Md → Prop
  R : ℕ → List Dg → Ty → Ty → Prop
variable (t : TL) (d : GD (t.n + 1)) (s : GS) in
def FitLanes (n : ℕ) (L : List Dg) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Md) : Prop := ∀ y ∈ d.its n L, ∃ u, s.R n L y u ∧ ((u.1 < t.nL ∧ ∃ J, (t.lf u.1).Row RealK u.2 (f J)) ∨ ∃ J < d.mc, s.Mid RealB (W J) ∧ t.Cov d.ch (W J).2 u)
/-- x = the margin: a round errs at most 2^-(128 + x) -/
structure Law (t : TL) (d : GD (t.n + 1)) (s : GS) (x : ℕ := 4) : Prop where
  run : ∀ ρ x, ∃ o, (cx0 1024 d.tv ρ x).Run s.p (d.ref ()) (x, o)
  safe : ∀ n L, d.adm n L → s.p.Safe (1 / 2 ^ (128 + x)) (fun T o => o.1 = fl (d.stm n L) → FitLanes t d s n L (s.lv T o) (s.md n L T o)) []
  down : ∀ B m, Inj B → s.Mid B m → t.Pass B d.ch m.2
theorem epsX {x y : ℕ} (e : x ≤ y) : (1 / 2 ^ y : ℝ) ≤ 1 / 2 ^ x := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) e)
theorem Law.le {t d s x y} (h : Law t d s y) (e : x ≤ y) : Law t d s x := ⟨h.run, fun n L a => IOP.Safe.mono (epsX (Nat.add_le_add_left e _)) (fun _ _ _ z => z) (h.safe n L a), h.down⟩
structure TLanes extends TL where
  m : ℕ
  gd : Fin m → GD (n + 1)
  ginj : ∀ i j, (gd i).fd = (gd j).fd → (gd i).id % 256 = (gd j).id % 256 → i = j
namespace TLanes
open TL
variable (t : TLanes)
structure St where
  i : Fin t.m
  ep : Rows.D
  (n nt : ℕ)
  L : List Dg
  len : L.length = (t.gd i).k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24
@[reducible] def Nq : GSeal.FStmt where
  X := t.St
  sid x d := ⟨(t.gd x.i).fd, ⟨0, x.ep.d, 0, 0⟩, d, ⟨.ofNat 64 (x.n + 2 ^ 32 * ((t.gd x.i).id % 256 + 256 * x.nt)), x.ep.a, x.ep.b, x.ep.c⟩⟩
  lh x := lg ((x.L.length + 2) / 3)
  lst x := flat x.L ++ List.replicate (12 * ((x.L.length + 2) / 3) - 4 * x.L.length) 0
  stm x := fl ((t.gd x.i).stm x.n x.L)
  skip x := (t.gd x.i).skip
  dp x := (t.gd x.i).dp
  nw x := (t.gd x.i).nw
  sid0 _ _ := ⟨rfl, rfl⟩
  inj := by
    rintro ⟨i, ⟨_, _, _, _⟩, n, u, L, a⟩ ⟨j, ⟨_, _, _, _⟩, n', u', L', b⟩ _ h
    simp only [Rows.In.mk.injEq, Rows.D.mk.injEq, and_true, true_and] at h
    obtain ⟨h1, rfl, h2, rfl, rfl, rfl⟩ := h
    replace h2 := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at h2
    cases t.ginj i j h1 (by omega)
    obtain rfl : n = n' := by omega
    obtain rfl : u = u' := by omega
    have l : L.length = L'.length := a.1.trans b.1.symm
    exact ⟨by simp only [l], by simp only [List.length_append, flat_len, l], fun u => by simp only [l] at u; cases flat_inj (List.append_cancel_right u); rfl⟩
/-- The check under G -/
def PassLanes (B : Rows.In × Rows.Out → Prop) (x : t.St) : Prop := (t.gd x.i).adm x.n x.L ∧ ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) a, (cx0 1024 (t.gd x.i).tv ρ (t.Nq.stm x)).Run p ((t.gd x.i).ref ()) a → GSeal.Top B t.Nq x p a
def its (x : t.St) : List Ty := (t.gd x.i).its x.n x.L
variable (s : Fin t.m → GS)
def OkLink : Prop := t.Ok ∧ ∀ i, Law t.toTL (t.gd i) (s i)
def pLanes (x : t.St) : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (Σ i, List TowerField.K × (s i).O) := (s x.i).p.bind fun o => .ret ⟨x.i, o⟩
def DecLanes (D : TShort.LgShort) (x : t.St) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Md) : Prop := ∃ tr o, t.Nq.fmt.Acc (· ∈ D) x (t.Nq.ver (t.pLanes s) x) [] tr ⟨x.i, o⟩ ∧
  let T := t.Nq.ins x (t.Nq.fmt.tabs (· ∈ D) x tr); f = (s x.i).lv T o ∧ W = (s x.i).md x.n x.L T o
def KnowLanes (D : TShort.LgShort) : Prop := ∀ x, t.PassLanes (GSeal.prim (· ∈ D)) x → ∃ f W, t.DecLanes s D x f W ∧ FitLanes t.toTL (t.gd x.i) (s x.i) x.n x.L f W
abbrev Lv := List (Ty × (ℕ → TowerField.K))
def EvBase (K : KeccakPerm.S × KeccakPerm.S → Prop) (L : Lv) (y : Ty) : Prop := y.1 < t.nL ∧ ∃ ln, (y, ln) ∈ L ∧ (t.lf y.1).Row K y.2 ln
def EvClient (B : Rows.In × Rows.Out → Prop) (L : Lv) (V : List (t.St × Md)) (y : Ty) : Prop := t.EvBase RealK L y ∨ ∃ v ∈ V, (s v.1.i).Mid B v.2 ∧ t.Cov (t.gd v.1.i).ch v.2.2 y
/-- what a statement claims: an item with evidence e behind each listed word -/
def Cl (e : Ty → Prop) (x : t.St) : Prop := ∀ y ∈ t.its x, ∃ u, (s x.i).R x.n x.L y u ∧ e u
def Game := {g : (Ty → Prop) → Prop // ∀ a b : Ty → Prop, (∀ y, a y → b y) → g a → g b}
def Game.or (g : Game) (e : Ty → Prop) : Game := ⟨fun a => g.1 fun y => e y ∨ a y, fun _ _ i => g.2 _ _ fun _ => .imp_right (i _)⟩
/-- a game of the top level reads evidence for bare items and for statements -/
def GameTop := {g : (Ty → Prop) → (t.St → Prop) → Prop // ∀ a b c d, (∀ y, a y → b y) → (∀ x, c x → d x) → g a c → g b d}
def low (g : t.GameTop) : Game := ⟨fun e => g.1 e (t.Cl s e), fun _ _ i => g.2 _ _ _ _ i fun _ c y m => (c y m).imp fun _ z => ⟨z.1, i _ z.2⟩⟩
/-- e = any evidence for bare items; it passes through -/
def Down2 (D : TShort.LgShort) : Prop := ∀ U : List t.St, ∃ L V, (L.length ≤ (U.flatMap t.its).length ∧ ∀ y ∈ L, ∃ x ∈ U, (∃ z ∈ t.its x, (s x.i).R x.n x.L z y.1) ∧ ∃ f W J, t.DecLanes s D x f W ∧ y.2 = f J) ∧
  (V.length ≤ (U.map fun x => (t.gd x.i).mc).sum ∧ ∀ v ∈ V, v.1 ∈ U ∧ ∃ f W J, t.DecLanes s D v.1 f W ∧ v.2 = W J) ∧ ∀ (g : t.GameTop) e, g.1 e (fun x => x ∈ U ∧ t.PassLanes (GSeal.prim (· ∈ D)) x) → ((t.low s g).or e).1 (t.EvClient s RealB L V)
def Down1 (D : t.toBt.Lg) : Prop := ∀ L V, ∃ L' : Lv, L'.length ≤ (V.map fun v => t.ns (t.gd v.1.i).ch).sum ∧ (∀ y ∈ L', ∃ v ∈ V, let x := (t.gd v.1.i).ch; ∃ f J, t.Dec D x f ∧ y = ((t.la x (J % (t.vk x).ni), item v.2.2 J), t.lz (t.vk x) (t.la x) (t.em x) f J)) ∧
  ∀ g : Game, g.1 (t.EvClient s (prim t.π (· ∈ D)) L V) → g.1 (t.EvBase RealK (L ++ L'))
variable {t s}
def Down0 (h : t.Ok) (D : t.LgK) : Prop := ∀ L : Lv, ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ L.length ∧ (∀ w ∈ W, DecK h D w.1 w.2) ∧
  ∀ g : Game, g.1 (t.EvBase (FamilyFormats.prim t.κ2 (· ∈ D)) L) → g.1 fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w
theorem downList {h : t.Ok} {D} (k : KnowK h D) : Down0 h D := fun L =>
  (TShort.pool (A := fun x : Ty × _ => x.1.1 < t.nL ∧ (t.lf x.1.1).Row (FamilyFormats.prim t.κ2 (· ∈ D)) x.1.2 x.2) (R := fun x l => ∃ w, (x.1.1, w) ∈ l ∧ (t.lf x.1.1).Cell x.1.2 w) (fun _ => 1)
    (fun x a => have ⟨w, u, v⟩ := k _ a.1 _ _ a.2; ⟨[(_, w)], le_rfl, List.forall_mem_singleton.2 u, fun _ s => ⟨w, s (.head _), v⟩⟩) L).imp
    fun _ a => ⟨by simpa using a.1, a.2.1, fun g => g.2 _ _ fun _ ⟨u, _, m, r⟩ => a.2.2 _ (List.Subset.refl _) _ m ⟨u, r⟩⟩
theorem down2_of_know {D} (k : t.KnowLanes s D) : t.Down2 s D := fun U => by
  choose f W d g using k; choose u r g using g
  obtain ⟨L', a1, a2, a3⟩ := TShort.pool (A := fun y : t.St × Ty => y.1 ∈ U ∧ ∃ p m J, (u y.1 p y.2 m).1 < t.nL ∧ (t.lf (u y.1 p y.2 m).1).Row RealK (u y.1 p y.2 m).2 (f y.1 p J)) (P := fun y : Ty × _ => ∃ x ∈ U, (∃ z ∈ t.its x, (s x.i).R x.n x.L z y.1) ∧ ∃ f W J, t.DecLanes s D x f W ∧ y.2 = f J)
    (R := fun y l => ∀ p m, t.EvBase RealK l (u y.1 p y.2 m)) (fun _ => 1) (fun y ⟨o, p, m, J, v, w⟩ => ⟨[(_, _)], le_rfl, List.forall_mem_singleton.2 ⟨_, o, ⟨_, m, r _ p _ m⟩, _, _, J, d _ p, rfl⟩, fun _ s _ _ => ⟨v, _, s (.head _), w⟩⟩) (U.flatMap fun x => (t.its x).map (x, ·))
  obtain ⟨V, b1, b2, b3⟩ := TShort.pool (A := fun x => x ∈ U ∧ t.PassLanes (GSeal.prim (· ∈ D)) x) (P := fun v : t.St × Md => v.1 ∈ U ∧ ∃ f W J, t.DecLanes s D v.1 f W ∧ v.2 = W J) (R := fun x l => ∀ p, ∀ J < (t.gd x.i).mc, (x, W x p J) ∈ l) (fun x => (t.gd x.i).mc)
    (fun x p => ⟨(List.range _).map fun J => (x, W x p.2 J), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨p.1, _, _, J, d x p.2, rfl⟩, fun _ s _ J n => s (List.mem_map_of_mem (List.mem_range.2 n))⟩) U
  refine ⟨L', V, ⟨by simpa using a1, a2⟩, ⟨b1, b2⟩, fun e _ => e.2 _ _ _ _ (fun _ => .inl) fun x ⟨m, p⟩ y n => ⟨_, r x p y n, .inr ((g x p y n).imp (fun ⟨v, J, r⟩ => ?_) fun ⟨J, l, a⟩ => ?_)⟩⟩
  exacts [a3 _ (List.Subset.refl _) (x, y) (List.mem_flatMap.2 ⟨x, m, List.mem_map_of_mem n⟩) ⟨m, p, n, J, v, r⟩ p n, ⟨_, b3 _ (List.Subset.refl _) x m ⟨m, p⟩ p J l, a⟩]
variable (h : t.OkLink s)
include h
theorem downRed {D} (k : t.KnowH D) : t.Down1 s D := fun L V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (s v.1.i).Mid (prim t.π (· ∈ D)) v.2) (R := fun v l => ∀ y, t.Cov (t.gd v.1.i).ch v.2.2 y → t.EvBase RealK l y) _ (fun v r => ?_) V).imp fun L' a => ⟨a.1, a.2.1, fun e => e.2 _ _ ?_⟩
  · obtain ⟨f, d, g⟩ := k.2 _ _ ((h.2 _).down _ _ k.1 r.2)
    refine ⟨(List.range _).map fun J => ((t.la (t.gd v.1.i).ch (J % (t.vk (t.gd v.1.i).ch).ni), item v.2.2 J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, f, J, d, rfl⟩, ?_⟩
    rintro l s _ ⟨J, n, rfl⟩; exact ⟨(g J n).1, _, s (List.mem_map_of_mem (List.mem_range.2 (by omega))), (g J n).2⟩
  · rintro y (⟨u, _, m, r⟩ | ⟨v, m, r, c⟩)
    exacts [⟨u, _, List.mem_append_left _ m, r⟩, a.2.2 _ (List.subset_append_right _ _) v m ⟨m, r⟩ y c]
/-- G ideal, all formats -/
theorem stepG {β : Type} {Q : ℕ} (A : OP _ _ β) (hQ : ∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) : GSeal.ideal.Pr (fun ω => ¬ t.KnowLanes s (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := by
  refine (Ideal.Pr_mono _ fun _ => mt fun k x ⟨c, ρ, a⟩ => ?_).trans (GSeal.knowStep (N := t.Nq) (p := t.pLanes s) (Φ := fun x T a => (t.gd x.i).adm x.n x.L → ∀ o, a = ⟨x.i, o⟩ → o.1 = t.Nq.stm x →
    FitLanes t.toTL (t.gd x.i) (s x.i) x.n x.L ((s x.i).lv T o) ((s x.i).md x.n x.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) A hQ); swap
  · obtain ⟨o, r⟩ := (h.2 x.i).run ρ (t.Nq.stm x)
    obtain ⟨tr, e, f⟩ := k x _ (a _ _ (r.map _ _)); exact ⟨_, _, ⟨tr, _, e, rfl, rfl⟩, f c _ rfl rfl⟩
  · by_cases c : (t.gd x.i).adm x.n x.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((h.2 x.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
/-- the ladder with lanes -/
theorem ladder {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) :
    (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ t.Down2 s (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
    (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (TL.hJ h.1)).ans ω)).length ≤ Q) → (ideal t.π (TL.hJ h.1)).Pr (fun ω => ¬ t.Down1 s ((ideal t.π (TL.hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
    (∀ A : OP _ _ β, (∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) → (FamilyFormats.ideal t.κ2 t.hK).Pr (fun ω => ¬ Down0 h.1 ((FamilyFormats.ideal t.κ2 t.hK).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (3 / 4) Q) ∧
    ∀ n, (∀ j < t.nL, (t.lf j).ncap - 1 = n) → ∀ A : OP _ _ β, (∀ ω, (A.calls ((FamilyFormats.ideal1 t.κ2 t.hK n).ans ω)).length ≤ Q) →
      (FamilyFormats.ideal1 t.κ2 t.hK n).Pr (fun ω => ¬ Down0 h.1 ((FamilyFormats.ideal1 t.κ2 t.hK n).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (1 / 2) Q :=
  ⟨fun A a => (Ideal.Pr_mono _ fun _ => mt down2_of_know).trans (stepG h A a), fun A a => (Ideal.Pr_mono _ fun _ => mt (downRed h)).trans (TL.stepH h.1 q0 A a),
    fun A a => (Ideal.Pr_mono _ fun _ => mt downList).trans (stepK h.1 q0 A a), fun _ e A a => (Ideal.Pr_mono _ fun _ => mt downList).trans (stepK' h.1 q0 e A a)⟩
#print axioms ladder
end TLanes
end SliceQuantum
end TowerProofs
