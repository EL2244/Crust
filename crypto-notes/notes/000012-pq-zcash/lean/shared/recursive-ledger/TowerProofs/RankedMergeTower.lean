import TowerProofs.LiftedTopKind
import TowerProofs.LeafStepLanes
import TowerProofs.RegistryMaskedNoSeal
import TowerProofs.BatchMergeSound
/-! The tower: leaves, union batch, masked nodes B and M (one format a rank, any number of ranks), a plain wrap W under a foreign oracle. One plain oracle step a rank; the glue stays real. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
open Classical
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt TL LedgerRules.Chain
open Rgs (dK0 OM clM)
/-- seal or not, places of the pads, certificates -/
structure Msk where
  cs : Bool
  po : ℕ
  lw : ℕ → ℕ
  lp : ℕ → ℕ → ℕ
  ui : List ℕ → ℕ
  rl : List (ℕ × ℕ × ℕ)
  lm : LvC × LvC × List LvC
/-- a format is a batch, a wrap (top) or a node; ch = its child; lvl = 0 for B; wraps take level R; sf = the forms of the children's statements -/
structure TU extends TL where
  top : Fin (n + 1) → Bool
  lvl : Fin (n + 1) → ℕ
  R : ℕ
  ms : Fin (n + 1) → Msk
  u : UK
  z : Fin (n + 1) → ℕ
  sf : Fin (n + 1) → List Fm
def mix (B : Rows.In × Rows.Out → Prop) (g : Rows.In × Rows.Out) : Prop := if g.1.ct.d = LF then B g else RealB g
def two (N : Q × Q) : List Q := [N.1, N.2]
def rkOf (d : Rows.D) : ℕ := d.c.toNat / 65536 % 65536
theorem acc_mix {π n0} {N : NF π n0} {B ϖ c S} : SlotProgramsModel.Acc (mix B) ϖ N c [] S → SlotProgramsModel.Acc B ϖ N c [] S
  | ⟨_, _, _, a, b, e⟩ => ⟨_, _, _, a, b, e.slice fun g e => by rw [mix, if_pos e]⟩
theorem dig_mix {B r S d} (h : Dig (mix B) r S d) : Dig B r S d := by
  refine ⟨h.1, ?_, h.2.2⟩
  have := h.2.1; generalize ((fl S).length + 7) / 8 = n at this ⊢; generalize ivD S.length = v, fl S = m at this ⊢
  induction n generalizing v m with
  | zero => cases this; exact .ret
  | succ n i => cases this with | ask a b => exact .ask ((if_pos rfl).mp a) (i _ _ b)
namespace TU
variable (t : TU) (x : Fin (t.n + 1))
def node : Bool := !t.bat x && !t.top x
abbrev q1 : ReferenceVerifier.Lv := (t.f x).lv.getD 1 ⟨0, 0, 0, 0, 0, 0, 0⟩
def pad : Pads := let m := t.ms x; ⟨m.lw, m.lp, m.ui, lg (m.rl.length + 12), m.rl⟩
def ref : List ReferenceVerifier.Ins := if t.top x then (t.f x).ref else refM (t.f x) (t.ms x).cs (t.ms x).po
def shq (r : List ReferenceVerifier.Ins) : Bool := if t.top x then shp (t.ns x) r else if (t.ms x).cs then shpM (t.ns x) r else shpM0 (t.ns x) r
/-- the verifier's body, as parents and checkers hold it, follows the reference, with the nodes' tags -/
structure OkV : Prop where
  lay : (after (t.body x)).isEmpty = true ∧ okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false = true
  agr : ∃ vid th ptr V, agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) (t.ref x) = true
  shp : t.shq x (t.ref x) = true
  tag : ∃ G C, Tag.tagK t.VT [t.fd x] (t.ns x) (t.body x) G C = true
/-- numbers; every oracle call of the program has the child's rank, which is below the format's own -/
def Num : Prop := (4 ≤ (t.f x).X ∧ 11 ≤ (t.f x).tab ∧ (t.f x).nm = 0 ∧ (t.f x).np = 2 ∧ t.ns x = 2 * 2 ^ (t.f x).gg) ∧ t.rk x < 65536 ∧ t.ns x ≤ 65536 ∧
  t.rk (t.ch x) < t.rk x ∧ ∀ d ∈ (t.P x).ct.toList, d.d = LF → rkOf d = t.rk (t.ch x)
def Lnk : Prop := if t.bat (t.ch x) then t.lvl x = 0 ∧ (t.vk (t.ch x)).ni = 2 ∧ t.la (t.ch x) 0 = 0 ∧ t.la (t.ch x) 1 = 1 else t.node (t.ch x) ∧ t.lvl x = t.lvl (t.ch x) + 1
def txt {σ} (A : Adv σ) (s : σ) : Bool := let c := t.ch x
  if t.top x then check (t.P x) A s ((Top.m (t.kid c)).pg t.bv) else if t.bat c then checkB (t.P x) A s (t.kid c) (t.fd c) t.u true (t.sf x) else checkM (t.P x) A s (t.kid c) (t.fd c) t.u (t.z x) (t.sf x)
def GoodN (TB : TowerProofs.T2 Q) : Prop := let f := t.f x; let m := t.ms x
  GoodM f (t.P x) TB (t.pad x) (t.q x) (t.q1 x) (f.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2 ∧ GoodX f (t.P x) ∧ GoodH f (t.P x) m.po (t.q x) ∧
  (if m.cs then GoodR f TB (t.pad x) m.po (pass1 f m.po) else GoodR0 f TB (t.pad x) m.po (pass0 f m.po)) ∧ f.lv = t.q x :: t.q1 x :: f.lv.drop 2
structure OkP : Prop where
  good : ∀ TB, if t.top x then ReferenceVerifier.Good (t.f x) (t.P x) TB (t.q x) (t.f x).lv.tail (t.lv x).1 (t.lv x).2 else t.GoodN x TB
  num : t.Num x
  lnk : if t.top x then t.node (t.ch x) ∧ t.lvl (t.ch x) = t.R else t.Lnk x
  txt : (t.P x).view = t.VT ∧ ∃ (σ : Type) (A : Adv σ) (s : σ), t.txt x A s = true
def Ok : Prop := t.toTL.Ok ∧ bitOk t.VT t.bv = true ∧ (∀ x, ¬ t.bat x → t.OkP x) ∧ ∀ x, t.node x → t.OkV x
def cut : ℕ → List TowerField.K → List TowerField.K := if (t.ms x).cs then cut38 else cut33
noncomputable def pM : IOP (List TowerField.K) (NF.Cell0 1024) (List TowerField.K) OM := let f := t.f x; let m := t.ms x
  if t.node x then mapRead (t.cut x) (if m.cs then VMX (coin0 1024) dK0 (unK dK0) f (t.P x) (t.tb f) (t.pad x) (t.q x) (t.q1 x) (f.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2
    else VM0 (coin0 1024) dK0 (fl (List.replicate 37 0)) f (t.P x) (t.tb f) (t.pad x) (t.q x) (t.q1 x) (f.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2) else .rej
/-- the extractor: the client of the decoded table -/
noncomputable def clU (T : List (Tab (List TowerField.K))) (o : OM) : Rows.Client := let m := t.ms x
  clM 1024 (t.f x) (t.P x) (t.q x) (t.q1 x) ((t.f x).lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2 (mapT (t.cut x) T) o
/-- a client in clear: format, table, statement (a node's own; a wrap's child's) -/
abbrev Mu := Fin (t.n + 1) × Rows.Client × Q × Q
def pub (m : t.Mu) : ℕ → Q := pubV (t.f m.1) (two m.2.2) 0
/-- The check of a middle game: rows and claims hold, oracle calls are in B, all others are true -/
def Mid (B : Rows.In × Rows.Out → Prop) (m : t.Mu) : Prop := ¬ t.bat m.1 ∧ (∀ g, t.Gs m.1 m.2.1 g → mix B g) ∧ ∃ p, (t.P m.1).Sat (wd m.2.1 p) ∧ (t.P m.1).Tru t.tv (wd m.2.1 p) ∧
  if t.top m.1 then Dig B (t.rk (t.ch m.1)) (two m.2.2) [p 1, p 2] else p = t.pub m
def rd (m : t.Mu) : List Q := (t.P m.1).rdS (t.sf m.1) (wd m.2.1 (t.pub m))
def kids (m : t.Mu) : List (Q × Q) := if t.top m.1 then [m.2.2] else [SlotProgramsModel.pr (t.rd m) 0, SlotProgramsModel.pr (t.rd m) 1]
def DecN (D : t.toBt.Lg) (m : t.Mu) : Prop := ∃ tr o, t.NN.fmt.Acc (· ∈ D) m.1 (t.NN.ver t.pM m.1) [] tr o ∧ words dK0 (t.f m.1) o.2.1 = two m.2.2 ∧ m.2.1 = t.clU m.1 (t.NN.fmt.tabs (· ∈ D) m.1 tr) o
def KnowN (D : t.toBt.Lg) : Prop := Inj (prim t.π (· ∈ D)) ∧ ∀ x N, t.node x → t.PassN x (prim t.π (· ∈ D)) (two N) → ∃ W, t.DecN D (x, W, N) ∧ t.Mid RealB (x, W, N)
/-- evidence for a statement of level j, for an item of a batch: the parent's client -/
def Ev (j : ℕ) (B : Rows.In × Rows.Out → Prop) (V : List t.Mu) (N : Q × Q) : Prop := ∃ m ∈ V, (t.node (t.ch m.1) ∧ t.lvl (t.ch m.1) = j) ∧ t.Mid B m ∧ N ∈ t.kids m
def EvB (B : Rows.In × Rows.Out → Prop) (V : List t.Mu) (y : Ty) : Prop := ∃ m ∈ V, t.bat (t.ch m.1) ∧ t.Mid B m ∧ t.Cov (t.ch m.1) (t.rd m) y
/-- the true calls that the clients A hold -/
def Cs (A : List t.Mu) (g : Rows.In × Rows.Out) : Prop := RealB g ∧ ∃ m ∈ A, t.Gs m.1 m.2.1 g
def cell (e : Ty → Prop) (y : (Q × Q) × Q × Q) : Prop := e (0, dg y.1.1 y.1.2) ∧ e (1, dg y.2.1 y.2.2)
/-- j merges over bases whose cells have evidence e, on the calls C -/
def Tree (C : Rows.In × Rows.Out → Prop) (e : Ty → Prop) (j : ℕ) (N : Q × Q) : Prop := Tr (0, 0) (Hsh C t.u.hI) (UpB C t.u) (Base (0, 0) (Hsh C t.u.hI) (UpB C t.u) (cell e)) j N
def Got (D : t.toBt.Lg) (j : ℕ) (V V' : List t.Mu) : Prop := V'.length ≤ 2 * V.length ∧ ∀ m ∈ V', t.DecN D m ∧ t.Mid RealB m ∧ t.node m.1 ∧ t.lvl m.1 = j
def Down (j : ℕ) (D : t.toBt.Lg) : Prop := ∀ V, ∃ V', t.Got D j V V' ∧ ∀ N, t.Ev j (prim t.π (· ∈ D)) V N → ∃ m ∈ V', m.2.2 = N
abbrev tLanes : TLanes := ⟨t.toTL, 0, nofun, nofun⟩
def GotB (D : t.toBt.Lg) (V : List t.Mu) (L : TLanes.Lv) : Prop := L.length ≤ (V.map fun m => t.ns (t.ch m.1)).sum ∧ ∀ y ∈ L, ∃ x f J, t.Dec D x f ∧ y.2 = t.lz (t.vk x) (t.la x) (t.em x) f J
def DownB (D : t.toBt.Lg) : Prop := ∀ V, ∃ L, t.GotB D V L ∧ ∀ y, t.EvB (prim t.π (· ∈ D)) V y → t.tLanes.EvBase RealK L y
/-- the log of the next step holds the oracle calls of the clients in hand -/
def Held (D : t.toBt.Lg) (V : List t.Mu) : Prop := ∀ m ∈ V, t.Mid RealB m → t.Mid (prim t.π (· ∈ D)) m
/-- levels j..0 in turn; k gets the bases' clients and all decoded clients -/
def Walk : ℕ → List t.Mu → (List t.Mu → List t.Mu → Prop) → Prop
  | 0, U, k => ∀ D, t.Down 0 D → t.Held D U → ∃ V', t.Got D 0 U V' ∧ k V' V'
  | j + 1, U, k => ∀ D, t.Down (j + 1) D → t.Held D U → ∃ V', t.Got D (j + 1) U V' ∧ Walk j V' fun V0 A => k V0 (V' ++ A)
/-- after the clients V of level j are decoded -/
def After : ℕ → List t.Mu → (List t.Mu → List t.Mu → Prop) → Prop
  | 0, U, k => k U U
  | j + 1, U, k => t.Walk j U fun V0 A => k V0 (U ++ A)
variable {t x}
theorem Walk.mono : ∀ {j V} {k k' : List t.Mu → List t.Mu → Prop}, (∀ a b, k a b → k' a b) → t.Walk j V k → t.Walk j V k'
  | 0, _, _, _, i, h => fun D a b => (h D a b).imp fun _ y => ⟨y.1, i _ _ y.2⟩
  | _ + 1, _, _, _, i, h => fun D a b => (h D a b).imp fun _ y => ⟨y.1, Walk.mono (fun _ _ => i _ _) y.2⟩
theorem After.mono : ∀ {j V} {k k' : List t.Mu → List t.Mu → Prop}, (∀ a b, k a b → k' a b) → t.After j V k → t.After j V k'
  | 0, _, _, _, i, h => i _ _ h
  | _ + 1, _, _, _, i, h => Walk.mono (fun _ _ => i _ _) h
theorem walk_of {j} {F : List t.Mu → List t.Mu → Q × Q → Prop} (a : ∀ V, (∀ m ∈ V, t.Mid RealB m ∧ t.node m.1 ∧ t.lvl m.1 = j) → t.After j V fun V0 A => ∀ m ∈ V, F V0 A m.2.2) (U) :
    t.Walk j U fun V0 A => ∀ N, t.Ev j RealB U N → F V0 A N := by
  cases j <;> exact fun D d e => (d U).imp fun V y => ⟨y.1, After.mono (k' := fun V0 A => ∀ N, t.Ev _ RealB U N → F V0 A N)
    (fun V0 A i N ⟨m, a, b, c, k⟩ => have ⟨w, u, q⟩ := y.2 N ⟨m, a, b, e m a c, k⟩; q ▸ i w u) (a V fun m u => (y.1.2 m u).2)⟩
theorem Tree.mono {C C' e e' j N} (c : ∀ g, C g → C' g) (i : ∀ y, e y → e' y) (h : t.Tree C e j N) : t.Tree C' e' j N :=
  Tr.mono (Hsh.mono c) (UpB.mono c) (fun _ => Base.mono (Hsh.mono c) (UpB.mono c) fun _ y => ⟨i _ y.1, i _ y.2⟩) _ _ h
theorem nd (n : t.node x) : ¬ t.bat x ∧ ¬ t.top x := by simpa [node] using n
theorem OkV.regd (o : t.OkV x) (n : t.Num x) : Regd t.NN t.VT (t.kid x) :=
  ModelParams.regd t.fd t.inj id Function.injective_id t.ro t.tbl (l := [x]) ⟨n.2.1, by rw [n.1.2.2.2.2]; positivity, n.2.2.1, by simp⟩ o.lay.1 (List.forall_mem_singleton.2 o.lay.2) o.tag
theorem stm_of {B tv ρ y S l v} (k : Hi B t.NN x tv ρ (y, S) l (t.NN.fd x) [] 0 [] []) {a} (m : .stm a v (t.f x).ns ∈ l) : words dK0 (t.f x) y = S := by
  have s := hi_stm _ _ _ _ _ _ k m; have n := hi_len _ _ _ _ _ _ k m
  rw [← s]; rw [← s, List.length_take] at n
  exact List.ext_getElem (by simp [words, ReferenceVerifier.R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, ReferenceVerifier.R, dK0, this]
theorem OkV.hi (o : t.OkV x) {B S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.PassN x B S) : ∃ ρ y, Hi B t.NN x t.tv ρ (y, S) (t.ref x) (t.NN.fd x) [] 0 [] [] := by
  obtain ⟨-, pub, fd, f, u, s, i, e⟩ := a
  obtain ⟨w, -⟩ | ⟨n, -⟩ := s; swap; exact absurd rfl n
  cases w; cases t.NN.fd_inj (a₂ := x) i
  obtain ⟨_, _, _, _, g⟩ := o.agr
  obtain ⟨ρ, y, -, k⟩ := agree_sound (par := []) (cell_ex fn) zx g e; exact ⟨ρ, y, k⟩
theorem rdok {w n} {l : List ReferenceVerifier.Ins} (h : ((l.all fun | .opn t v _ _ => if t = 0 then v = w else v % 4 = 0 | .stm a _ _ => a = 1 | _ => true) && l.any fun | .stm _ _ c => c = n | _ => false) = true) :
    (∀ i ∈ l, RdOk (fun l u => if l = 0 then fl ((toQ u).take w) else u) i) ∧ ∃ a v, ReferenceVerifier.Ins.stm a v n ∈ l := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  refine ⟨fun i m => ?_, by obtain ⟨i, m, k⟩ := h.2; cases i <;> simp at k; exact ⟨_, _, k ▸ m⟩⟩
  have := h.1 i m
  cases i <;> try trivial
  · exact fun u => if_neg (by simp at this; omega)
  · rename_i t nw _ _; intro u l; simp only at this ⊢; split_ifs at this ⊢
    · rw [of_decide_eq_true this]
    · have e := toQ_len nw u (by have := of_decide_eq_true this; omega); rw [List.take_of_length_le e.1.le, e.2]
theorem rows_mid {W N p} (b : ¬ t.bat x) (r : (t.P x).Rows t.tv p W) (e : if t.top x then Dig RealB (t.rk (t.ch x)) (two N) [p 1, p 2] else p = t.pub (x, W, N)) : t.Mid RealB (x, W, N) :=
  ⟨b, by rintro _ ⟨c, d, e, rfl⟩; exact (ite_self _).mpr (Rows.n4_sound _ _ (r.1 c d e)), p, r.2.1, r.2.2, e⟩
theorem fnl {D : t.toBt.Lg} {F : Rows.In → BlakeCipher.Cell t.π} (g : ∀ e ∈ D, F e.1 = e.2) : ∀ z y y', prim t.π (· ∈ D) (z, y) → prim t.π (· ∈ D) (z, y') → y = y' :=
  fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← g e m, ← g e' m', u, u'])
variable (h : t.Ok)
include h
theorem c0 : t.π.C0.card ≤ 2 ^ 40 := (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := h.1.1.1.1; rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega))
theorem regN (n : t.node x) : Regd t.NN t.VT (t.kid x) := (h.2.2.2 x n).regd (h.2.2.1 x (nd n).1).num
theorem passN_ex (n : t.node x) {B S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.PassN x B S) : ∃ o, Ex B t.NN x (t.pM x) (t.NN.fd x) [] 0 [] [] o ∧ words dK0 (t.f x) o.2.1 = S := by
  have o := h.2.2.1 x (nd n).1; have v := h.2.2.2 x n
  obtain ⟨ρ, y, k⟩ := v.hi fn a; have s := v.shp
  obtain ⟨g1, g2, g3, g4, g5⟩ := (if_neg (nd n).2).mp (o.good (t.tb (t.f x)))
  simp only [ref, shq, pM, cut, if_neg (nd n).2, if_pos n] at k s ⊢
  cases c : (t.ms x).cs <;> simp only [c, if_true, Bool.false_eq_true, if_false] at k s g4 ⊢ <;> obtain ⟨w, _, _, m⟩ := rdok s
  · obtain ⟨r, e⟩ := Cx.runM0 (C := cx0 1024 t.tv ρ y) g1 g2 g3 (TL.tabs o.num.1.2.1) g5 g4
    exact ⟨(_, y, r), run_exM (cx0_std 1024 _ _ _) e w _ _ _ _ _ k, stm_of k m⟩
  · obtain ⟨ky, r, e⟩ := Cx.runM (C := cx0 1024 t.tv ρ y) g1 g2 g3 (TL.tabs o.num.1.2.1) g5 g4
    exact ⟨(ky, y, r), run_exM (cx0_std 1024 _ _ _) e w _ _ _ _ _ k, stm_of k m⟩
theorem safeN (x) : (t.pM x).Safe (1 / 2 ^ 132) (fun T o => ∀ N, words dK0 (t.f x) o.2.1 = two N → t.Mid RealB (x, t.clU x T o, N)) [] := by
  unfold pM; dsimp only; split; swap; trivial
  have n := nd ‹_›; have o := h.2.2.1 x n.1
  obtain ⟨g1, g2, -⟩ := (if_neg n.2).mp (o.good (t.tb (t.f x)))
  have s := safeMX (c := coin0 1024) dK0 (unK dK0) g1 g2 (by show 4096 ≤ 1 + 4 * 1024; omega) (TL.tabs o.num.1.2.1)
  split
  · exact IOP.Safe.mono (eps o.num.1.1) (fun T a _ y N e => rows_mid n.1 y.2 ((if_neg n.2).mpr (congrArg (pubV _ · 0) e))) (mapRead_safe s)
  · exact IOP.Safe.mono (eps o.num.1.1) (fun T a _ y N e => rows_mid n.1 y.2 ((if_neg n.2).mpr (congrArg (pubV _ · 0) e))) (mapRead_safe (s _ []))
/-- any rank: BLAKE3's cipher ideal, both directions -/
theorem stepN {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((ideal t.π (TL.hJ h.1)).ans ω)).length ≤ Q) :
    (ideal t.π (TL.hJ h.1)).Pr (fun ω => ¬ t.KnowN ((ideal t.π (TL.hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q := by
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c ?_).trans (NF.rfC (N := t.NN) (p := t.pM) (Φ := fun x T o => ∀ N, words dK0 (t.f x) o.2.1 = two N → t.Mid RealB (x, t.clU x T o, N))
    (nf_tagged _ _ _ _ _ _ h.1.1.1.2) (by norm_num) (c0 h) q0 _ A hQ)
  have g := Ideal.log_gr (ideal t.π (TL.hJ h.1)) ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x N b a => ?_⟩
  obtain ⟨o, e, s⟩ := passN_ex h b (fnl g) a
  obtain ⟨tr, a, f⟩ := NF.knowF (safeN h) (law _ _ g) n x o e
  exact ⟨_, ⟨tr, o, a, s, rfl⟩, f N s⟩
theorem pub12 {m : t.Mu} (b : ¬ t.bat m.1) : (t.pub m 1, t.pub m 2) = m.2.2 := by
  obtain ⟨-, -, n1, n2, -⟩ := (h.2.2.1 _ b).num.1; simp [pub, pubV, n1, n2, two]
theorem semM {m : t.Mu} {B C} (k : t.Mid B m) (n : ¬ t.top m.1) (c : t.node (t.ch m.1)) (g : ∀ g, t.Gs m.1 m.2.1 g → C g) :
    (∀ N ∈ t.kids m, t.PassN (t.ch m.1) C (two N)) ∧ GlueM (0, 0) (Hsh C t.u.hI) (UpB C t.u) m.2.2 (SlotProgramsModel.pr (t.rd m) 0) (SlotProgramsModel.pr (t.rd m) 1) := by
  obtain ⟨b, -, p, r, s, e⟩ := k; obtain rfl := (if_neg n).mp e
  obtain ⟨v, _, _, _, y⟩ := (h.2.2.1 _ b).txt
  simp only [txt, if_neg n, if_neg (nd c).1] at y
  obtain ⟨-, a, w⟩ := clientM (N := t.NN) (B := C) y (v ▸ regN h c) rfl _ _ r s fun c d e => g _ ⟨c, d, e, rfl⟩
  rw [kids, if_neg n, pub12 h b] at *
  exact ⟨List.forall_mem_cons.2 ⟨⟨(nd c).1, _, v ▸ a 0 two_pos⟩, List.forall_mem_singleton.2 ⟨(nd c).1, _, v ▸ a 1 one_lt_two⟩⟩, w⟩
theorem semB {m : t.Mu} {B C} (k : t.Mid B m) (c : t.bat (t.ch m.1)) (g : ∀ g, t.Gs m.1 m.2.1 g → C g) :
    (t.rd m).length = t.ns (t.ch m.1) ∧ t.Pass C (t.ch m.1) (t.rd m) ∧ GlueB (0, 0) (Hsh C t.u.hI) (UpB C t.u) m.2.2 (cellsU (t.rd m)) := by
  obtain ⟨b, -, p, r, s, e⟩ := k; have o := h.2.2.1 _ b
  have n : ¬ t.top m.1 := fun n => (nd ((if_pos n).mp o.lnk).1).1 c
  obtain rfl := (if_neg n).mp e
  obtain ⟨v, _, _, _, y⟩ := o.txt
  simp only [txt, if_neg n, if_pos c] at y
  obtain ⟨l, a, w⟩ := clientB (N := t.NN) (B := C) y (v ▸ TL.regd h.1 c) rfl _ _ r s fun c d e => g _ ⟨c, d, e, rfl⟩
  exact ⟨l, ⟨c, _, _, zx, v ▸ a⟩, pub12 h b ▸ w⟩
theorem kid_pass {m : t.Mu} {B} (j : Inj B) (k : t.Mid B m) (c : t.node (t.ch m.1)) : ∀ N ∈ t.kids m, t.PassN (t.ch m.1) B (two N) := by
  by_cases n : t.top m.1
  · obtain ⟨b, g, p, r, s, e⟩ := k
    obtain ⟨v, _, _, _, y⟩ := (h.2.2.1 _ b).txt
    simp only [txt, if_pos n] at y
    obtain ⟨par, S, l, a, d⟩ := client_sem (N := t.NN) (B := mix B) y (v ▸ h.2.1) (v ▸ regN h c) _ _ r s fun c d e => g _ ⟨c, d, e, rfl⟩
    obtain rfl : par = [] := have ⟨_, _, _, s, _⟩ := a; s.elim (·.2) fun n => absurd rfl n.1
    rw [kids, if_pos n]
    exact List.forall_mem_singleton.2 (j _ _ _ _ (dig_mix d) ((if_pos n).mp e) ▸ ⟨(nd c).1, _, v ▸ acc_mix a⟩)
  · exact fun N y => have ⟨a, p, b⟩ := (semM h k n c k.2.1).1 N y; ⟨a, p, acc_mix b⟩
theorem down {D} (j) (k : t.KnowN D) : t.Down j D := fun V => by
  obtain ⟨V', a, b, c⟩ := TShort.pool (A := fun y : Fin (t.n + 1) × Q × Q => (t.node y.1 ∧ t.lvl y.1 = j) ∧ t.PassN y.1 (prim t.π (· ∈ D)) (two y.2))
    (P := fun m => t.DecN D m ∧ t.Mid RealB m ∧ t.node m.1 ∧ t.lvl m.1 = j) (R := fun y l => ∃ m ∈ l, m.2.2 = y.2) (fun _ => 1)
    (fun y a => have ⟨W, u, v⟩ := k.2 _ _ a.1.1 a.2; ⟨[(_, W, _)], le_rfl, List.forall_mem_singleton.2 ⟨u, v, a.1⟩, fun _ s => ⟨_, s (.head _), rfl⟩⟩) (V.flatMap fun m => (t.kids m).map (t.ch m.1, ·))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at a
  refine ⟨V', ⟨a.trans ?_, b⟩, fun N ⟨m, u, v, w, y⟩ => c _ (List.Subset.refl _) (_, N) (List.mem_flatMap.2 ⟨m, u, List.mem_map_of_mem y⟩) ⟨v, kid_pass h k.1 w v.1 N y⟩⟩
  clear a c; induction V with
  | nil => rfl
  | cons m V i => have : (t.kids m).length ≤ 2 := (by unfold kids; split <;> simp); simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]; omega
theorem downB {D} (k : t.KnowH D) : t.DownB D := fun V => by
  refine (TShort.pool (A := fun m => t.bat (t.ch m.1) ∧ t.Mid (prim t.π (· ∈ D)) m) (R := fun m l => ∀ y, t.Cov (t.ch m.1) (t.rd m) y → t.tLanes.EvBase RealK l y) _ (fun m r => ?_) V).imp
    fun L a => ⟨⟨a.1, a.2.1⟩, fun y ⟨m, u, v, w, c⟩ => a.2.2 _ (List.Subset.refl _) m u ⟨v, w⟩ y c⟩
  obtain ⟨b, tv, p, z, a⟩ := (semB h r.2 r.1 r.2.2.1).2.1
  obtain ⟨f, d, g⟩ := k.2 _ _ ⟨b, tv, p, z, acc_mix a⟩
  refine ⟨(List.range _).map fun J => ((t.la (t.ch m.1) (J % (t.vk (t.ch m.1)).ni), item (t.rd m) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨_, f, J, d, rfl⟩, ?_⟩
  rintro l s _ ⟨J, n, rfl⟩; exact ⟨(g J n).1, _, s (List.mem_map_of_mem (List.mem_range.2 (by omega))), (g J n).2⟩
theorem glue : ∀ j (V : List t.Mu), (∀ m ∈ V, t.Mid RealB m ∧ t.node m.1 ∧ t.lvl m.1 = j) → t.After j V fun V0 A => ∀ m ∈ V, t.Tree (t.Cs A) (t.EvB RealB V0) j m.2.2
  | 0, U, y => fun w u => by
    obtain ⟨r, n, l⟩ := y w u
    have o := (if_neg (nd n).2).mp (h.2.2.1 _ r.1).lnk; unfold Lnk at o; split at o; swap; omega
    obtain ⟨s, -, g⟩ := semB h (C := t.Cs U) r ‹_› fun g z => ⟨(ite_self _).mp (r.2.1 g z), w, u, z⟩
    refine ⟨_, g, List.forall_mem_map.2 fun i v => ?_⟩; have := List.mem_range.1 v
    exact ⟨⟨w, u, ‹_›, r, 2 * i, by omega, by rw [o.2.1, Nat.mul_mod_right, o.2.2.1]; rfl⟩, w, u, ‹_›, r, 2 * i + 1, by omega, by rw [o.2.1, Nat.mul_add_mod, Nat.one_mod_eq_one.2 (by omega), o.2.2.2]; rfl⟩
  | j + 1, U, y => (walk_of (glue j) U).mono fun V0 A i w u => by
    obtain ⟨r, n, l⟩ := y w u
    have o := (if_neg (nd n).2).mp (h.2.2.1 _ r.1).lnk; unfold Lnk at o; split at o; omega
    have s := fun N (v : N ∈ t.kids w) => (i N ⟨w, u, ⟨o.1, by omega⟩, r, v⟩).mono (C' := t.Cs (U ++ A)) (fun g z => ⟨z.1, z.2.imp fun _ z => ⟨List.mem_append_right _ z.1, z.2⟩⟩) fun _ => id
    rw [kids, if_neg (nd n).2] at s
    exact ⟨_, _, (semM h r (nd n).2 o.1 fun g z => ⟨(ite_self _).mp (r.2.1 g z), w, List.mem_append_left _ u, z⟩).2, s _ (.head _), s _ (.tail _ (.head _))⟩
/-- Down the ranks: a statement with a parent in clear is a tree of merges over bases, on the true calls of the decoded clients -/
theorem walk (j V) : t.Walk j V fun V0 A => ∀ N, t.Ev j RealB V N → t.Tree (t.Cs A) (t.EvB RealB V0) j N := walk_of (glue h j) V
omit h
variable (t x)
noncomputable def pW : IOP (List TowerField.K) (NF.Cell0 1024) (List TowerField.K) O := if ¬ t.bat x ∧ t.top x then VQ (coin0 1024) dK0 (t.f x) (t.P x) (t.tb (t.f x)) (t.q x) (t.f x).lv.tail (t.lv x).1 (t.lv x).2 else .rej
/-- a block stamp: the wrap's format, one statement of level R a client -/
abbrev St := Fin (t.n + 1) × List (Q × Q)
/-- the statement that the verifier computes -/
def stm (y : t.St) : List Q := wds ((List.range (2 ^ (t.f y.1).gg)).map fun j => digR (t.rk (t.ch y.1)) (two (y.2.getD j (0, 0))))
def ΦW (T : List (Tab (List TowerField.K))) (o : O) : Prop := ∀ l, words dK0 (t.f x) o.1 = t.stm (x, l) → ∀ j < 2 ^ (t.f x).gg, t.Mid RealB (x, t.cl x T o j, l.getD j (0, 0))
/-- The block check -/
def PassW (B : Rows.In × Rows.Out → Prop) (y : t.St) : Prop := t.top y.1 ∧ y.2.length = 2 ^ (t.f y.1).gg ∧ t.PassN y.1 B (t.stm y)
def DecW (D : t.toBt.Lg) (m : t.Mu) : Prop := ∃ tr o j, t.NN.fmt.Acc (· ∈ D) m.1 (t.NN.ver t.pW m.1) [] tr o ∧ m.2.1 = t.cl m.1 (t.NN.fmt.tabs (· ∈ D) m.1 tr) o j
def GotW (D : t.toBt.Lg) (U : List t.St) (V : List t.Mu) : Prop := V.length ≤ (U.map (·.2.length)).sum ∧ ∀ m ∈ V, t.DecW D m ∧ ∃ y ∈ U, m.2.2 ∈ y.2
def DownW (D : t.toBt.Lg) : Prop := ∀ U : List t.St, ∃ V, t.GotW D U V ∧ ∀ y ∈ U, t.PassW (prim t.π (· ∈ D)) y → ∀ N ∈ y.2, t.Ev t.R RealB V N
/-- wraps are checked in the nodes' layout -/
def OkW : Prop := t.Ok ∧ ∀ x, ¬ t.bat x → t.top x → t.OkV x
variable {t x}
include h
theorem safeW {Cell} [Fintype Cell] (c : Coin Cell) (n : 4096 ≤ c.n) (b : ¬ t.bat x ∧ t.top x) : let f := t.f x
    (VQ c dK0 f (t.P x) (t.tb f) (t.q x) f.lv.tail (t.lv x).1 (t.lv x).2).Safe (1 / 2 ^ 132) (fun T o => ∀ l, words dK0 f o.1 = t.stm (x, l) → ∀ j < 2 ^ f.gg,
      t.Mid RealB (x, (kl f).cl ((c.core f.X dK0 ((kl f).sys (t.P x)) (f.LN + 10) (lv0 c dK0 f (t.q x) (t.lv x).1) (lvs c dK0 f 1 f.lv.tail (t.lv x).2)).X T o) j, l.getD j (0, 0))) [] := by
  have o := h.2.2.1 x b.1; obtain ⟨⟨n0, n1, n2, n3, -⟩, n4, -, n5, -⟩ := o.num
  refine IOP.Safe.mono (eps n0) (fun T a _ y l e j u => rows_mid b.1 (y.2 j u) ((if_pos b.2).mpr ?_)) (safeQ dK0 ((if_pos b.2).mp (o.good _)) n (TL.tabs n1))
  rw [show [pubV (t.f x) (words dK0 (t.f x) a.1) j 1, pubV (t.f x) (words dK0 (t.f x) a.1) j 2] = dgs (words dK0 (t.f x) a.1) j by simp [pubV, n2, n3, dgs, Nat.mul_comm], e, stm, dgs_wds u]
  exact dig_real ⟨two_pos, by simp [two], by omega⟩
theorem ev_top {V l W j} (b : t.top x) (u : j < List.length l) (m : (x, W, l.getD j (0, 0)) ∈ V) (k : t.Mid RealB (x, W, l.getD j (0, 0))) : t.Ev t.R RealB V l[j] :=
  ⟨_, m, (if_pos b).mp (h.2.2.1 x k.1).lnk, k, by simp [kids, b, u]⟩
omit h
theorem downW (h : t.OkW) {D : t.toBt.Lg} {F : Rows.In → BlakeCipher.Cell t.π} (g : ∀ e ∈ D, F e.1 = e.2) (k : t.NN.Know t.pW t.ΦW D) : t.DownW D := fun U => by
  refine (TShort.pool (A := fun y => y ∈ U ∧ t.PassW (prim t.π (· ∈ D)) y) (R := fun y l => ∀ N ∈ y.2, t.Ev t.R RealB l N) _ (fun y a => ?_) U).imp fun V a => ⟨⟨a.1, a.2.1⟩, fun y u p => a.2.2 _ (List.Subset.refl _) y u ⟨u, p⟩⟩
  obtain ⟨x, l⟩ := y; obtain ⟨q, b, n, a⟩ := a; have v := h.2 x a.1 b; have o := h.1.2.2.1 x a.1
  obtain ⟨ρ, y, i⟩ := v.hi (fnl g) a; have s := v.shp
  simp only [ref, shq, if_pos (show t.top x from b), Bt.shp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at i s
  obtain ⟨w, m⟩ : ∃ w, .stm 1 w (t.f x).ns ∈ (t.f x).ref := by obtain ⟨i, m, k⟩ := s.2; cases i <;> simp at k; exact ⟨_, k.1 ▸ k.2 ▸ m⟩
  obtain ⟨r, c⟩ := runQ (cx0 1024 t.tv ρ y) ((if_pos b).mp (o.good _)) (TL.tabs o.num.1.2.1)
  obtain ⟨tr, e, f⟩ := k x (y, r) (by rw [pW, if_pos ⟨a.1, b⟩]; exact run_ex (cx0_std 1024 _ _ _) c (fun _ _ _ _ m => of_decide_eq_true (s.1 _ m)) _ _ _ _ _ i)
  refine ⟨(List.range l.length).map fun j => (x, t.cl x (t.NN.fmt.tabs (· ∈ D) x tr) (y, r) j, l.getD j (0, 0)), by simp, List.forall_mem_map.2 fun j u => ⟨⟨tr, _, j, e, rfl⟩, _, q, by simp [List.mem_range.1 u]⟩, fun V s N z => ?_⟩
  obtain ⟨j, u, rfl⟩ := List.getElem_of_mem z
  exact ev_top h.1 b u (s (List.mem_map_of_mem (List.mem_range.2 u))) (f l (stm_of i m) j (n ▸ u))
/-- The ladder. The wrap (a slice of BLAKE3's cipher, or a random function); each rank; the batch; the leaves. -/
theorem ladder (h : t.OkW) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) : let I := ideal t.π (TL.hJ h.1.1); let b := NF.b1 (1 / 2 ^ 132) (5 / 6) Q
    (∀ A : OP _ _ β, (∀ ω, (A.calls (I.ans ω)).length ≤ Q) → I.Pr (fun ω => ¬ t.DownW (I.log ω A ∅)) ≤ b ∧ I.Pr (fun ω => ¬ ∀ j, t.Down j (I.log ω A ∅)) ≤ b ∧ I.Pr (fun ω => ¬ t.DownB (I.log ω A ∅)) ≤ b) ∧
    (∀ A : OP _ _ β, (∀ ω, (A.calls ((idealG t.π).ans ω)).length ≤ Q) → (idealG t.π).Pr (fun ω => ¬ t.DownW ((idealG t.π).log ω A ∅)) ≤ b) ∧
    ∀ (A : OP _ _ β) (Z : Finset FamilyFormats.St) (g : FamilyFormats.St → FamilyFormats.St), (∀ j < t.nL, ∀ z ∈ Z, FamilyFormats.kind (t.lf j).κ z = 0 ∨ 4 < FamilyFormats.kind (t.lf j).κ z) → Z.card ≤ Q → (∀ P, (A.calls (SliceQuantum.pair P)).length ≤ Q) →
      PrP (fun P => ∀ z ∈ Z, P z = g z) (fun P => ¬ TLanes.DownP (t := t.tLanes) h.1.1 ⟨β, A, Z, P⟩) ≤ t.nL * NF.b1 (1 / 2 ^ 132) (1 / 2) (Z.card + Q) := by
  have s : ∀ x, (t.pW x).Safe (1 / 2 ^ 132) (t.ΦW x) [] := fun x => by unfold pW; split; exacts [safeW h.1 _ (by show 4096 ≤ 1 + 4 * 1024; omega) ‹_›, trivial]
  have g := nf_tagged t.fd t.inj id Function.injective_id t.ro t.tbl h.1.1.1.1.2
  exact ⟨fun A a => ⟨(Ideal.Pr_mono _ fun ω => mt (downW h (Ideal.log_gr _ ω _ _ fun _ m => (Finset.notMem_empty _ m).elim))).trans (NF.knowC' g s (by norm_num) (c0 h.1) q0 _ A a),
      (Ideal.Pr_mono _ fun _ => mt fun k j => down h.1 j k).trans (stepN h.1 q0 A a), (Ideal.Pr_mono _ fun _ => mt (downB h.1)).trans (TL.stepH h.1.1 q0 A a)⟩,
    fun A a => (Ideal.Pr_mono _ fun ω => mt (downW h (Ideal.log_gr _ ω _ _ fun _ m => (Finset.notMem_empty _ m).elim))).trans (NF.knowG' g s (by norm_num) (c0 h.1) q0 A a),
    fun A Z g z c a => TLanes.stepP (t := t.tLanes) _ A Z g z (by omega) a⟩
/-- below the ranks: the batch step, the leaf step; k gets the decoded witnesses -/
def Floor (h : t.Ok) (V : List t.Mu) (k : List (ℕ × (ℕ → TowerField.K)) → Prop) : Prop := ∀ D, t.DownB D → t.Held D V → ∃ L, t.GotB D V L ∧
  ∀ D0, TLanes.DownP (t := t.tLanes) h.1 D0 → (∀ y, t.tLanes.EvBase RealK L y → t.tLanes.EvBase D0.K L y) → ∃ W, (W.length ≤ L.length ∧ ∀ w ∈ W, TLanes.DecQ (t := t.tLanes) h.1 D0 w) ∧ k W
theorem Floor.mono {h : t.Ok} {V} {k k' : List (ℕ × (ℕ → TowerField.K)) → Prop} (i : ∀ a, k a → k' a) (f : Floor h V k) : Floor h V k' :=
  fun D a b => (f D a b).imp fun _ y => ⟨y.1, fun D a b => (y.2 D a b).imp fun _ y => ⟨y.1, i _ y.2⟩⟩
theorem floor (h : t.Ok) (V) : Floor h V fun W => ∀ C j N, t.Tree C (t.EvB RealB V) j N → t.Tree C (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) j N :=
  fun _ d1 e1 => (d1 V).imp fun L b => ⟨b.1, fun _ d0 e0 => (d0 L).imp fun _ c => ⟨c.1, fun _ _ _ => Tree.mono (fun _ => id) fun y ⟨m, r, s, w, z⟩ => c.2 y (e0 y (b.2 y ⟨m, r, s, e1 m r w, z⟩))⟩⟩
/-- below any wrap -/
theorem below (h : t.Ok) (V) : t.Walk t.R V fun V0 A => Floor h V0 fun W => ∀ N, t.Ev t.R RealB V N → t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R N :=
  (walk h _ V).mono fun V0 _ k => (floor h V0).mono fun _ f N e => f _ _ _ (k N e)
/-- The tower. Each step's decoded evidence passes on true calls. The heuristic, once a step: the whole log of the run so far (attacker, extractors, checks) on the next slice is good; ladder bounds this for an ideal primitive. -/
theorem tower (h : t.Ok) {D} (d : t.DownW D) (U : List t.St) : ∃ V, t.GotW D U V ∧ t.Walk t.R V fun V0 A => Floor h V0 fun W =>
    ∀ y ∈ U, t.PassW (prim t.π (· ∈ D)) y → ∀ N ∈ y.2, t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R N :=
  (d U).imp fun V a => ⟨a.1, (below h V).mono fun _ _ k => k.mono fun _ k y u p N v => k N (a.2 y u p N v)⟩
/-- No node or wrap holds its own oracle: the middle check reads B only at the child's rank (the theorem does not cover cells or the hidden child) -/
theorem mid_low (h : t.Ok) {B C m} (k : ∀ g : Rows.In × Rows.Out, g.1.ct.d = LF → rkOf g.1.ct = t.rk (t.ch m.1) → B g → C g) (a : t.Mid B m) : t.rk (t.ch m.1) < t.rk m.1 ∧ t.Mid C m := by
  obtain ⟨b, g, p, r, s, e⟩ := a; obtain ⟨-, n0, -, n1, n2⟩ := (h.2.2.1 _ b).num
  refine ⟨n1, b, fun y z => ?_, p, r, s, ?_⟩
  · have := g y z; obtain ⟨c, d, e, rfl⟩ := z; unfold mix at this ⊢; split_ifs at this ⊢ with q; exacts [k _ q (n2 d (Array.mem_toList_iff.2 (Array.mem_of_getElem? e)) q) this, this]
  · split_ifs at e ⊢; swap; exact e
    refine ⟨e.1, ?_, e.2.2⟩
    have := e.2.1; generalize ((fl (two m.2.2)).length + 7) / 8 = n at this ⊢; generalize ivD (two m.2.2).length = v, fl (two m.2.2) = w at this ⊢
    induction n generalizing v w with
    | zero => cases this; exact .ret
    | succ n i => cases this with | ask a b => exact .ask (k _ rfl (by simp only [rkOf]; rw [ctr_nat (by omega) (by omega) (by omega)]; omega) a) (i _ _ b)
/-! the test -/
variable (t x) {σ τ ρ : Type}
instance : Decidable (t.Num x) := have := List.decidableBAll (fun d : Rows.D => d.d = LF → rkOf d = t.rk (t.ch x)) (t.P x).ct.toList; by unfold Num; infer_instance
instance : Decidable (t.Lnk x) := by unfold Lnk; infer_instance
def pre : TL := { t.toTL with vk := fun x => if t.bat x then t.vk x else { t.vk x with f := nP (t.P x) (t.f x) } }
def norm : TU := { t with toTL := t.pre.norm }
variable (b : AdB (t.n + 1)) (A : Fin (t.n + 1) → Adv σ × σ) (row : Fin (t.n + 1) → ℕ → ℕ → ℕ)
def n1 : Bool := let y := A x; t.txt x y.1 y.2
def n2 : Bool := let r := t.ref x; agree t.VT b.vid 999999 b.ptr (b.V x r) (t.ns x) 1024 0 (t.body x) r && (t.shq x r && t.tg x r) && ((after (t.body x)).isEmpty && okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false)
def n3 : Bool := let f := t.f x; let m := t.ms x; (sides f (t.P x)).all id && decide (t.Num x) &&
  if t.top x then lvB f (t.lv x) && decide (t.node (t.ch x) ∧ t.lvl (t.ch x) = t.R) else decide (t.Lnk x ∧ 2 ≤ f.lv.length ∧ BotM f (t.q x) (t.q1 x) (f.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2) &&
    ((if m.cs then MaskedSides.sides else MaskedSides.sides0) f (t.P x) m.po m.lw m.lp m.ui m.rl (row x)).all id
def parts : List (Unit → Bool) := (fun _ => bitOk t.VT t.bv) :: (List.finRange (t.n + 1)).flatMap fun x => [fun _ => t.bat x || t.n1 x A, fun _ => t.bat x || t.n2 x b, fun _ => t.bat x || t.n3 x row]
/-- The test of the whole tower above the cells -/
def ok (a : ℕ → AdL τ ρ) : Bool := tasks (t.pre.norm.parts b a ++ t.norm.parts b A row)
variable {t x b A row}
attribute [local irreducible] ReferenceVerifier.agree Tag.tagK okH ref shq in
theorem okV_of (h : t.n2 x b = true) : t.OkV x := by
  simp only [n2, Bool.and_eq_true] at h; exact ⟨h.2, ⟨_, _, _, _, h.1.1⟩, h.1.2.1, _, _, h.1.2.2⟩
attribute [local irreducible] txt lvB sides MaskedSides.sides MaskedSides.sides0 BotM Num Lnk in
theorem okP_of {x : Fin (t.norm.n + 1)} (n : ¬ t.norm.bat x) (a0 : t.norm.n1 x A = true) (h : t.norm.n3 x row = true) : t.norm.OkP x := by
  have e : t.norm.f x = nF (nP (t.P x) (t.f x)) := congrArg (fun k : Vk => nF k.f) (if_neg n)
  have p : t.norm.P x = { t.P x with view := t.VT } := by rw [Nt.P, e]; rfl
  have c : (t.norm.f x).cls = ((t.norm.P x).cls.getD · 0) ∧ (t.norm.f x).ct = ctOf (t.norm.P x) ∧ (t.norm.f x).CB = cbQ ∧ ∀ i < 4, lcQ.TH i = (t.norm.f x).th i ∧ lcQ.RV i = (t.norm.f x).v i := by rw [p, e]; exact ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  clear e p; simp only [n3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  refine ⟨fun TB => ?_, a2, ?_, rfl, _, _, _, a0⟩ <;> split <;> simp only [*, if_true, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at a3
  · exact good_of_sides _ a1 c.1 c.2.1 (lv_of a3.1) c.2.2
  · obtain ⟨⟨-, l, a3⟩, a4⟩ := a3
    have l : (t.norm.f x).lv = t.norm.q x :: t.norm.q1 x :: (t.norm.f x).lv.drop 2 := by
      revert l; unfold Bt.q q1 Nt.f; rcases (t.norm.vk x).f.lv with _ | ⟨_, _ | _⟩ <;> simp
    unfold GoodN; cases k : (t.norm.ms x).cs <;> simp only [k, if_true, Bool.false_eq_true, if_false] at a4 ⊢
    · have := goodV0 TB a1 c.1 c.2.1 c.2.2.1 a3 a4; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, l⟩
    · have := goodV TB a1 c.1 c.2.1 c.2.2.1 a3 a4; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, l⟩
  · exact a3.2
  · exact a3.1.1
attribute [local irreducible] n1 n2 n3 in
theorem parts_ok (o : t.norm.toTL.Ok) (h : ∀ f ∈ t.norm.parts b A row, f () = true) : t.norm.OkW := by
  simp only [parts, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true, Bool.or_eq_true] at h
  have v : ∀ x, ¬ t.norm.bat x → t.norm.OkV x := fun x n => okV_of ((h.2 x).2.1.resolve_left n)
  exact ⟨⟨o, h.1, fun x n => okP_of n ((h.2 x).1.resolve_left n) ((h.2 x).2.2.resolve_left n), fun x n => v x (nd n).1⟩, fun x n _ => v x n⟩
attribute [local irreducible] parts TL.parts in
theorem ok_of {a : ℕ → AdL τ ρ} (h : t.ok b A row a = true) : t.norm.OkW :=
  have k := List.forall_mem_append.1 (tasks_iff.1 h); parts_ok (TL.ok_of k.1) k.2
#print axioms ladder
#print axioms tower
#print axioms mid_low
#print axioms ok_of
end TU
end TowerProofs.SliceQuantum
