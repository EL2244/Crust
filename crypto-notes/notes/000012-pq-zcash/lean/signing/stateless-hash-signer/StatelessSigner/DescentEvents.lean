import StatelessSigner.SecurityGames
import StatelessSigner.RandomFunctionGame
/-! The forgery game for fixed functions over the abstract signer, and the four events of the descent. -/
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
/-- Further structure of the scheme (digests as wide as values). -/
structure Ext {Ad Sec Val Out : Type} (A : Abs Ad Sec Val Out) (Tw Γ : Type) where
  lift : Val → Out
  tr_lift : ∀ x, A.tr (lift x) = x
  hid_tr : ∀ V, A.hid (fun T => lift (A.tr (V T))) = A.hid V
  hit_tr : ∀ V T o, A.hit V T o → A.hit (fun T => lift (A.tr (V T))) T (lift (A.tr o))
  /- an address is a tweak and, at type 4, a counter word -/
  tw : Ad → Tw
  ctr : Ad → Γ
  adr : Tw → Γ → Ad
  zero : Γ
  is4 : Tw → Prop
  adr_tw : ∀ T, adr (tw T) (ctr T) = T
  tw_adr : ∀ τ γ, tw (adr τ γ) = τ
  ctr_not4 : ∀ T, ¬ is4 (tw T) → ctr T = zero
  kids_adr : ∀ τ γ γ', A.kids (adr τ γ) = A.kids (adr τ γ')
  kid_not4 : ∀ T T', .inl T' ∈ A.kids T → ¬ is4 (tw T')
  star : (Γ → Val) → Option Γ
  hit_not4 : ∀ V T o, ¬ is4 (tw T) → A.hit V T o → A.tr o = A.tr (V T)
  hit_4 : ∀ V T o, is4 (tw T) → A.hit V T o →
    ∃ g, star (fun γ => A.tr (V (adr (tw T) γ))) = some g ∧ A.tr o = A.tr (V (adr (tw T) g))
  leaf_not4 : ∀ s, A.isF s → ¬ is4 (tw (A.leaf s))
  /- chains are named by their starts; positions are 0..w -/
  w : ℕ
  cadr : Sec → ℕ → Ad
  ch : Ad → Option (Sec × ℕ)
  dgt : (Ad → Out) → Sec → ℕ
  ch_iff : ∀ T c p, ch T = some (c, p) ↔ ¬ A.isF c ∧ p < w ∧ T = cadr c p
  ch_not4 : ∀ T x, ch T = some x → ¬ is4 (tw T)
  kids_ch : ∀ T c p, ch T = some (c, p) →
    A.kids T = [if p + 1 < w then .inl (cadr c (p + 1)) else .inr c]
  kids_nch : ∀ T, ch T = none → (∀ T' c p, .inl T' ∈ A.kids T → ch T' = some (c, p) → p = 0) ∧
    ∀ s, .inr s ∈ A.kids T → A.isF s
  top_nch : ch A.top = none
  hid_inl : ∀ V T, A.hid V (.inl T) ↔ ∃ c p, ch T = some (c, p) ∧ dgt V c < p
  hid_inr : ∀ V s, A.hid V (.inr s) ↔ A.isF s ∨ dgt V s < w
  rk : Ad → ℕ
  rk_kids : ∀ T T', .inl T' ∈ A.kids T → rk T' < rk T
  dgt_dep : ∀ V V' T c p, ch T = some (c, p) →
    (∀ T', ch T' = none → rk T' < rk T → V T' = V' T') → dgt V c = dgt V' c

inductive Qry (t : Ty) | pub (u : t.U) | sign (u : t.U) (o : t.O) (m : t.M) | corrupt (u : t.U)
inductive Ans (t : Ty)
  | pub (p : t.P) (vk : t.Out) (w : RandomFunctionGame.View t)
  | sig (p : t.P) (vk : t.Out) (w : RandomFunctionGame.View t) (r : t.R) (D : t.Out) | seed (s : t.Seed) | stop
abbrev Hist (t : Ty) := List (Qry t × Ans t)

/-- The fixed functions, the verifier with its trace (the trace property as a field), and an adversary. -/
structure Setup (t : Ty) (Tw Γ Sig C : Type) where
  A : Abs t.Ad t.Sec t.Val t.Out
  X : Ext A Tw Γ
  B11 : t.Seed → t.K × t.K × t.P
  B9 : t.K → t.Sec → t.Val
  B12 : t.K → t.O × t.M → t.R
  H : t.P → t.Ad → List t.Val → t.Out
  H8 : t.P × t.R × t.Out × t.M → t.Out
  vf : t.Out → t.M → Sig → Prop
  sp : Sig → t.P
  sr : Sig → t.R
  trc : t.Out → t.M → Sig → List (t.Ad × List t.Val)
  last : t.Out → t.M → Sig → List t.Val
  descent : ∀ p S m σ, vf (A.tab (H p) S A.top) m σ →
    (sp σ ≠ p ∧ H (sp σ) A.top (last (A.tab (H p) S A.top) m σ) = A.tab (H p) S A.top) ∨
    A.Desc (A.tab (H p) S) S (fun T M o => (T, M) ∈ trc (A.tab (H p) S A.top) m σ ∧ H p T M = o)
      (H8 (p, sr σ, A.tab (H p) S A.top, m))
  s0 : t.Sec
  s0_F : A.isF s0
  adv : C → Hist t → Qry t
  out : C → Hist t → t.U × t.M × Sig
  n : ℕ

/-- What the oracles of one key read: parameter, table of n-bit values, secrets, randomisers. -/
structure Mat (t : Ty) where
  p : t.P
  W : t.Ad → t.Val
  S : t.Sec → t.Val
  R : t.O × t.M → t.R

namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C)
/-- Th at an address. -/
def th (p : t.P) (T : t.Ad) (M : List t.Val) : t.Val := Z.A.tr (Z.H p T M)
/-- The collection Th: tweak, and message with counter word. -/
def Th (p : t.P) (τ : Tw) (M : List t.Val × Γ) : t.Val := Z.th p (Z.X.adr τ M.2) M.1
/-- The pairs whose length fits the type. -/
def fits (τ : Tw) (M : List t.Val × Γ) : Prop :=
  M.1.length = (Z.A.kids (Z.X.adr τ M.2)).length ∧ (¬ Z.X.is4 τ → M.2 = Z.X.zero)
/-- Messages of the member F. -/
def emb (x : t.Val) : List t.Val × Γ := ([x], Z.X.zero)
def V (W : t.Ad → t.Val) : t.Ad → t.Out := fun T => Z.X.lift (W T)
def msg (W : t.Ad → t.Val) (S : t.Sec → t.Val) (T : t.Ad) := Z.A.msg (Z.V W) S T
def tb (p : t.P) (S : t.Sec → t.Val) : t.Ad → t.Val := fun T => Z.A.tr (Z.A.tab (Z.H p) S T)
def vk (κ : Mat t) : t.Out := Z.H κ.p Z.A.top (Z.msg κ.W κ.S Z.A.top)
def dg (κ : Mat t) (r : t.R) (m : t.M) : t.Out := Z.H8 (κ.p, r, Z.vk κ, m)
def mat (p : t.P) (S : t.Sec → t.Val) (R : t.O × t.M → t.R) : Mat t := ⟨p, Z.tb p S, S, R⟩
def mat1 (k : t.K × t.K × t.P) : Mat t := Z.mat k.2.2 (Z.B9 k.1) (Z.B12 k.2.1)
noncomputable def aPub (κ : Mat t) : Ans t := .pub κ.p (Z.vk κ) (Z.A.view (Z.V κ.W) κ.S ∅)
noncomputable def aSig (κ : Mat t) (r : t.R) (m : t.M) : Ans t :=
  .sig κ.p (Z.vk κ) (Z.A.view (Z.V κ.W) κ.S (Z.A.sel (Z.dg κ r m))) r (Z.dg κ r m)
/-- The real oracles: all public values go with each answer. -/
noncomputable def real (sd : t.U → t.Seed) : Qry t → Ans t
  | .pub u => Z.aPub (Z.mat1 (Z.B11 (sd u)))
  | .sign u o m => Z.aSig (Z.mat1 (Z.B11 (sd u))) ((Z.mat1 (Z.B11 (sd u))).R (o, m)) m
  | .corrupt u => .seed (sd u)
/-- Coins of a run: the adversary's and all seeds. -/
abbrev Co (t : Ty) (C : Type) := C × (t.U → t.Seed)
noncomputable def hist (c : Co t C) : Hist t := run (Z.adv c.1) (fun _ => Z.real c.2) Z.n
def Fresh (θ : Hist t) (u : t.U) (m : t.M) : Prop :=
  ¬ asked θ (.corrupt u) ∧ ∀ o, ¬ asked θ (.sign u o m)
/-- The forgery event. -/
def Win (c : Co t C) : Prop :=
  let f := Z.out c.1 (Z.hist c)
  Z.vf (Z.vk (Z.mat1 (Z.B11 (c.2 f.1)))) f.2.1 f.2.2 ∧ Fresh (Z.hist c) f.1 f.2.1

variable (u : t.U)
/-- Key u runs on the given material and is never opened; the others run from their seeds. -/
noncomputable def ansU (sd : t.U → t.Seed) (κ : Mat t) : Qry t → Ans t
  | .pub v => if v = u then Z.aPub κ else Z.real sd (.pub v)
  | .sign v o m => if v = u then Z.aSig κ (κ.R (o, m)) m else Z.real sd (.sign v o m)
  | .corrupt v => if v = u then .stop else .seed (sd v)
noncomputable def hU (c : Co t C) (κ : Mat t) : Hist t := run (Z.adv c.1) (fun _ => Z.ansU u c.2 κ) Z.n
noncomputable def fm (c : Co t C) (κ : Mat t) : t.M := (Z.out c.1 (Z.hU u c κ)).2.1
noncomputable def fs (c : Co t C) (κ : Mat t) : Sig := (Z.out c.1 (Z.hU u c κ)).2.2
noncomputable def tr (c : Co t C) (κ : Mat t) := Z.trc (Z.vk κ) (Z.fm u c κ) (Z.fs u c κ)
def opened (c : Co t C) (κ : Mat t) (s : t.Sec) : Prop :=
  ∃ o m, asked (Z.hU u c κ) (.sign u o m) ∧ s ∈ Z.A.sel (Z.dg κ (κ.R (o, m)) m)
def meets (κ : Mat t) (e : t.Ad × List t.Val) : Prop :=
  Z.A.hit (Z.V κ.W) e.1 (Z.X.lift (Z.th κ.p e.1 e.2))
def isHit (κ : Mat t) (e : t.Ad × List t.Val) : Prop :=
  Z.meets κ e ∧ e.2.length = (Z.A.kids e.1).length ∧ e.2 ≠ Z.msg κ.W κ.S e.1
def Hit (c : Co t C) (κ : Mat t) : Prop := ∃ e ∈ Z.tr u c κ, Z.isHit κ e
def Cover (c : Co t C) (κ : Mat t) : Prop :=
  (∀ o, ¬ asked (Z.hU u c κ) (.sign u o (Z.fm u c κ))) ∧
    ∀ s ∈ Z.A.sel (Z.dg κ (Z.sr (Z.fs u c κ)) (Z.fm u c κ)), Z.opened u c κ s
abbrev Trc (t : Ty) := List (t.Ad × List t.Val)
/-- The first entry of a list with a property. -/
noncomputable def pick {α : Type} (l : List α) (E : α → Prop) : Option α := l.find? fun x => decide (E x)
theorem pick_spec {α : Type} {l} {E : α → Prop} {x : α} (h : pick l E = some x) : E x := by
  simpa using List.find?_some h
theorem pick_some {α : Type} {l} {E : α → Prop} (h : ∃ x ∈ l, E x) : ∃ x, pick l E = some x := by
  rw [← Option.isSome_iff_exists]; simpa [pick] using h
def chainAt (l : Trc t) (p : t.P) (W : t.Ad → t.Val) (x : t.Ad × t.Val) : Prop :=
  (x.1, [x.2]) ∈ l ∧ Z.th p x.1 [x.2] = W x.1 ∧ Z.A.chainEdge (Z.V W) x.1
def leafAt (l : Trc t) (op : t.Sec → Prop) (p : t.P) (W : t.Ad → t.Val) (x : t.Sec × t.Val) : Prop :=
  Z.A.isF x.1 ∧ ¬ op x.1 ∧ (Z.A.leaf x.1, [x.2]) ∈ l ∧ Z.th p (Z.A.leaf x.1) [x.2] = W (Z.A.leaf x.1)
noncomputable def pickC (l : Trc t) (p : t.P) (W : t.Ad → t.Val) :=
  pick (l.filterMap fun e => e.2.head?.map fun z => (e.1, z)) (Z.chainAt l p W)
/-- The first edge at a leaf in the trace; it reads public values and the opened set only. -/
noncomputable def pickL (l : Trc t) (op : t.Sec → Prop) (p : t.P) (W : t.Ad → t.Val) :=
  pick (l.filterMap fun e => match Z.A.kids e.1, e.2 with
    | [.inr s], [z] => some (s, z)
    | _, _ => none) (Z.leafAt l op p W)
theorem pickC_some {l p W} (h : ∃ x, Z.chainAt l p W x) : ∃ x, Z.pickC l p W = some x :=
  pick_some (h.imp fun _ g => ⟨List.mem_filterMap.2 ⟨_, g.1, rfl⟩, g⟩)
theorem pickL_some {l op p W} (h : ∃ x, Z.leafAt l op p W x) : ∃ x, Z.pickL l op p W = some x :=
  pick_some (h.imp fun _ g => ⟨List.mem_filterMap.2 ⟨_, g.2.2.1, by simp [Z.A.leaf_kids _ g.1]⟩, g⟩)
def ChainE (c : Co t C) (κ : Mat t) : Prop := ∃ x, Z.chainAt (Z.tr u c κ) κ.p κ.W x
def LeafEq (c : Co t C) (κ : Mat t) : Prop :=
  ∃ x, Z.pickL (Z.tr u c κ) (Z.opened u c κ) κ.p κ.W = some x ∧ x.2 = κ.S x.1

theorem cell_V (W S) (T : t.Ad) : Z.A.cell (Z.V W) S (.inl T) = W T := Z.X.tr_lift _
theorem msg_tb (p S T) : Z.msg (Z.tb p S) S T = Z.A.msg (Z.A.tab (Z.H p) S) S T := by
  apply Graph.msg_congr; rintro (c | c) _
  · exact Z.cell_V _ _ _
  · rfl
theorem tb_eq (p S T) : Z.tb p S T = Z.th p T (Z.msg (Z.tb p S) S T) := by
  rw [msg_tb, tb, Graph.tab_eq]; rfl
theorem vk_mat (p S R) : Z.vk (Z.mat p S R) = Z.A.tab (Z.H p) S Z.A.top := by
  rw [Graph.tab_eq, ← msg_tb]; rfl
theorem tb_unique {p S W} (h : ∀ T, W T = Z.th p T (Z.msg W S T)) : Z.tb p S = W := by
  funext T
  induction' hr : Z.A.rank T using Nat.strong_induction_on with r ih generalizing T
  rw [tb_eq, h T]; congr 1
  apply Graph.msg_congr
  rintro (c | c) hc
  · rw [cell_V, cell_V, ih _ (hr ▸ Z.A.rank_lt _ _ hc) c rfl]
  · rfl
theorem Th_adr (p T M) : Z.Th p (Z.X.tw T) (M, Z.X.ctr T) = Z.th p T M := by rw [Th, Z.X.adr_tw]
theorem adr_zero {T} (h : ¬ Z.X.is4 (Z.X.tw T)) : Z.X.adr (Z.X.tw T) Z.X.zero = T := by
  rw [← Z.X.ctr_not4 T h, Z.X.adr_tw]
theorem Th_emb (p) {T} (h : ¬ Z.X.is4 (Z.X.tw T)) (x) : Z.Th p (Z.X.tw T) (Z.emb x) = Z.th p T [x] := by
  simp only [Th, emb, Z.adr_zero h]
theorem tw_inj {T T'} (h : ¬ Z.X.is4 (Z.X.tw T)) (e : Z.X.tw T = Z.X.tw T') : T = T' := by
  rw [← Z.adr_zero h, e, Z.adr_zero (e ▸ h)]
theorem msg_leaf (W S) {s} (h : Z.A.isF s) : Z.msg W S (Z.A.leaf s) = [S s] := by
  simp [msg, Graph.msg, Z.A.leaf_kids s h, Graph.cell]

/-- The descent splits into the four events. -/
theorem split (c : Co t C) (p S R) (hf : ∀ o, ¬ asked (Z.hU u c (Z.mat p S R)) (.sign u o (Z.fm u c (Z.mat p S R))))
    (h : Z.A.Desc (Z.A.tab (Z.H p) S) S (fun T M o => (T, M) ∈ Z.tr u c (Z.mat p S R) ∧ Z.H p T M = o)
      (Z.dg (Z.mat p S R) (Z.sr (Z.fs u c (Z.mat p S R))) (Z.fm u c (Z.mat p S R)))) :
    Z.Hit u c (Z.mat p S R) ∨ Z.Cover u c (Z.mat p S R) ∨ Z.LeafEq u c (Z.mat p S R) ∨
      Z.ChainE u c (Z.mat p S R) := by
  have hh : Z.A.hid (Z.V (Z.tb p S)) = Z.A.hid (Z.A.tab (Z.H p) S) := Z.X.hid_tr _
  rcases h with ⟨T, M, o, ⟨h1, rfl⟩, h2, -, h3, h4⟩ | ⟨T, z, o, ⟨h1, rfl⟩, h2, h3⟩ | h
  · exact Or.inl ⟨(T, M), h1, Z.X.hit_tr _ _ _ h2, h3, by rwa [← msg_tb] at h4⟩
  · refine Or.inr (Or.inr (Or.inr ⟨(T, z), h1, ?_, ?_⟩))
    · obtain ⟨-, k, a, b, -⟩ := h3
      exact (Z.A.hit_edge _ _ _ _ a b).1 h2
    · unfold Abs.chainEdge at h3 ⊢; rw [← hh] at h3; exact h3
  · by_cases hc : Z.Cover u c (Z.mat p S R)
    · exact Or.inr (Or.inl hc)
    have : ∃ x, Z.leafAt (Z.tr u c (Z.mat p S R)) (Z.opened u c (Z.mat p S R)) p (Z.tb p S) x := by
      simp only [Cover, not_and, not_forall] at hc
      obtain ⟨s, hs, ho⟩ := hc hf
      obtain ⟨z, o, ⟨h1, rfl⟩, h2⟩ := h s hs
      have hF := Z.A.sel_F _ _ hs
      exact ⟨(s, z), hF, ho, h1, Z.X.hit_not4 _ _ _ (Z.X.leaf_not4 s hF) h2⟩
    obtain ⟨x, hx⟩ := Z.pickL_some this
    by_cases e : x.2 = S x.1
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, e⟩))
    obtain ⟨hF, -, h1, h2⟩ := pick_spec hx
    refine Or.inl ⟨_, h1, ?_, by simp [Z.A.leaf_kids _ hF], ?_⟩
    · refine (Z.A.hit_edge _ _ (.inr x.1) _ (by simp [Z.A.leaf_kids _ hF]) (Z.A.hid_F _ _ hF)).2 ?_
      simp only [V, Z.X.tr_lift]; exact h2
    · simp only [Z.msg_leaf _ _ hF]; simpa [mat] using e
end Setup
end HashSigs.MarkingChances
