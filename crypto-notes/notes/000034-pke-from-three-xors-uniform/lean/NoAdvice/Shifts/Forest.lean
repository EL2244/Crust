import NoAdvice.Shifts.Indices
import NoAdvice.Tools.GeneratorWords

/-! # The trees of generators

Every root is the value of a tree of quadratic generators on uniform leaves. The trees have constant depth, so their
values and their expansions are computed, and a root looks uniform by a constant number of hybrid arguments. These
are Lemmas 18.4(b), (c) and 18.5 of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
fold_notions

variable {α : Type} {e : α → Unif.Tree}

section Towers
variable {X N Pr Co : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (N a)] [∀ a, Coded (Pr a)]
  [∀ a, Fintype (Pr a)] [∀ a, Coded (Co a)] [∀ a, Fintype (Co a)]

/-- A tree of constant depth is expanded into a polynomial in its leaves. -/
theorem uPoly_tower {word : ∀ a, Co a → Option (Pr a × Fin 2)} (d : ℕ) {t : ∀ a, (Fin d → Co a) → Poly (X a) (N a)}
    (hZ : Unif.Listed e fun a => X a → F2) (hPr : Unif.Listed e Pr) (hw : PTime e word)
    (ht : UPoly (ext e fun a => Fin d → Co a) fun p => t p.1 p.2) :
    UPoly e fun a => Quadratic.tower (word a) d (t a) := by
  induction d generalizing α with
  | zero => exact ht.pull (fun a => ⟨a, Fin.elim0⟩) (PTime.ptree_ext (.pi_const fun i => i.elim0))
  | succ d ih =>
    have hCo := hw.listed
    have below := ih (e := ext e Co) (word := fun p => word p.1) (t := fun p β => t p.1 (Fin.cons p.2 β))
      (hZ.pull _ ptree_ext) (hPr.pull _ ptree_ext) hw.weaken
      (ht.pull (fun q : Σ p : (Σ a, Co a), Fin d → Co p.1 => ⟨q.1.1, Fin.cons q.1.2 q.2⟩) (by ptree))
    simp only [Quadratic.tower, Quadratic.value, Quadratic.total]
    ptime

theorem ptime_tower {word : ∀ a, Co a → Option (Pr a × Fin 2)} (d : ℕ) {t : ∀ a, (Fin d → Co a) → Table (X a)}
    (hZ : Unif.Listed e fun a => X a → F2) (hPr : Unif.Listed e Pr) (hw : PTime e word) (ht : PTime e t) :
    PTime e fun a => Quadratic.tower (word a) d (t a) :=
  ((uPoly_tower d (t := fun _ β => MvPolynomial.X β) hZ hPr hw (.var (hZ.pull _ ptree_ext) .var)).eval hZ
    ht.unlam).congr fun a => by simp only [Quadratic.map_tower, MvPolynomial.eval_X]

/-- A tree of secure generators looks uniform at its root. By induction all the subtrees are replaced by uniform
tables, and then the generator at the root. -/
theorem secure_tower [HasInput α] [∀ a, DecidableEq (X a)] {T : ∀ a, QTree (X a) (Pr a) (Co a)}
    {D : ∀ a, Finset (X a)} (d : ℕ) (hZ : Unif.Listed e fun a => X a → F2) (hPr : Unif.Listed e Pr)
    (hw : PTime e fun a => (T a).word)
    (hT : PTime (ext e fun a => List (Co a) × Co a) fun q => (T q.1).win q.2.1 q.2.2) (hD : PTime e D)
    (h : SecureQuadratic (ext e fun a => List (Co a)) (fun p => (T p.1).node p.2) fun _ => ∅) :
    Secure e (fun a => law fun t : ∀ β : Fin d → Co a, Bl (D a ∪ (T a).ta (.ofFn β)) =>
        Quadratic.tower (T a).word d fun β => (t β : Table (X a)))
      fun a => law fun t : Bl (D a) => (t : Table (X a)) := by
  simp only [fun a => Quadratic.law_windows (fun β : Fin d → Co a => D a ∪ (T a).ta (.ofFn β))
    (Quadratic.tower (T a).word d)]
  induction d generalizing α with
  | zero =>
    refine .of_eq fun a => ?_
    rw [← law_comp_zeroOn, ← law_comp (law_apply (K := fun _ : Fin 0 → Co a => Table (X a)) Fin.elim0)]
    simp [Quadratic.tower]
  | succ d ih =>
    have hCo := hw.listed
    have hX := listed_coordinates hZ
    have := (Unif.Listed.const (e := e) (Fin d)).fun_of_card_le hCo fun _ => le_rfl
    have first : PTime (ext e Co) fun p => (T p.1).win [] p.2 := by ptime
    have hT' : PTime (ext (ext e Co) fun p => List (Co p.1) × Co p.1) fun q => ((T q.1.1).sub q.1.2).win q.2.1 q.2.2 :=
      hT⟪fun q => ⟨q.1.1, q.1.2 :: q.2.1, q.2.2⟩⟫
    have subtrees := ih (e := ext e Co) (T := fun p => (T p.1).sub p.2) (hZ.pull _ ptree_ext) (hPr.pull _ ptree_ext)
      hw.weaken hT' (hD.weaken.union first)
      (Secure.pull h (e' := ext (ext e Co) fun p => List (Co p.1)) fun q => ⟨q.1.1, q.1.2 :: q.2⟩)
    have windows := ptime_ta (T := fun q : Σ p : (Σ a, Co a), List (Co p.1) => (T q.1.1).sub q.1.2)
      (hT'.pull _ (PTree.ext_map ptree_ext _)) .var
    have below := (Secure.pi (fun a γ (t : (Fin d → Co a) → Table (X a)) => Quadratic.tower (T a).word d fun β x =>
        t β (zeroOn (D a ∪ (T a).win [] γ ∪ ((T a).sub γ).ta (.ofFn β)) x))
      (fun a γ (t : Bl (D a ∪ (T a).win [] γ)) => (t : Table (X a))) subtrees hCo (by ptime) (by ptime)
      (by unfold zeroOn Finset.piecewise; ptime [ptime_tower]) (by ptime)).map (fun a => Quadratic.value (T a).word)
      (by simp only [Quadratic.value, Quadratic.total]; ptime)
    have root := SecureQuadratic.of_empty (q := fun a => (T a).node []) (Secure.pull h (e' := e) fun a => ⟨a, []⟩) hZ hD
    refine (below.trans root).congr (fun a => ?_) fun _ => rfl
    rw [← law_equiv (((Fin.consEquiv fun _ => Co a).symm.arrowCongr (.refl _)).trans (Equiv.curry ..))]
    exact law_congr fun t => by simp [Quadratic.tower, Finset.union_assoc, QTree.sub, Fin.consEquiv]

end Towers

namespace UEngine
variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] (h : UEngine e S) {ν : ∀ a, (S a).F.Node}
  {n : ∀ a, Shift.Node (S a).toSetting} {d : α → ℕ} {k : ∀ a, (S a).FKey} {f : ∀ a, (S a).P} {r : ∀ a, (S a).Rt}
include h

theorem exists_depth : ∃ d, ∀ a, (S a).depth = d :=
  let ⟨p, eq⟩ := h.ledger.setting.consts.fixed
  ⟨2 * p.R + 1, fun a => congrArg (2 * ·.R + 1) (congrFun eq a)⟩

@[ptime] theorem word {ρ : ∀ a, Role (S a).Ty} (hν : PTime e ν) (hρ : PTime e ρ) :
    UPoly e fun a => (S a).F.word (ν a) (ρ a) := by
  unfold Forest.word Forest.child; shift_time h

@[ptime] theorem opened (hν : PTime e ν) : UPoly e fun a => (S a).F.opened (ν a) := by
  unfold Forest.opened; shift_time h

theorem expand (hν : PTime e ν) (hd : PTime e d) (le : ∀ a, d a ≤ (S a).depth) :
    UPoly e fun a => (S a).F.expand (ν a) (d a) :=
  .of_bounded (f := fun a => (S a).F.expand (ν a)) hd (h.ledger.setting.low (2 * ·.R + 1) le) fun i =>
    uPoly_tower i h.points h.ledger.setting.types (.lam (by ptime) PTime.var.fst) (by shift_time h)

@[ptime] theorem sym (hn : PTime e n) : UPoly e fun a => (S a).sym (n a) := by unfold Ledger.sym; shift_time h

theorem ex (hn : PTime e n) (hd : PTime e d) (le : ∀ a, d a ≤ (S a).R) : UPoly e fun a => (S a).ex (n a) (d a) :=
  .dite (h.isRoot hn.fst) (h.restrict.expand hn.restrict hd.restrict fun p => (le p.1).trans (by
    show (S p.1).R ≤ 2 * (S p.1).R + 1; omega)) .zero

@[ptime] theorem toLeaves (hf : UPoly e f) : UPoly e fun a => (S a).toLeaves (f a) := by
  refine UPoly.aeval h.points ((h.weaken (ι := fun a => (S a).F.Node)).expand .var ?_ fun p => ?_) hf
  · dsimp only [Forest.cl, Ledger.F]
    ptimes
  · dsimp only
    split
    exacts [show (S p.1).R - 1 - _ ≤ 2 * (S p.1).R + 1 by omega, Nat.zero_le _]

theorem leaves : Unif.Listed e fun a => Fin (S a).depth → Role (S a).Ty × (S a).Cmp :=
  let ⟨_, eq⟩ := h.exists_depth
  Listed.pi_of_card_le (.fin h.ledger.setting.depth) (by ptime) fun a => ((Nat.card_fin _).trans (eq a)).le

theorem coins_key (hr : PTime e r) : Coins e fun a => (S a).F.Key (S a).depth (r a) := by
  have := h.leaves
  shift_time h

/-- The value of a node is computed from the key of its root. -/
theorem value_of_key (hν : PTime e ν) (hk : PTime e fun a => k a (ν a).1) :
    PTime e fun a => (S a).F.value (k a) (ν a) := by
  refine ((h.expand hν (h.ledger.setting.depth.subNat hν.snd.length) fun _ => Nat.sub_le ..).eval
    (val := fun a ν' => (S a).F.leaf (k a (ν a).1) ν'.2) h.points ?_).congr fun a => ?_
  · unfold Forest.leaf
    shift_time h
  · simp only [Forest.expand, Quadratic.map_tower, MvPolynomial.eval_X, Forest.value]

@[ptime] theorem value (hk : PTime e k) (hν : PTime e ν) : PTime e fun a => (S a).F.value (k a) (ν a) :=
  h.value_of_key hν (hk.app _ _ hν.fst)

@[ptime] theorem ev (hk : PTime e k) (hf : UPoly e f) : PTime e fun a => (S a).ev (k a) (f a) :=
  hf.eval h.points (h.weaken.value hk.weaken .var)

end UEngine

/-- The value of the root r under a key for r. -/
def rootValue (S : Engine) (r : S.Rt) (k : S.F.Key S.depth r) : S.Tb :=
  S.F.value (Function.update (fun _ _ => 0) r k) (r, [])

theorem value_root {S : Engine} (k : S.FKey) (r : S.Rt) : S.F.value k (r, []) = rootValue S r (k r) :=
  S.F.value_congr (Function.update_self ..).symm

variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] {r : ∀ a, (S a).Rt}

@[ptime] theorem UEngine.rootValue {k : ∀ a, (S a).F.Key (S a).depth (r a)} (h : UEngine e S) (hr : PTime e r)
    (hk : PTime e k) : PTime e fun a => Shifts.rootValue (S a) (r a) (k a) :=
  h.value_of_key (hr.pair .nil) (hk.congr fun _ => Function.update_self ..)

/-- **Every root looks uniform** among the tables that are blind to its window (Lemma 18.5). -/
theorem secure_root [HasInput α] (h : UEngine e S) (secure : SecureLaw e fun a => (S a).law) (hr : PTime e r) :
    Secure e (fun a => law (rootValue (S a) (r a)))
      fun a => law fun t : Bl ((S a).F.rootWin (r a)) => (t : (S a).Tb) := by
  obtain ⟨d, depth⟩ := h.exists_depth
  have setting := h.ledger.setting
  have forest : UForestAt e (fun a => (S a).F) r := ⟨setting.law.toUCutWindows, setting.rootCls hr.subtypeVal,
    h.ledger.rootCut hr.subtypeVal, h.weaken.ledger.node (hr.subtypeVal.weaken.pair .var), setting.srcs, setting.codes⟩
  have path := forest.pull _ (ptree_ext (e := e) (ι := fun a => (S a).Path))
  have nodes : SecureQuadratic (ext e fun a => (S a).Path) (fun p => ((S p.1).F.tree (r p.1)).node p.2) fun _ => ∅ :=
    Secure.pull secure (fun p : Σ a, (S a).Path =>
        ⟨p.1, (S p.1).F.src ((S p.1).F.cl (r p.1, p.2)), (S p.1).F.name (r p.1, p.2), (S p.1).F.cut (r p.1, p.2)⟩)
      (ptree_ext.node ((setting.weaken.src (path.cl .var)).pair ((path.name_of .var).pair (path.cut .var))))
  refine (secure_tower (T := fun a => (S a).F.tree (r a)) d h.points setting.types (.lam (by ptime) PTime.var.fst)
    ((forest.pull _ ptree_ext).treeWin PTime.var.fst PTime.var.snd) (h.rootWin hr) nodes).congr
    (fun a => ?_) fun _ => rfl
  obtain rfl := depth a
  exact law_congr fun k => by
    simp only [rootValue, Forest.value, Function.update_self, List.nil_append, Forest.leaf_ofFn]
    rfl

end NoAdvice.Shifts
