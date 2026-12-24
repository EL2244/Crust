import NoAdvice.Shifts.Masks

/-! # Two generators of rows that share their own factors

One step of a split mask uses two generators. The rows of either look uniform beside the key of the other. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
fold_notions
seal UPoly

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X N Cl Name Col Mask : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (N a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)]
  [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] {T : ∀ a, PadTree (X a)}
  [∀ a, (T a).IsCoded] {w : ∀ a, Twin (T a) (Name a) (Col a) (Mask a)} {f : ∀ a, (w a).Keyed}
  [∀ a z, Coded (f a z).K] {κ : ∀ a, DrawRole → Cl a}

/-- Both generators are computed. -/
structure UTwin (e : α → Unif.Tree) (f : ∀ a, (w a).Keyed) [∀ a z, Coded (f a z).K] : Prop where
  points : Unif.Listed e fun a => X a → F2
  tree : UPadTree e T
  twin : PTime e w
  keyed : ∀ z, UKeyed e fun a => f a z

namespace UTwin
variable (h : UTwin e f) {k : ∀ a z, (f a z).K} {z : α → Bool} {y : ∀ a, Name a ⊕ Col a}
  {x : ∀ a, Name a ⊕ Col a × (T a).Node} {r : ∀ a, Option (Bool × (Name a ⊕ Col a))}

@[ptime] theorem rowLaw (hr : PTime e r) : PTime e fun a => Twin.rowLaw (r a) :=
  PTime.congr (f := fun a => (r a).elim true fun x => !x.1) (by ptime) fun a => by cases r a <;> rfl

@[ptime] theorem factor (hr : PTime e r) (hy : PTime e y) : PTime e fun a => Twin.factor (r a) (y a) :=
  PTime.congr (f := fun a => (r a).elim (none, y a) fun x => bif x.1 then (some (y a), x.2) else (some x.2, y a))
    (by ptime) fun a => by rcases r a with _ | ⟨_ | _, _⟩ <;> rfl

include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UTwin e' fun a => f (φ a) :=
  ⟨h.points.pull φ hφ, h.tree.pull φ hφ, h.twin.pull φ hφ, fun z => (h.keyed z).pull φ hφ⟩

theorem rows : Unif.Listed e fun a => Name a ⊕ Col a :=
  (ptime_rowsOwn ((ptime_twinG h.twin).app _ _ (.const true))).listed
theorem cols : Unif.Listed e Col := ((ptime_twinS h.twin).app _ _ (.const true)).listed
theorem masks : Unif.Listed e Mask := (ptime_rowsMask ((ptime_twinG h.twin).app _ _ (.const true))).listed

theorem keys : Coins e fun a => ∀ z, (f a z).K :=
  ((h.keyed false).coins.prod (h.keyed true).coins).map (fun _ p z => Bool.rec p.1 p.2 z)
    (.pi_const (Bool.rec PTime.var.fst PTime.var.snd)) fun _ => law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun k => (k false, k true), fun _ => rfl, fun _ => funext (Bool.rec rfl rfl)⟩)

theorem windows : PTime e fun a => ((w a).own (κ a)).win := by
  have := h.rows; have := h.cols; have := h.tree; have := h.twin
  exact PTime.congr (f := fun a => Sum.elim (fun x : Option (Name a ⊕ Col a) × (Name a ⊕ Col a) =>
      ((w a).G true).own x.2 ∪ (w a).rowWin (x.1.map (false, ·)))
    fun x : Bool × Col a × (T a).Leaf => ((w a).G x.1).common (.inr x.2.1) ∪ (T a).leaf x.2.2) (by ptime)
    fun a => funext fun o => by cases o <;> rfl

variable (hk : PTime e k)
include hk

theorem first (hz : PTime e z) (hx : PTime e x) : PTime e fun a => (f a (z a)).first (k a (z a)) (x a) :=
  .constCases (f := fun z a => (f a z).first (k a z) (x a))
    (fun z => (h.keyed z).first h.points (hk.app _ _ (.const z)) hx) hz

theorem second (hz : PTime e z) (hx : PTime e x) : PTime e fun a => (f a (z a)).second (k a (z a)) (x a) :=
  .constCases (f := fun z a => (f a z).second (k a z) (x a)) (fun z => (h.keyed z).second (hk.app _ _ (.const z)) hx) hz

section Tables
variable {u : ∀ a, DrawOwn (Name a) (Col a) (T a).Leaf → Table (X a)} {b : ∀ a, Table (X a)} (hu : PTime e u)
include hu

theorem common (hz : PTime e z) (hy : PTime e y) : PTime e fun a => Twin.common (k a) (u a) (z a) (y a) :=
  have := h.cols; have := h.tree
  .constCases (f := fun z a => Twin.common (k a) (u a) z (y a))
    (fun z => (h.keyed z).common h.points h.tree (hk.app _ _ (.const z)) (by ptime) hy) hz

theorem cofactor (hb : PTime e b) (hr : PTime e r) : PTime e fun a => Twin.cofactor (k a) (u a) (b a) (r a) :=
  have : PTime e fun a => (r a).elim (b a) fun x => Twin.common (k a) (u a) x.1 x.2 := by ptime [common]
  this.congr fun a => by cases r a <;> rfl

theorem row {p : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Table (X a)} (hb : PTime e b) (hp : PTime e p)
    (hr : PTime e r) : PTime e fun a => Twin.row (k a) (u a) (b a) (p a) (r a) := by
  have := h.points; have := h.rows; have := h.masks
  have : PTime e fun a => Twin.extra (u a) (b a) (r a) :=
    PTime.congr (f := fun a => (r a).elim 0 fun x => bif x.1 then u a (.inl (none, x.2)) * b a else 0) (by ptime)
      fun a => by rcases r a with _ | ⟨_ | _, _⟩ <;> rfl
  unfold Twin.row Twin.bare; ptime [common]

end Tables

section Polynomials
variable {u : ∀ a, DrawOwn (Name a) (Col a) (T a).Leaf → Poly (X a) (N a)} {b : ∀ a, Poly (X a) (N a)}
  (hu : UPoly (ext e fun a => DrawOwn (Name a) (Col a) (T a).Leaf) fun p => u p.1 p.2)
include hu

theorem uPoly_common (hz : PTime e z) (hy : PTime e y) : UPoly e fun a => Twin.common (k a) (u a) (z a) (y a) :=
  have each (z) : UPoly e fun a => Twin.common (k a) (u a) z (y a) :=
    (h.keyed z).uPoly_common h.points h.tree (hk.app _ _ (.const z)) (by ptime) hy
  (UPoly.cond hz (each true) (each false)).congr fun a => by cases z a <;> rfl

theorem uPoly_cofactor (hb : UPoly e b) (hr : PTime e r) : UPoly e fun a => Twin.cofactor (k a) (u a) (b a) (r a) :=
  .optionCases (f := fun a => Twin.cofactor (k a) (u a) (b a)) hr hb ((h.pull _ ptree_ext).uPoly_common
    (u := fun p => u p.1) hk.weaken (hu.pull _ (PTree.ext_map ptree_ext _)) PTime.var.fst PTime.var.snd)

theorem uPoly_row {p : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Poly (X a) (N a)} (hb : UPoly e b)
    (hp : UPoly (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun q => p q.1 q.2) (hr : PTime e r) :
    UPoly e fun a => Twin.row (k a) (u a) (b a) (p a) (r a) := by
  have := h.points; have := h.rows; have := h.masks
  have : UPoly e fun a => Twin.extra (u a) (b a) (r a) :=
    UPoly.congr (f := fun a => (r a).elim 0 fun x => bif x.1 then u a (.inl (none, x.2)) * b a else 0) (by ptime)
      fun a => by rcases r a with _ | ⟨_ | _, _⟩ <;> rfl
  unfold Twin.row Twin.bare; ptime [uPoly_common]

end Polynomials
end UTwin

variable [HasInput α] [HasInput α']

/-- The rows of each generator look uniform. -/
structure TwinHides (e : α → Unif.Tree) (κ : ∀ a, DrawRole → Cl a) (f : ∀ a, (w a).Keyed) : Prop where
  first : KeyedHides e (fun a => f a true)
    (fun a (i : Option (Name a ⊕ Col a)) m => Bl (((w a).G true).mask m ∪ (w a).rowWin (i.map (false, ·))))
    (fun a i y => ((w a).own (κ a)).win (.inl (i, y))) fun a i => Bl ((w a).rowWin (i.map (false, ·)))
  second : KeyedHides e (fun a => f a false) (fun a y m => Bl (((w a).G false).mask m ∪ ((w a).G true).own y))
    (fun a y z => ((w a).own (κ a)).win (.inl (some z, y))) fun a y => Bl (((w a).G true).own y)

/-- Secure rows and pads give both generators. -/
theorem secure_twin (κ : ∀ a, DrawRole → Cl a) {idx idx' : α → ℕ} (good : ∀ a, (w a).Good) (hw : PTime e w)
    (rows : ∀ z, SecureRows e (fun a => (w a).G z) idx) (pads : PadsOn e T idx')
    (few : ∀ a, Fintype.card (Name a) + Fintype.card (Col a) + 1 ≤ 2 ^ idx a) :
    ∃ (f : ∀ a, (w a).Keyed) (_ : ∀ a z, Coded (f a z).K), UTwin e f ∧ TwinHides e κ f := by
  have hG (z) := (ptime_twinG hw).app _ _ (.const z)
  have hS (z) := (ptime_twinS hw).app _ _ (.const z)
  obtain ⟨f, i, hf, first⟩ := secure_keyed (rows true) pads (hG true) (hS true)
    (E := fun a (i : Option (Name a ⊕ Col a)) => (w a).rowWin (i.map (false, ·)))
    (.lam (ptime_rowsOwn (hG true)).listed.option (by clear hG hS; ptime)) (fun a => by simpa using few a)
    (fun a => Option.rec (good a).base_left ((good a).base_own true))
    (fun a => Option.rec (good a).left_common ((good a).own_common true)) fun _ _ _ => rfl
  obtain ⟨f', i', hf', second⟩ := secure_keyed (rows false) pads (hG false) (hS false) (ptime_rowsOwn (hG true))
    (fun a => by simpa using Nat.le_of_succ_le (few a)) (fun a => (good a).base_own false)
    (fun a => (good a).own_common false) (R := fun a y z => ((w a).own (κ a)).win (.inl (some z, y)))
    fun _ _ _ => Finset.union_comm _ _
  let g (a) : (w a).Keyed := fun z => Bool.rec (f' a) (f a) z
  let coded (a z) : Coded (g a z).K := Bool.rec (i' a) (i a) z
  exact ⟨g, coded, ⟨pads.points, pads.tree, hw, Bool.rec hf' hf⟩, first, second⟩

variable {V : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Keys.Sub (X a)} (h : TwinHides e κ f) (hf : UTwin e f)
  (le : ∀ a c, Bl ((w a).childWin c) ≤ V a c)
  (hV : USpan (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun p => V p.1 p.2) {b : ∀ a, Table (X a)}
include h hf le hV

/-- The rows of the first generator look uniform beside the key of the second. -/
theorem TwinHides.rows_first :
    Secure e (fun a => law fun ω : Twin.Coins (κ a) (f a) (V a) => (ω.1.1 false, fun i : Option (Name a ⊕ Col a) =>
        Twin.row ω.1.1 (fun o => (ω.1.2 o : Table (X a))) (b a) (fun c => ω.2 c) (i.map (false, ·))))
      fun a => law fun q : (f a false).K × ∀ i : Option (Name a ⊕ Col a), (w a).rowSpace (V a) (i.map (false, ·)) =>
        (q.1, fun i => (q.2 i : Table (X a))) := by
  have hZ := hf.points; have := hf.rows; have := hf.cols; have := hf.masks; have := hf.tree
  have := hf.windows (κ := κ)
  have wide := h.first.wide (fun a i m => V a (i.map (false, ·), m))
    (fun a i m => by cases i; exacts [le a (none, m), le a (some (false, _), m)]) hZ hf.rows.option hf.masks (by ptime)
  refine (Secure.step wide (fun a (ξ : (f a false).K × (∀ c l, Bl (((w a).own (κ a)).win (.inr (false, c, l)))) ×
    ∀ y m, V a (some (true, y), m)) t => (ξ.1, t)) ((hf.keyed false).coins.prod (by ptime))
    (PTime.var.fst.weaken.pair .var)).congr (fun a => ?_) fun a => law_idle _ _
  rw [← law_equiv (Twin.coinsFirst (κ a) (f a) (V a))]
  exact law_congr fun p => Prod.ext rfl (funext fun i => by cases i <;> exact congrArg₂ (· + ·) rfl (add_zero _))

/-- The rows of the second generator look uniform beside the key of the first, and so they hide the cofactor b. -/
theorem TwinHides.rows_second (hb : PTime e b) (mem : ∀ a y, b a ∈ Bl (((w a).G true).own y)) :
    Secure e (fun a => law fun ω : Twin.Coins (κ a) (f a) (V a) => (ω.1.1 true, fun y =>
        Twin.row ω.1.1 (fun o => (ω.1.2 o : Table (X a))) (b a) (fun c => ω.2 c) (some (true, y))))
      fun a => law fun q : (f a true).K × ∀ y, (w a).rowSpace (V a) (some (true, y)) =>
        (q.1, fun y => (q.2 y : Table (X a))) := by
  have hZ := hf.points; have := hf.rows; have := hf.cols; have := hf.masks; have := hf.tree
  have := hf.windows (κ := κ)
  have wide := h.second.wide (fun a y m => V a (some (true, y), m)) (fun a y m => le a (some (true, y), m)) hZ hf.rows
    hf.masks (by ptime)
  refine (Secure.step wide (fun a (ξ : (f a true).K × (∀ c l, Bl (((w a).own (κ a)).win (.inr (true, c, l)))) ×
    (∀ y, Bl (((w a).own (κ a)).win (.inl (none, y)))) ×
    ∀ (i : Option (Name a ⊕ Col a)) m, V a (i.map (false, ·), m)) t =>
      (ξ.1, fun y => t y + (ξ.2.2.1 y : Table (X a)) * b a)) ((hf.keyed true).coins.prod (by ptime))).congr
    (fun a => ?_) fun a => (law_idle _ _).trans (law_prod_congr fun ξ => ?_)
  · rw [← law_equiv (Twin.coinsSecond (κ a) (f a) (V a))]
    exact law_congr fun p => Prod.ext rfl (funext fun y => (add_assoc ..).symm)
  · let δ (y) : (w a).rowSpace (V a) (some (true, y)) := ⟨ξ.2.2.1 y * b a,
      Submodule.mem_sup_left (Bl.mul (Bl.mono (ξ.2.2.1 y).2 Finset.subset_union_left) (mem a y))⟩
    exact (law_comp (law_add_right δ) fun t => (ξ.1, fun y => (t y : Table (X a)))).symm

end NoAdvice.Shifts
