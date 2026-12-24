import NoAdvice.Method.FastTime
import NoAdvice.Shifts.SharingNotions
import NoAdvice.Shifts.Rules
import NoAdvice.Tools.SinglePads

/-! # Rows whose common factors are pads

The uniform common factors of a generator of rows are replaced by pads, one column at a time. The masks of the rows may
then be taken from larger spaces. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical
fold_notions

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X N Name Col Mask I : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (N a)]

@[ptime] theorem ptime_algebraMap {t : ∀ a, Table (X a)} (h : PTime e t) :
    PTime e fun a => algebraMap (Table (X a)) (Table (X a)) (t a) := h
@[ptime] theorem uPoly_algebraMap {t : ∀ a, Table (X a)} (h : PTime e t) :
    UPoly e fun a => algebraMap (Table (X a)) (Poly (X a) (N a)) (t a) := .table h

@[ptime] theorem uPoly_elim' [∀ a, Coded (I a)] {o : ∀ a, Option (I a)} {f : ∀ a, Poly (X a) (N a)}
    {g : ∀ a, I a → Poly (X a) (N a)} (ho : PTime e o) (hf : UPoly e f) (hg : UPoly (ext e I) fun p => g p.1 p.2) :
    UPoly e fun a => Option.elim' (f a) (g a) (o a) := (UPoly.optionElim ho hf hg).congr fun a => by cases o a <;> rfl

theorem uPoly_sumCases {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
    {f : ∀ p : Σ a, ι a ⊕ κ a, Poly (X p.1) (N p.1)}
    (left : UPoly (X := fun p => X p.1) (N := fun p => N p.1) (ext e ι) fun p => f ⟨p.1, .inl p.2⟩)
    (right : UPoly (X := fun p => X p.1) (N := fun p => N p.1) (ext e κ) fun p => f ⟨p.1, .inr p.2⟩) :
    UPoly (ext e fun a => ι a ⊕ κ a) f :=
  UPoly.sumCases (X := fun p : Σ a, ι a ⊕ κ a => X p.1) (N := fun p => N p.1) (f := fun p x => f ⟨p.1, x⟩) .var
    (left.pull _ (PTree.ext_map ptree_ext ι)) (right.pull _ (PTree.ext_map ptree_ext κ))

variable [∀ a, DecidableEq (X a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Coded (Col a)]
  [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
  {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)}
  {S : ∀ a, Col a → (T a).Node → Finset (X a)}

/-- The key can be drawn, and the common factors and the factors of the pads are computed from it. -/
structure UKeyed (e : α → Unif.Tree) (f : ∀ a, (G a).Keyed (T a) (S a)) [∀ a, Coded (f a).K] : Prop where
  coins : Coins e fun a => (f a).K
  tables : PTime (ext e fun a => (f a).K) fun p => ((f p.1).A p.2, (f p.1).P p.2, (f p.1).Q p.2)

namespace UKeyed
variable {f : ∀ a, (G a).Keyed (T a) (S a)} [∀ a, Coded (f a).K] (h : UKeyed e f) {k : ∀ a, (f a).K}
  {x : ∀ a, Name a ⊕ Col a × (T a).Node} {y : ∀ a, Name a ⊕ Col a}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UKeyed e' fun a => f (φ a) :=
  ⟨h.coins.pull φ hφ, h.tables.pull _ (hφ.ext_map fun a => (f a).K)⟩

@[ptime] theorem A (hk : PTime e k) : PTime e fun a => (f a).A (k a) := (h.tables.pull _ hk.ptree_ext).fst
@[ptime] theorem P (hk : PTime e k) : PTime e fun a => (f a).P (k a) := (h.tables.pull _ hk.ptree_ext).snd.fst
@[ptime] theorem Q (hk : PTime e k) : PTime e fun a => (f a).Q (k a) := (h.tables.pull _ hk.ptree_ext).snd.snd

@[ptime] theorem second (hk : PTime e k) (hx : PTime e x) : PTime e fun a => (f a).second (k a) (x a) := by
  unfold Rows.Keyed.second; ptime

variable (hZ : Unif.Listed e fun a => X a → F2)
include hZ

@[ptime] theorem first (hk : PTime e k) (hx : PTime e x) : PTime e fun a => (f a).first (k a) (x a) := by
  unfold Rows.Keyed.first; ptime

theorem common {W : ∀ a, Col a → (T a).Leaf → Table (X a)} (hT : UPadTree e T) (hk : PTime e k) (hW : PTime e W)
    (hy : PTime e y) : PTime e fun a => (f a).common (k a) (W a) (y a) := by
  unfold Rows.Keyed.common; ptime

theorem uPoly_common {W : ∀ a, Col a → (T a).Leaf → Poly (X a) (N a)} (hT : UPadTree e T) (hk : PTime e k)
    (hW : UPoly (ext (ext e Col) fun p => (T p.1).Leaf) fun q => W q.1.1 q.1.2 q.2) (hy : PTime e y) :
    UPoly e fun a => (f a).common (k a) (W a) (y a) := by
  unfold Rows.Keyed.common; ptime

end UKeyed

variable [HasInput α]

/-- With masks from the spaces `V a i m`, and own factors on the windows `R a i y`, the rows look uniform on `U a i`. -/
def KeyedHides (e : α → Unif.Tree) (f : ∀ a, (G a).Keyed (T a) (S a)) (V : ∀ a, I a → Mask a → Keys.Sub (X a))
    (R : ∀ a, I a → Name a ⊕ Col a → Finset (X a)) (U : ∀ a, I a → Keys.Sub (X a)) : Prop :=
  Secure e (fun a => law fun (p : ((f a).K × ∀ w l, Bl ((G a).common (.inr w) ∪ (T a).leaf l)) × (∀ i m, V a i m) ×
      ∀ i y, Bl (R a i y)) i => ∑ m, (p.2.1 i m : Table (X a)) +
        ∑ y, (p.2.2 i y : Table (X a)) * (f a).common p.1.1 (fun w l => (p.1.2 w l : Table (X a))) y)
    fun a => law fun (t : ∀ i, U a i) i => (t i : Table (X a))

variable {E : ∀ a, I a → Finset (X a)} {R : ∀ a, I a → Name a ⊕ Col a → Finset (X a)}

/-- **Rows stay secure when their common factors are pads,** whose factors are computed from the key. -/
theorem secure_keyed {idx idx' : α → ℕ} (h : SecureRows e G idx) (pads : PadsOn e T idx') (hG : PTime e G)
    (hS : PTime e S) (hE : PTime e E) (few : ∀ a, Fintype.card (I a) ≤ 2 ^ idx a) (base : ∀ a i, (G a).base ⊆ E a i)
    (common : ∀ a i y, E a i ⊆ (G a).common y) (own : ∀ a i y, R a i y = (G a).own y ∪ E a i) :
    ∃ (f : ∀ a, (G a).Keyed (T a) (S a)) (_ : ∀ a, Coded (f a).K), UKeyed e f ∧
      KeyedHides e f (fun a i m => Bl ((G a).mask m ∪ E a i)) R fun a i => Bl (E a i) := by
  obtain rfl : R = fun a i y => (G a).own y ∪ E a i := funext₃ own
  obtain ⟨Ω, _, _, _, A, hΩ, hA, mem, rows⟩ := h .refl E hE few common
  obtain ⟨_, p, hp, single⟩ := pads.single (fun a w => (G a).common (.inr w)) S (by ptime) hS.unlam
  obtain ⟨hZ, hT, _, -, -⟩ := pads
  have hCol := hS.listed
  have hI := hE.listed
  have hM := (ptime_rowsMask hG).listed
  have := (ptime_rowsOwn hG).listed
  refine ⟨fun a => ⟨Ω a × (Col a → (T a).Key), fun k => A a k.1, fun k w ν => (p a).P w (k.2 w) ν (),
    fun k w ν => (p a).Q w (k.2 w) ν (), fun k => mem a k.1, fun _ _ _ => (p a).P_mem _ _ _ _,
    fun _ _ _ => (p a).Q_mem _ _ _ _⟩,
    fun a => inferInstanceAs (Coded (Ω a × (Col a → (T a).Key))),
    ⟨show Coins e fun a => Ω a × (Col a → (T a).Key) by ptime,
      show PTime (ext e fun a => Ω a × (Col a → (T a).Key)) fun q => (A q.1 q.2.1,
        fun w ν => (p q.1).P w (q.2.2 w) ν (), fun w ν => (p q.1).Q w (q.2.2 w) ν ()) by ptime⟩, ?_⟩
  -- The pads of all the columns look uniform.
  have columns := Secure.pi (e := e) (fun a w (q : (T a).Key × ∀ l, Bl ((G a).common (.inr w) ∪ (T a).leaf l)) =>
      ∑ l, (q.2 l : Table (X a)) + (p a).diag w q.1 () ())
    (fun a w (t : Bl ((G a).common (.inr w))) => (t : Table (X a)))
    (single.congr (fun q => law_prod_congr fun k =>
      law_comp_congr (law_sum_iSup _) (· + (p q.1).diag q.2 k () ())) fun _ => rfl)
  refine Secure.trans (secure_equiv (fun a => (((Equiv.refl (Ω a)).prodCongr (Equiv.arrowProdEquivProdArrow ..)).trans
    (Equiv.prodAssoc ..).symm).prodCongr (.refl _)) (fun _ => .refl _) (.law_prod' (.law_prod ?_)))
    (rows.congr (fun _ => rfl) fun a => ?_)
  · have replaced := ((columns.weaken (Ξ := fun a => (∀ i m, Bl ((G a).mask m ∪ E a i)) ×
      ∀ i y, Bl ((G a).own y ∪ E a i))).weaken (Ξ := fun q => Ω q.1)).map fun q z i =>
        ∑ m, (q.1.2.1 i m : Table (X q.1.1)) + ∑ y, (q.1.2.2 i y : Table (X q.1.1)) * y.elim (A q.1.1 q.2) z
    exact replaced
  · rw [unifOn_pi, unifOn_pi, funext fun i => congrArg Bl (Finset.union_eq_right.2 (base a i))]

/-- A mask from a larger space is a mask of the generator plus an independent table. -/
theorem KeyedHides.wide {f : ∀ a, (G a).Keyed (T a) (S a)}
    (h : KeyedHides e f (fun a i m => Bl ((G a).mask m ∪ E a i)) R fun a i => Bl (E a i))
    (V : ∀ a, I a → Mask a → Keys.Sub (X a)) (le : ∀ a i m, Bl ((G a).mask m ∪ E a i) ≤ V a i m)
    (hZ : Unif.Listed e fun a => X a → F2) (hI : Unif.Listed e I) (hM : Unif.Listed e Mask)
    (hV : Coins e fun a => ∀ i m, V a i m) : KeyedHides e f V R fun a i => Bl (E a i) ⊔ ⨆ m, V a i m := by
  refine (Secure.step h (fun a (v : ∀ i m, V a i m) t i => t i + ∑ m, (v i m : Table (X a))) hV).congr
    (fun a => ?_) fun a => ?_
  · let inc (μ : ∀ i m, Bl ((G a).mask m ∪ E a i)) : ∀ i m, V a i m := fun i m => ⟨μ i m, le a i m (μ i m).2⟩
    let c {K L : Type} : (∀ i m, V a i m) × K × (∀ i m, Bl ((G a).mask m ∪ E a i)) × L ≃
        (K × (∀ i m, V a i m) × L) × ∀ i m, Bl ((G a).mask m ∪ E a i) :=
      { toFun p := ((p.2.1, inc p.2.2.1 + p.1, p.2.2.2), p.2.2.1)
        invFun q := (-inc q.2 + q.1.2.1, q.1.1, q.2, q.1.2.2)
        left_inv p := Prod.ext (neg_add_cancel_left ..) rfl
        right_inv q := Prod.ext (Prod.ext rfl (Prod.ext (add_neg_cancel_left ..) rfl)) rfl }
    rw [← law_comp (law_fst_of_bijective c.bijective)]
    exact law_congr fun p => funext fun i => (congrArg (· + _) Finset.sum_add_distrib).trans (add_right_comm ..)
  · exact (law_add_sum_sup (fun i => Bl (E a i)) (V a)).symm.trans (law_eq_of_swap fun _ => rfl)

end NoAdvice.Shifts
