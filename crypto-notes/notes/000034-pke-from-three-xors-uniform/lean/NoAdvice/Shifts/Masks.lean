import NoAdvice.Shifts.KeyedRows

/-! # Split masks

A split mask is a polynomial whose product with a cofactor is a sum of products on two sides. The products of one side
hide the cofactor. For an algorithm we say this by comparing them with the products for the cofactor 0, which it can
sample. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
fold_notions
seal UPoly

section Views
variable {X Cl Sy J Cp : Type} [Fintype X] [DecidableEq X] [Fintype Sy] [Fintype J] {D : Draw X Cl Sy J Cp}
  (M : D.Maps 0 1)

/-- A key, and a uniform table for each symbol. -/
abbrev MaskCoins : Type := M.K × ∀ ν, Bl (D.sym.win ν)

/-- The value of the mask. -/
def maskValue (ω : MaskCoins M) : Table X := D.sym.value ω.2 (M.mask ω.1)

/-- The products on the side t, for the cofactor b. -/
def maskProducts (t : F2) (b : Table X) (ω : MaskCoins M) : J → Fin 2 → Table X :=
  onSide D.side t fun j => ![MvPolynomial.eval (Option.elim' b fun ν => ω.2 ν) (M.fst ω.1 j), M.snd ω.1 j]

open MvPolynomial in
/-- A uniform table is a mask without products. -/
def baseMask (w be : Finset X) (c : Cl) : (Draw.base w be c).Maps 0 1 :=
  have single : {{c}} ⊆ Distinct₁ {c} 1 := Set.singleton_subset_iff.2 (singleton_mem_distinct₁ (Set.mem_singleton c))
  { K := Unit, mask _ := MvPolynomial.X (), fst _ _ := 0, snd _ _ := 0, snd_mem _ := nofun
    mask_mem hv _ := by
      rw [aeval_X]
      exact Submodule.mem_iSup_of_mem () (Symbols.Mon_mono subset_rfl subset_rfl
        (single.trans (Distinct₁.mono subset_rfl one_le_two)) (hv ()))
    fst_mem _ _ _ _ _ _ := nofun
    rest_mem hv _ _ dis hb _ := by
      rw [aeval_X, Finset.sum_of_isEmpty, add_zero]
      refine Symbols.Mon_le_span (F := w ∩ be) (G := be) (fun t ht => ⟨⟨rfl, rfl⟩, ht⟩) (Symbols.Mon_mono subset_rfl ?_
        ((Set.add_subset_add_right single).trans
          ((distinct₁_add_subset dis).trans (Distinct₁.mono subset_rfl (by omega)))) (Symbols.mul_mem_Mon (hv ()) hb))
      grind
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ => nofun, fun _ _ _ _ => close_one _ _ _⟩ }

instance (w be : Finset X) (c : Cl) : Coded (baseMask w be c).K := inferInstanceAs (Coded Unit)

end Views

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Cl Sy J Cp : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Sy a)] [∀ a, Fintype (Sy a)] [∀ a, Coded (J a)]
  [∀ a, Fintype (J a)] [∀ a, Coded (Cp a)] [∀ a, Finite (Cp a)] {D : ∀ a, Draw (X a) (Cl a) (Sy a) (J a) (Cp a)}

/-- The windows are computed, the key can be drawn, and the polynomials are computed from it. -/
structure UMask (e : α → Unif.Tree) (M : ∀ a, (D a).Maps 0 1) [∀ a, Coded (M a).K] : Prop where
  points : Unif.Listed e fun a => X a → F2
  windows : UDraw e D
  side : PTime e fun a => (D a).side
  key : Coins e fun a => (M a).K
  masks : UPoly (ext e fun a => (M a).K) fun p => (M p.1).mask p.2
  fsts : UPoly (ext (ext e fun a => (M a).K) fun p => J p.1) fun q => (M q.1.1).fst q.1.2 q.2
  snds : PTime (ext (ext e fun a => (M a).K) fun p => J p.1) fun q => (M q.1.1).snd q.1.2 q.2

namespace UMask
variable {M : ∀ a, (D a).Maps 0 1} [∀ a, Coded (M a).K] (h : UMask e M) {k : ∀ a, (M a).K} {j : ∀ a, J a}
  {ω : ∀ a, MaskCoins (M a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UMask e' fun a => M (φ a) :=
  have one := hφ.ext_map fun a => (M a).K
  have two := one.ext_map fun p => J p.1
  ⟨h.points.pull φ hφ, h.windows.pull φ hφ, h.side.pull φ hφ, h.key.pull φ hφ, h.masks.pull _ one, h.fsts.pull _ two,
    h.snds.pull _ two⟩

@[ptime] theorem mask (hk : PTime e k) : UPoly e fun a => (M a).mask (k a) := h.masks.pull _ hk.ptree_ext
@[ptime] theorem fst (hk : PTime e k) (hj : PTime e j) : UPoly e fun a => (M a).fst (k a) (j a) :=
  h.fsts.pull (fun a => ⟨⟨a, k a⟩, j a⟩) (hk.ptree_ext.node hj)
@[ptime] theorem snd (hk : PTime e k) (hj : PTime e j) : PTime e fun a => (M a).snd (k a) (j a) :=
  h.snds.pull (fun a => ⟨⟨a, k a⟩, j a⟩) (hk.ptree_ext.node hj)

theorem coins : Coins e fun a => MaskCoins (M a) := by
  obtain ⟨_, ⟨win, -, -, -⟩, -, key, -, -, -⟩ := h
  exact key.prod (.pi win.listed (by ptime))

theorem space : USpan e fun a => (D a).space :=
  .iSup h.windows.maskF.listed (uSpan_blind (h.points.pull _ ptree_ext) h.windows.maskF.unlam)

@[ptime] theorem value (hω : PTime e ω) : PTime e fun a => maskValue (M a) (ω a) :=
  (h.mask hω.fst).eval h.points hω.snd.unlam.subtypeVal

@[ptime] theorem products {t : α → F2} {b : ∀ a, Table (X a)} (ht : PTime e t) (hb : PTime e b) (hω : PTime e ω) :
    PTime e fun a => maskProducts (M a) (t a) (b a) (ω a) := by
  have hZ := h.points
  have side := h.side
  have h := h.pull _ (ptree_ext (ι := J))
  exact .lam side.listed (.ite (by ptime) (ptime_vec₂ ((h.fst hω.fst.weaken .var).eval h.points
    (PTime.congr (f := fun q => q.2.elim (b q.1.1) fun ν => ((ω q.1.1).2 ν : Table (X q.1.1))) (by ptime)
      fun ⟨_, o⟩ => by cases o <;> rfl)) (h.snd hω.fst.weaken .var)) (by ptime))

end UMask

variable [HasInput α] [HasInput α']

/-- The products of either side hide the cofactor, and beside those of side 1 the mask looks uniform. -/
def MaskHides (e : α → Unif.Tree) (M : ∀ a, (D a).Maps 0 1) : Prop := ∀ t : F2,
  Secure (ext e fun a => Bl (D a).cof) (fun p => law fun ω => (t • maskValue (M p.1) ω, maskProducts (M p.1) t p.2 ω))
    fun p => law fun q : (D p.1).space × MaskCoins (M p.1) => (t • (q.1 : Table (X p.1)), maskProducts (M p.1) t 0 q.2)

theorem MaskHides.pull {M : ∀ a, (D a).Maps 0 1} (h : MaskHides e M) {φ : α' → α} (hφ : Extends e' e φ) :
    MaskHides e' fun a => M (φ a) := fun t => (secure_along (h t) hφ :)

/-- The side may be chosen in any way, and the cofactor may be any computed table. -/
theorem MaskHides.along {M : ∀ a, (D a).Maps 0 1} (h : MaskHides e M) {φ : α' → α} (hφ : Extends e' e φ) (t : α' → F2)
    (b : ∀ a, Table (X (φ a))) (hb : PTime e' b) (mem : ∀ a, b a ∈ Bl (D (φ a)).cof) :
    Secure e' (fun a => law fun ω => (t a • maskValue (M (φ a)) ω, maskProducts (M (φ a)) (t a) (b a) ω))
      fun a => law fun q : (D (φ a)).space × MaskCoins (M (φ a)) =>
        (t a • (q.1 : Table (X (φ a))), maskProducts (M (φ a)) (t a) 0 q.2) :=
  secure_bitCases (μ := fun a t => law fun ω => (t • maskValue (M (φ a)) ω, maskProducts (M (φ a)) t (b a) ω))
    (ν := fun a t => law fun q : (D (φ a)).space × MaskCoins (M (φ a)) =>
      (t • (q.1 : Table (X (φ a))), maskProducts (M (φ a)) t 0 q.2))
    (fun t => (h t).pull (fun a => ⟨φ a, b a, mem a⟩) (hφ.code.node hb) hφ.same) t

theorem baseMask_hides (w be : ∀ a, Finset (X a)) (c : ∀ a, Cl a) : MaskHides e fun a => baseMask (w a) (be a) (c a) :=
  fun t => .of_eq fun p => by
    have := law_comp_congr (law_sum_iSup fun _ : Unit => Bl (w p.1))
      fun u => (t • u, (0 : Empty → Fin 2 → Table (X p.1)))
    refine .trans ?_ (((law_snd (Ξ := Unit) _).trans this).trans
      ((law_fst (Ξ := MaskCoins (baseMask (w p.1) (be p.1) (c p.1))) _).symm.trans ?_))
    · exact law_congr fun ω => Prod.ext (by simp [maskValue, baseMask, Symbols.value]) (Subsingleton.elim ..)
    · exact law_congr fun ω => Prod.ext rfl (Subsingleton.elim ..)

end NoAdvice.Shifts
