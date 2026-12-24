import NoAdvice.Shifts.MaskStep
import NoAdvice.Shifts.Sharing

/-! # Pads and rows give a sharing

The split masks are built level by level. The number of levels is a constant, so an induction outside the algorithm will
do. This is Proposition 18.6 of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical
fold_notions
seal UPoly

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X Nd Cl : α → Type}
  [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)]
  {C : α → Codes} [∀ a, (C a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)} {idx : α → ℕ}

variable {F : ∀ a, Stair (σ a)} [∀ a, (F a).toFall.IsCoded] (h : UStair e F)
  (laws : FallLaws e (fun a => (F a).toFall) idx)
include h laws

/-- The generators of rows at level b are secure. -/
theorem secure_law (b : ℕ) {d : α → ℕ} {D R : ∀ a, Finset (X a)} {nm} (hd : PTime e d) (le : ∀ a, d a ≤ (σ a).last)
    (hD : PTime e D) (hR : PTime e R) (hnm : PTime e nm) :
    SecureRows e (fun a => (F a).law b ((σ a).padTree (F a).J (d a) (F a).lam) (D a) (R a) (nm a)) idx := by
  obtain ⟨pads, rows⟩ := laws.tools .refl d hd le
  have := pads.tree; have sys := h.fall.sys; have := sys.points; have := h.fall.V; have := h.fall.Jx
  exact rows .refl D _ _ hD (by ptime) (by ptime [USystem.coded]) fun _ => Finset.disjoint_sdiff

/-- **Pads and rows give split masks** of every constant height b (Proposition 18.6(a)). -/
theorem secure_draw (b : ℕ) (κ : ∀ a, ℕ × DrawRole → Cl a) (inj : ∀ a, Set.InjOn (κ a) {i | i.1 ≤ b})
    {w be : ∀ a, Finset (X a)} {nm : ∀ a, (F a).Pr b → (C a).Area → (C a).Chunk} (hw : PTime e w) (hbe : PTime e be)
    (hnm : PTime e nm) : ∃ (M : ∀ a, ((F a).draw (κ a) b (w a) (be a) (nm a)).Maps 0 1) (_ : ∀ a, Coded (M a).K),
      UMask e M ∧ MaskHides e M := by
  induction b generalizing α with
  | zero =>
    have hZ := (laws.full h.fall).points
    have base : UMask e fun a => baseMask (w a) (be a) (κ a (0, .mask)) :=
      ⟨hZ, h.draw 0 κ hw hbe hnm, .pi_const nofun, .const Unit, .var (hZ.pull _ ptree_ext) (.const ()), .zero,
        .lam ((hZ.pull _ ptree_ext).pull _ ptree_ext) (.const 0)⟩
    exact ⟨_, _, base, baseMask_hides _ _ _⟩
  | succ b ih =>
    have windows := h.draw (b + 1) κ hw hbe hnm
    replace hnm : PTime e fun a (j : (F a).Prod b ⊕ (F a).Child b × (F a).Pr b) => nm a j := hnm
    have := h.pr b
    have twin := h.twin (.const b) hw hbe (nm := fun a x => nm a (.inl x)) (by ptime)
    obtain ⟨f, _, hf, rows⟩ := secure_twin (idx := idx) (fun a r => κ a (b + 1, r)) (fun a => (F a).good_twin ..) twin
      (fun z => by
        simp only [Stair.twin_G]
        exact secure_law h laws b (by ptime) (fun a => (F a).Λ.dep_le _) (by ptime) (by ptime) (by ptime))
      (laws.full h.fall) fun a => laws.few a _ ((F a).Λ.dep_le _)
    obtain ⟨M, coded, hM, hides⟩ := ih (e := ext e fun a => (F a).Child b) (h.pull _ ptree_ext) (laws.pull .fst)
      (fun p => κ p.1) (fun p => (inj p.1).mono fun _ h => Nat.le_succ_of_le h)
      (w := fun p => ((F p.1).twin b (w p.1) (be p.1) fun x => nm p.1 (.inl x)).rowWin p.2.1 ∪
        (F p.1).maskNodes b p.2.2 \ (F p.1).Λ.low (b + 1))
      (be := fun p => ((F p.1).twin b (w p.1) (be p.1) fun x => nm p.1 (.inl x)).rowCof p.2.1)
      (nm := fun p j => nm p.1 (.inr (p.2, j))) (by ptime) (by ptime) (by ptime)
    let _ (a c) : Coded (M ⟨a, c⟩).K := coded ⟨a, c⟩
    have fit (a) := (F a).fit_twin (κ a) b (w a) (be a) (fun x => nm a (.inl x)) fun c j => nm a (.inr (c, j))
    exact ⟨_, _, uMask_step (M := fun a c => M ⟨a, c⟩) hf hM fit (fun a => (F a).good_twin ..)
      (fun a => Stair.injective_level (inj a)) (fun a => Stair.disjoint_level (inj a)) windows,
      stepMask_hides (M := fun a c => M ⟨a, c⟩) hf hM fit _ _ _ hides rows windows⟩

/-- **Pads and rows give a sharing** whose polynomials are computed and which hides its factors from algorithms
(Proposition 18.6(b)). -/
theorem secure_sharing {O I I' : α → Type} [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] [∀ a, Coded (I' a)] [∀ a, Fintype (I' a)] {n : α → ℕ} (hn : ∃ k, ∀ a, n a = k)
    (κ : ∀ a, ℕ × DrawRole → Cl a) (inj : ∀ a, (κ a).Injective) {left : ∀ a, O a → I a → Finset (X a)}
    {right : ∀ a, O a → I' a → Finset (X a)} {nt : ∀ a, O a × (F a).TopProd (I a) → (C a).Area → (C a).Chunk}
    {nm : ∀ a, O a × (F a).Out (n a) (I a) (I' a) → (C a).Area → (C a).Chunk} (hO : Unif.Listed e O)
    (hI : Unif.Listed e I) (hI' : Unif.Listed e I') (hleft : PTime e left) (hright : PTime e right) (hnt : PTime e nt)
    (hnm : PTime e nm) (spaces : Coins (ext e fun _ => Option (Fin 3)) fun p =>
      ((F p.1).share (κ p.1) (n p.1) (left p.1) (right p.1) (nt p.1) (nm p.1)).space p.2) :
    ∃ (M : ∀ a, ((F a).share (κ a) (n a) (left a) (right a) (nt a) (nm a)).Maps 0 1) (_ : ∀ a o, Coded ((M a).K o)),
      USharing e M ∧ SharingHides e M := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  have pads := laws.full h.fall
  have hT := pads.tree; have sys := h.fall.sys; have := sys.points; have := h.fall.V; have := h.fall.Jx; have := h.pr k
  have hG : PTime (ext (ext e O) fun p => I p.1) fun q =>
      ((F q.1.1).top k (left q.1.1) (right q.1.1) (nt q.1.1)).G q.1.2 q.2 := by
    unfold Stair.top; ptime [UStair.law]
  have hS : PTime (ext (ext e O) fun p => I p.1) fun q =>
      ((F q.1.1).top k (left q.1.1) (right q.1.1) (nt q.1.1)).S q.1.2 q.2 := by
    unfold Stair.top; ptime [USystem.coded]
  have good (a) := (F a).good_top k (left a) (right a) (nt a)
  have fit (a) := (F a).fit_top (κ a) k (left a) (right a) (nt a) fun o c j => nm a (o, c, j)
  have two {ι : (Σ a, O a) → Type} [∀ p, Coded (ι p)] : Extends (ext (ext e O) ι) e fun q => q.1.1 :=
    Extends.fst.trans .fst
  -- One row for each left component.
  obtain ⟨f, codedF, hf, rows⟩ := secure_keyed (idx := fun q => idx q.1.1) (I := fun _ => Unit)
    (R := fun q _ => (((F q.1.1).top k (left q.1.1) (right q.1.1) (nt q.1.1)).G q.1.2 q.2).own)
    (by simp only [Stair.top_G]
        exact secure_law (h.pull _ two.code) (laws.pull two) k sys.last.weaken.weaken (fun _ => le_rfl) (by ptime)
          (by ptime) (by ptime))
    (pads.pull two) hG hS (.pi_const fun _ => ptime_rowsBase hG) (fun _ => by simpa using Nat.one_le_two_pow)
    (fun _ _ => subset_rfl) (fun q _ => (good _).base_common _ _)
    fun q _ y => (Finset.union_eq_left.2 ((good _).base_own _ _ y)).symm
  -- The split masks.
  obtain ⟨M, codedM, hM, hides⟩ := secure_draw (e := ext (ext e O) fun p => (F p.1).Task (I p.1) (I' p.1))
    (h.pull _ two.code) (laws.pull two) k (fun q => κ q.1.1) (fun q => (inj q.1.1).injOn)
    (w := fun q =>
      ((F q.1.1).top k (left q.1.1) (right q.1.1) (nt q.1.1)).first q.1.2 q.2.1 ∩ right q.1.1 q.1.2 q.2.2.1)
    (be := fun q => ((F q.1.1).top k (left q.1.1) (right q.1.1) (nt q.1.1)).second q.1.2 q.2.1)
    (nm := fun q j => nm q.1.1 (q.1.2, q.2, j)) (by unfold Top.first; ptime) (by unfold Top.second; ptime) (by ptime)
  let P (a) : ((F a).top k (left a) (right a) (nt a)).Parts (fun o c => (F a).draw (κ a) k
      (((F a).top k (left a) (right a) (nt a)).first o c.1 ∩ right a o c.2.1)
      (((F a).top k (left a) (right a) (nt a)).second o c.1) fun j => nm a (o, c, j)) 0 1 :=
    ⟨fun o i => f ⟨⟨a, o⟩, i⟩, fun o c => M ⟨⟨a, o⟩, c⟩⟩
  let _ (a o i) : Coded ((P a).f o i).K := codedF ⟨⟨a, o⟩, i⟩
  let _ (a o c) : Coded ((P a).M o c).K := codedM ⟨⟨a, o⟩, c⟩
  have top : UTop e P := ⟨pads.points, hT, hO, hI, hI', by ptime, by ptime, by ptime, hG, hf, hM⟩
  have kind : PTime e fun a (x : (F a).TopRow ⊕ (F a).TopCol × (F a).full.Node) => Stair.kind x := by ptime
  have level (a) := Stair.injective_level (b := k) (inj a).injOn
  exact ⟨_, _, uSharing_top top kind fit good level,
    topSharing_hides top kind fit good level rows hides (h.pr k) spaces⟩

end NoAdvice.Shifts
