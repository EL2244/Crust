import QuantumSponge.Filing.Answers

/-! # Queries off the tree

An entry off the tree is filed as it is, so decompressing it before or after filing is nearly the same. The main difference is
that the answer to an inverse query can join the tree by accident. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G)

/-- In the tree of `I`, the query `z` asks for the edge that leads from `e.1` by the block `e.2`. -/
def Asks (I : Finset (Ω × X)) (z : Ω ⊕ X) (e : List M × M) : Prop := z.elim (S.Leads I e.1 e.2) (S.Reaches I (e.1 ++ [e.2]))

/-- `I` is good, and `z` asks for no edge of its tree. -/
def Off (z : Z) (I : Finset (Ω × X)) : Prop := S.Good I ∧ ∀ e, ¬S.Asks I (S.prim.point z) e

/-- Forgets the entry at `z` among those off the tree. -/
def forgetOff (z : Z) (x : S.Table) : S.Table := (x.1, S.prim.forget z x.2)

variable {S} {I J : Finset (Ω × X)} {z : Z}

theorem Off.of_reaches (h : S.Off z J) (hI : S.prim.IsDatabase I) (sub : ∀ {p s}, S.Reaches I p s → S.Reaches J p s) : S.Off z I := by
  refine ⟨⟨hI, fun hs hs' => h.1.distinct (sub hs) (sub hs')⟩, fun e asks => h.2 e ?_⟩
  generalize S.prim.point z = point at asks ⊢
  cases point with
  | inl x => exact ⟨asks.1, asks.2.imp fun _ h => ⟨sub h.1, h.2⟩⟩
  | inr w => exact sub asks

theorem Off.not_onTree (h : S.Off z I) {a : X} (mem : S.prim.entry z a ∈ I) : ¬S.OnTree I (S.prim.entry z a).1 := by
  rintro ⟨p, m, leads⟩
  apply h.2 (p, m)
  cases point : S.prim.point z with
  | inl x => rwa [S.prim.entry_forward point] at leads
  | inr w => rw [← ((S.prim.entry_inverse point a _).1 rfl).1]; exact reaches_snoc.2 ⟨_, leads, mem⟩

theorem Off.file_forget (h : S.Off z I) : S.forgetOff z (S.file I) = S.file (S.prim.forget z I) := by
  have db := h.1.isDatabase
  have sub := S.prim.forget_subset z I
  have same : S.Reaches (S.prim.forget z I) = S.Reaches I := funext₂ fun p s => propext ⟨fun hs => hs.mono sub, fun hs =>
    hs.of_onTree fun e he on => db.mem_forget.2 ⟨he, fun a eq => h.not_onTree (eq ▸ he) (eq ▸ on.mono sub)⟩⟩
  refine Prod.ext (funext fun p => Option.ext fun s => ?_) (Finset.ext fun e => ?_)
  · exact (file_eq_some db).trans (by rw [file_eq_some (db.mono sub), same])
  · simp only [forgetOff, (db.mono (file_subset (S := S))).mem_forget, mem_file, db.mem_forget, OnTree, Leads, same]
    exact and_right_comm

variable [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]

theorem respectsFibres_off (z : Z) : RespectsFibres (S.prim.forget z) (S.forgetOff z) (S.Off z) S.file where
  idem := S.prim.forget_forget z
  idem' x := congrArg (Prod.mk x.1) (S.prim.forget_forget z x.2)
  closed I h := h.of_reaches (IdealOracle.isDatabase_forget.2 h.1.isDatabase) fun hs => hs.mono (S.prim.forget_subset z I)
  inj _ _ h h' := file_injective h.1.isDatabase h'.1.isDatabase
  comm _ h := h.file_forget

theorem compressAlong_forgetOff (y : Ket S.Table) :
    compressAlong (S.forgetOff z) *ᵥ y = (1 : Op (S.paths → Option X)) ⊗ₖ S.prim.compress z *ᵥ y := by
  funext x
  rw [one_kronecker_mulVec]
  exact compressAlong_mulVec_map (S.prim.forget_forget z) (respectsFibres_off z).idem' ⟨Prod.mk x.1, fun _ _ h => congrArg Prod.snd h⟩
    (fun _ => rfl) (fun x' _ h => ⟨x'.2, Prod.ext (congrArg Prod.fst h).symm rfl⟩) y x.2

variable [Fintype M] [Fintype G] {t : ℕ}

/-- Few answers to a query off the tree join it. -/
theorem Off.exists_accidents (h : S.Off z J) (size : #J ≤ t) : ∃ accidents : Finset X,
    #accidents * Fintype.card G ≤ (t + 1) * Fintype.card X ∧ ∀ a, S.OnTree J (S.prim.entry z a).1 → a ∈ accidents := by
  cases point : S.prim.point z with
  | inl x =>
    refine ⟨∅, by simp, fun a ⟨p, m, leads⟩ => (h.2 (p, m) ?_).elim⟩
    rw [point]
    rwa [S.prim.entry_forward point] at leads
  | inr w =>
    refine ⟨(insert S.iv (J.image Prod.snd) ×ˢ (univ : Finset M)).image fun c => S.prim.back (S.input c.1 c.2), ?_, ?_⟩
    · have short := (S.of_inverse point).2
      simp only [Nat.card_eq_fintype_card] at short
      refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
      rw [card_product, mul_assoc]
      exact Nat.mul_le_mul ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans size))) short
    · rintro a ⟨p, m, -, s, hs, e⟩
      refine mem_image.2 ⟨(s, m), mem_product.2 ⟨?_, mem_univ _⟩, (congrArg _ e).trans ((S.prim.entry_inverse point a _).1 rfl).2⟩
      cases hs with
      | nil => exact mem_insert_self _ _
      | snoc _ _ mem => exact mem_insert_of_mem (mem_image.2 ⟨_, mem, rfl⟩)

theorem Off.mostlyKept (small : SmallLoad X G t) (h : S.Off z J) (new : ¬S.prim.Defined z J) (size : #J ≤ t) :
    MostlyKept (S.prim.forget z) (S.forgetOff z) (S.Off z) S.file (1.02 * tau G t) J := by
  obtain ⟨accidents, rare, joins⟩ := h.exists_accidents size
  refine Setting.mostlyKept small h.1.isDatabase new size ?_ accidents rare fun a ha db => h.of_reaches db fun hs =>
    hs.of_onTree fun e he on => (mem_insert.1 he).resolve_left fun eq => ha (joins a (eq ▸ on))
  have same := extensions_map (f := S.prim.forget z) (f' := S.forgetOff z) ⟨Prod.mk (S.file J).1, fun _ _ h => congrArg Prod.snd h⟩
    (fun _ => rfl) (fun x' _ h => ⟨x'.2, Prod.ext (congrArg Prod.fst h).symm rfl⟩) (S.file J).2
  refine (congrArg card same).trans_le ?_
  rw [card_map, IdealOracle.card_extensions_forget fun old => new (old.mono file_subset)]
  exact card_le_univ _

/-- Filing almost commutes with decompression off the tree, and little amplitude joins the tree. -/
theorem off_tree_error (small : SmallLoad X G t) {h : Ket (Finset (Ω × X))} (valid : ValidAlong (S.prim.forget z) h)
    (size : ∀ I, h I ≠ 0 → #I ≤ t) :
    normSq (rewrite (S.Off z) S.file h -
        (1 : Op (S.paths → Option X)) ⊗ₖ S.prim.compress z *ᵥ rewrite (S.Off z) S.file (S.prim.compress z *ᵥ h)) +
      outcomeProb (S.prim.compress z *ᵥ h - h) (fun I => S.Off z (S.prim.forget z I) ∧ ¬S.Off z I) ≤
      3.7 * tau G t * outcomeProb h fun I => S.Off z (S.prim.forget z I) := by
  have R := respectsFibres_off (S := S) z
  obtain ⟨defined, undefined⟩ := R.defect_le (mul_nonneg (by norm_num) tau_nonneg) valid fun I hI off =>
    off.mostlyKept small (IdealOracle.isDatabase_forget.1 off.1.isDatabase).not_defined_forget
      ((card_le_card (S.prim.forget_subset z I)).trans (size I hI))
  rw [← compressAlong_forgetOff, ← (isUnitary_compressAlong R.idem').normSq_mulVec, mulVec_sub, compressAlong_compressAlong R.idem',
    ← outcomeProb_add_not _ fun x => S.forgetOff z x = x]
  simp only [defect, ne_eq] at defined undefined
  unfold IdealOracle.compress
  linarith [mul_nonneg (tau_nonneg (G := G) (t := t)) (outcomeProb_nonneg h fun I => S.Off z (S.prim.forget z I))]

end QuantumSponge.Setting
