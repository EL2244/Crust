import Shared.Complexity.PolyTime.Bits.Space
import Shared.Complexity.PolyTime.Search.Numbering

/-! Defines renamings of bit positions that are computed along with their inverses, and proves closure under
pullback, inverse and product. Shows that a space is identified by such a renaming with strings of its
length. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)]

/-- A renaming that numbers the positions. -/
theorem Listed.exists_isRenaming [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] (h : Listed e fun a => Idx (Y a)) :
    ∃ φ : ∀ a, Y a ≃ (Fin (len (Y a)) → F2), (UProj e fun a => φ a) ∧ (UProj e fun a => (φ a).symm) ∧
      ∀ a, IsRenaming (φ a) := by
  obtain ⟨ψ, hψ, hψ'⟩ := h.exists_equivFin
  let n (a) : Idx (Y a) ≃ Fin (len (Y a)) := (ψ a).trans (finCongr card_idx)
  have hn : PTime e fun a i => n a i := .lam h (hψ.unlam.finCast (h := fun _ => card_idx))
  refine ⟨fun a => numberBits (n a), ⟨fun a j => .inl ((n a).symm j.1), ?_, fun _ _ _ => rfl⟩,
    uProj_bitsEquiv_symm.comp (f := fun a (v : Fin (len (Y a)) → F2) i => v (n a i)) (by ptime),
    fun a => isRenaming_numberBits _⟩
  exact (PTime.app (fun p : Σ a, Idx (Fin (len (Y a)) → F2) => fun j => (ψ p.1).symm j) _ hψ'.weaken
    (PTime.var.sigmaFst.finCast (h := fun _ => card_idx.symm))).inl

variable [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- A renaming of positions such that both it and its inverse are computed. -/
structure URenaming (e : α → Tree) (φ : ∀ a, X a ≃ Y a) : Prop where
  isRenaming : ∀ a, IsRenaming (φ a)
  fwd : PTime (ext e X) fun p => φ p.1 p.2
  bwd : PTime (ext e Y) fun p => (φ p.1).symm p.2

omit [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))] in
theorem URenaming.pull {φ : ∀ a, X a ≃ Y a} (h : URenaming e φ) (ψ : α' → α) (hψ : PTree e' fun a => e (ψ a)) :
    URenaming e' fun a => φ (ψ a) :=
  ⟨fun a => h.isRenaming (ψ a), h.fwd.pull _ (hψ.ext_map _), h.bwd.pull _ (hψ.ext_map _)⟩

omit [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))] in
theorem URenaming.symm {φ : ∀ a, X a ≃ Y a} (h : URenaming e φ) : URenaming e fun a => (φ a).symm :=
  ⟨fun a => (h.isRenaming a).symm, h.bwd, h.fwd⟩

omit [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))] in
/-- Applying the renaming to a computed value, in a context with one more variable. -/
theorem URenaming.ptime {φ : ∀ a, X a ≃ Y a} (h : URenaming e φ) {x : ∀ p : Σ a, ι a, X p.1}
    (hx : PTime (ext e ι) x) : PTime (ext e ι) fun p => φ p.1 (x p) :=
  PTime.substAlong (f := fun a x => φ a x) h.fwd _ ptree_ext hx

omit [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))] in
theorem URenaming.prodCongr {X' Y' : α → Type} [∀ a, Bits (X' a)] [∀ a, Coded (X' a)] [∀ a, Bits (Y' a)]
    [∀ a, Coded (Y' a)] {φ : ∀ a, X a ≃ X' a} {ψ : ∀ a, Y a ≃ Y' a} (hφ : URenaming e φ) (hψ : URenaming e ψ) :
    URenaming e fun a => (φ a).prodCongr (ψ a) :=
  ⟨fun a => (hφ.isRenaming a).prodCongr (hψ.isRenaming a),
    (hφ.ptime PTime.var.fst).pair (hψ.ptime PTime.var.snd),
    (hφ.symm.ptime PTime.var.fst).pair (hψ.symm.ptime PTime.var.snd)⟩

variable [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)]

/-- Identification of a space with the strings of its length, for any formula that gives this length. -/
theorem PSpace.exists_uRenaming (h : PSpace e Y) {n : α → ℕ} (hn : ∀ a, len (Y a) = n a) :
    ∃ φ : ∀ a, Y a ≃ V (n a), URenaming e φ := by
  obtain rfl : (fun a => len (Y a)) = n := funext hn
  obtain ⟨φ, hφ, hφ', ren⟩ := h.idx.exists_isRenaming
  have := PTime.len h.idx
  exact ⟨φ, ren, (hφ.pull _ ptree_ext).eval (h.read.pull _ ptree_ext) (by ptime) .var,
    (hφ'.pull _ ptree_ext).eval (by ptime) (h.pull _ ptree_ext) .var⟩

/-- Identification of a space with the strings of some computed length. -/
theorem PSpace.exists_rename (h : PSpace e Y) : ∃ (n : α → ℕ) (φ : ∀ a, Y a ≃ V (n a)), PTime e n ∧ URenaming e φ :=
  let ⟨φ, hφ⟩ := h.exists_uRenaming fun _ => rfl
  ⟨_, φ, .len h.idx, hφ⟩

end Complexity
