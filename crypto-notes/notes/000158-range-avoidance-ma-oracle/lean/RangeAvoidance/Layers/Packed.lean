import RangeAvoidance.Layers.Definitions
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Entries as bit strings

A layer has a bit string at each position. These rules, which the tactic `ptime` applies, let it hold pairs, tables and
elements of small sets instead.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {β γ ι : α → Type} [∀ p, Coded (β p)] [∀ p, Coded (γ p)]
  [∀ p, Coded (ι p)]

namespace Packed

theorem pull (h : Packed e β) (φ : α' → α) (hφ : PTree e' fun p => e (φ p)) : Packed e' fun p => β (φ p) :=
  let ⟨n, pack, unpack, hn, hpack, hunpack, right⟩ := h
  ⟨fun p => n (φ p), fun p => pack (φ p), fun p => unpack (φ p), hn.pull φ hφ, hpack.pull _ (hφ.ext_map β),
    hunpack.pull _ (hφ.ext_map fun p => Str (n p)), fun p => right (φ p)⟩

/-- Some element can be computed. -/
theorem exists_ptime (h : Packed e β) : ∃ x : ∀ p, β p, PTime e x :=
  let ⟨_, _, unpack, _, _, _, _⟩ := h
  ⟨fun p => unpack p fun _ => 0, by ptime⟩

/-- A type that can be stored in a packed type is packed. -/
theorem of_retract (h : Packed e β) (f : ∀ p, γ p → β p) (g : ∀ p, β p → γ p) (hf : PTime (ext e γ) fun x => f x.1 x.2)
    (hg : PTime (ext e β) fun x => g x.1 x.2) (back : ∀ p x, g p (f p x) = x) : Packed e γ :=
  let ⟨n, pack, unpack, hn, hpack, hunpack, right⟩ := h
  ⟨n, fun p x => pack p (f p x), fun p s => g p (unpack p s), hn, hpack.substAlong (f := pack) Sigma.fst ptree_ext hf,
    hg.substAlong (f := g) Sigma.fst ptree_ext hunpack, fun p x => (congrArg _ (right p _)).trans (back p x)⟩

variable [∀ p, Finite (ι p)]

theorem bits (h : Listed e ι) : Packed e fun p => ι p → F2 := by
  have (p : α) := Fintype.ofFinite (ι p)
  obtain ⟨n, φ, ψ, _, hψ, back⟩ : ∃ (n : α → ℕ) (φ : ∀ p, ι p → Fin (n p)) (ψ : ∀ p, Fin (n p) → ι p),
      PTime e φ ∧ PTime e ψ ∧ ∀ p i, ψ p (φ p i) = i :=
    let ⟨φ, hφ, hψ⟩ := h.exists_equivFin
    ⟨_, _, _, hφ, hψ, fun p => (φ p).symm_apply_apply⟩
  have hn := PTime.of_listed_fin hψ.listed
  exact ⟨n, fun p x j => x (ψ p j), fun p s i => s (φ p i), hn, by ptime, by ptime, fun p x => by simp [back]⟩

/-- An element of a small set is written with a single one. -/
theorem of_listed {i : ∀ p, ι p} (h : Listed e ι) (hi : PTime e i) : Packed e ι := by
  classical
  refine (bits h).of_retract (fun _ x j => if j = x then 1 else 0)
    (fun p s => ((allOf (ι p)).find? fun j => decide (s j = 1)).getD (i p)) (by ptime) (by ptime) fun p x => ?_
  cases found : (allOf (ι p)).find? fun j => decide ((if j = x then 1 else 0 : F2) = 1) with
  | none => simpa using List.find?_eq_none.1 found x (mem_allOf x)
  | some j => simpa using List.find?_some found

theorem const (β : Type) [Coded β] [Finite β] [Nonempty β] : Packed e fun _ => β :=
  of_listed (.const β) (.const Classical.ofNonempty)

@[ptime] theorem prod (h : Packed e β) (h' : Packed e γ) : Packed e fun p => β p × γ p := by
  obtain ⟨n, pack, unpack, hn, hpack, hunpack, right⟩ := h
  obtain ⟨n', pack', unpack', hn', hpack', hunpack', right'⟩ := h'
  exact (bits (ι := fun p => Fin (n p) ⊕ Fin (n' p)) (by ptime)).of_retract
    (fun p x => Sum.elim (pack p x.1) (pack' p x.2)) (fun p s => (unpack p fun i => s (.inl i), unpack' p fun i => s (.inr i)))
    (by ptime) (by ptime) fun p x => Prod.ext (right p x.1) (right' p x.2)

@[ptime] theorem pi {δ : ∀ p, ι p → Type} [∀ p i, Coded (δ p i)] (hι : Listed e ι)
    (h : Packed (ext e ι) fun x => δ x.1 x.2) : Packed e fun p => ∀ i, δ p i := by
  obtain ⟨n, pack, unpack, hn, hpack, hunpack, right⟩ := h
  have cells : Listed e fun p => Σ i, Fin (n ⟨p, i⟩) := hι.sigma (.fin hn)
  refine (bits cells).of_retract (fun p x k => pack ⟨p, k.1⟩ (x k.1) k.2) (fun p s i => unpack ⟨p, i⟩ fun j => s ⟨i, j⟩)
    (.lam (cells.pull _ ptree_ext) ?_) (.lam (hι.pull _ ptree_ext) ?_)
    fun p x => funext fun i => right ⟨p, i⟩ (x i)
  · exact .app (fun x : Σ y : Σ p, ∀ i, δ p i, Σ i, Fin (n ⟨y.1, i⟩) => pack ⟨x.1.1, x.2.1⟩ (x.1.2 x.2.1)) (fun x => x.2.2)
      hpack⟪fun x => ⟨⟨x.1.1, x.2.1⟩, x.1.2 x.2.1⟩⟫ (by ptime)
  · have : PTime (ext (ext e fun p => (Σ i, Fin (n ⟨p, i⟩)) → F2) fun x => ι x.1) fun x => n ⟨x.1.1, x.2⟩ :=
      hn⟪fun x => ⟨x.1.1, x.2⟩⟫
    have part : PTime (ext (ext e fun p => (Σ i, Fin (n ⟨p, i⟩)) → F2) fun x => ι x.1)
        fun x (j : Fin (n ⟨x.1.1, x.2⟩)) => x.1.2 ⟨x.2, j⟩ := .lam (.fin this) (by ptime)
    exact hunpack.pull (fun x : Σ y : Σ p, (Σ i, Fin (n ⟨p, i⟩)) → F2, ι y.1 => ⟨⟨x.1.1, x.2⟩, fun j => x.1.2 ⟨x.2, j⟩⟩)
      ((PTree.ext_map ptree_ext ι).node part)

end Packed

end RangeAvoidance
