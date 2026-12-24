import Foundations.PolyTime.Bits.Spanned

/-! Case distinctions and products for subspaces presented by generators. -/

noncomputable section

namespace Pke.Unif.USpan

universe u

variable {α : Type u} {e : α → Tree} {W ι κ : α → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module F2 (W a)]
  [∀ a, Coded (W a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {U U' : ∀ a, Submodule F2 (W a)}

theorem bot : USpan e fun a => (⊥ : Submodule F2 (W a)) := ⟨fun _ => [], .nil, fun _ => by simp⟩
theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : USpan e U) (h' : USpan e U') :
    USpan e fun a => if c a then U a else U' a :=
  let ⟨l, hl, eq⟩ := h
  let ⟨l', hl', eq'⟩ := h'
  ⟨fun a => if c a then l a else l' a, .ite hc hl hl', fun a => by
    dsimp only
    split_ifs
    exacts [eq a, eq' a]⟩
theorem sumCases {U : ∀ a, ι a ⊕ κ a → Submodule F2 (W a)} {s : ∀ a, ι a ⊕ κ a} (hs : PTime e s)
    (h : USpan (ext e ι) fun p => U p.1 (.inl p.2)) (h' : USpan (ext e κ) fun p => U p.1 (.inr p.2)) :
    USpan e fun a => U a (s a) := by
  obtain ⟨l, hl, eq⟩ := h
  obtain ⟨l', hl', eq'⟩ := h'
  refine ⟨fun a => Sum.elim (fun i => l ⟨a, i⟩) (fun k => l' ⟨a, k⟩) (s a), hs.sumElim hl hl', fun a => ?_⟩
  dsimp only
  cases s a with
  | inl i => exact eq ⟨a, i⟩
  | inr k => exact eq' ⟨a, k⟩
/-- A finite number of families combine into a single family. -/
theorem of_forall {I : Type} [Coded I] [Finite I] {U : ∀ a, I → Submodule F2 (W a)}
    (h : ∀ i, USpan e fun a => U a i) : USpan (ext e fun _ => I) fun p => U p.1 p.2 := by
  choose l hl eq using h
  exact ⟨fun p => l p.2 p.1, (PTime.pi_const hl).unlam, fun p => eq p.2 p.1⟩
/-- A product of subspaces is obtained as the sum of the factors. -/
theorem pi [∀ a, Finite (ι a)] {U : ∀ a, ι a → Submodule F2 (W a)} (hι : Listed e ι) (hW : PAdd e W)
    (h : USpan (ext e ι) fun p => U p.1 p.2) : USpan e fun a => Submodule.pi Set.univ (U a) := by
  classical
  refine (iSup (U := fun a i => (U a i).map (LinearMap.single F2 (fun _ => W a) i)) hι
    (h.map (A := fun p => LinearMap.single F2 (fun _ => W p.1) p.2) ?_)).congr
      fun _ => (Submodule.iSup_map_single).symm
  change PTime _ fun q : Σ p : Σ a, ι a, W p.1 => (Pi.single q.1.2 q.2 : ι q.1.1 → W q.1.1)
  ptime

end Pke.Unif.USpan
