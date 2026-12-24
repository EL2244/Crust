import Foundations.PolyTime.Program.Vector

/-! Affine maps and programs with several output bits, defined by cases on a computed element of a sum type. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {X Y ι κ : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {S : α → ℕ} {s : ∀ a, ι a ⊕ κ a}
  {f : ∀ a, ι a ⊕ κ a → X a → Y a}

theorem UAffine.sumCases (hs : PTime e s) (hl : UAffine (ext e ι) fun p => f p.1 (.inl p.2))
    (hr : UAffine (ext e κ) fun p => f p.1 (.inr p.2)) : UAffine e fun a => f a (s a) := Described.sumCases hs hl hr

theorem UProgs.sumCases (hs : PTime e s) (hl : UProgs (ext e ι) (fun p => f p.1 (.inl p.2)) fun p => S p.1)
    (hr : UProgs (ext e κ) (fun p => f p.1 (.inr p.2)) fun p => S p.1) : UProgs e (fun a => f a (s a)) S :=
  UProg.sumCases (f := fun (p : Σ a, Idx (Y a)) s x => Bits.bit p.2 (f p.1 s x)) hs.weaken
    (UProg.pull hl (fun p : Σ p : Σ a, Idx (Y a), ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap)
    (UProg.pull hr (fun p : Σ p : Σ a, Idx (Y a), κ p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap)

end Pke.Unif
