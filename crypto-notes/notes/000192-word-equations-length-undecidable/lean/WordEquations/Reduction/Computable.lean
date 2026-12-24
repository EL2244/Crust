import WordEquations.Reduction
import WordEquations.Background.Computability

/-!
# The reduction is computable

This is routine. The tactic `computable` is given one rule for each operation that the reduction uses.
-/

noncomputable section

namespace WordEquations

open Complexity

instance {α ι : Type} [Coded α] [Coded ι] : Coded (Gadget α ι) :=
  .comap (fun G => (G.equations, G.constraints)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

namespace Computes

variable {Ω α : Type} [Coded α] {e : Ω → Complexity.Tree} {ι κ : Ω → Type} [∀ p, Coded (ι p)] [∀ p, Coded (κ p)]
  {d : Ω → ℕ}

/-! ## Gadgets -/

section
variable {G G' : ∀ p, Gadget α (ι p)}

@[computable] theorem gadgetEquations (hG : CTime e G) : CTime e fun p => (G p).equations := CTree.fst hG
@[computable] theorem gadgetConstraints (hG : CTime e G) : CTime e fun p => (G p).constraints := CTree.snd hG
@[computable] theorem gadget {system : Ω → List (WordEquation α)} {l : ∀ p, List (AffineForm (ι p ⊕ ℕ))}
    (hs : CTime e system) (hl : CTime e l) : CTime e fun p => Gadget.mk (system p) (l p) := CTree.node hs hl

@[computable] theorem linear {f : ∀ p, AffineForm (ι p)} (hf : CTime e f) :
    CTime e fun p => (.linear (f p) : Gadget α (ι p)) := by
  unfold Gadget.linear; computable

@[computable] theorem copy {φ : ∀ p, ι p → κ p ⊕ ℕ} {ρ : Ω → ℕ → ℕ} (hG : CTime e G)
    (hφ : CTime (ext e ι) fun q => φ q.1 q.2) (hρ : CTime (ext e fun _ => ℕ) fun q => ρ q.1 q.2) :
    CTime e fun p => (G p).copy (φ p) (ρ p) := by
  unfold Gadget.copy; computable

@[computable] theorem and (hG : CTime e G) (hG' : CTime e G') : CTime e fun p => (G p).and (G' p) := by
  unfold Gadget.and; computable

@[computable] theorem toEquation {G : ∀ p, Gadget α (Fin (d p))} (hd : CTime e d) (hG : CTime e G) :
    CTime e fun p => (G p).toEquation := by
  unfold Gadget.toEquation WordEquation.concat var; computable

end

/-! ## Monomials -/

variable {l : ∀ p, List (ι p)}

@[computable] theorem number {l : ∀ p, List (Fin (d p))} (hl : CTime e l) : CTime e fun p => Encodable.encode (l p) :=
  CTime.listRec (F := fun p (s : List (Fin (d p))) => Encodable.encode s) (fun _ i _ rest => Nat.pair i.val rest + 1)
    (fun _ _ _ => rfl) hl (CTime.const 0) (by computable)

@[computable] theorem tails (hl : CTime e l) : CTime e fun p => (l p).tails :=
  CTime.listRec (F := fun _ s => s.tails) (fun _ i s rest => (i :: s) :: rest) (fun _ _ _ => rfl) hl
    (CTree.const (.node .nil .nil)) (by computable)

@[computable] theorem monomialGadget (M : Gadget α (Fin 3)) (hl : CTime e l) :
    CTime e fun p => monomialGadget M (l p) :=
  CTime.listRec (F := fun _ s => WordEquations.monomialGadget M s)
    (fun _ i s _ => M.on ![.inl i, .inr s, .inr (i :: s)]) (fun _ _ _ => rfl) hl
    (by simp only [WordEquations.monomialGadget]; computable) (by unfold Gadget.on; computable)

end Computes

theorem computable_reduction {α : Type} [Primcodable α] (M : Gadget α (Fin 3)) : Computable₂ (reduction M) := by
  obtain ⟨_, _⟩ := exists_computablyCoded α
  refine TuringComputable.computable ?_
  unfold reduction polynomialGadget Gadget.project Gadget.all formInMonomials
  computable

end WordEquations
