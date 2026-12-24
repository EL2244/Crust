import KeysThatCompose.Derivations.Cases
import KeysThatCompose.Derivations.Efficient

/-! # Spreading and splitting take polynomial time -/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Cryptography

instance {S G : Type} [Finite S] [Coded S] [Group G] [Coded G] : Coded (Wreath S G) :=
  .comap (fun g => (g.left, g.right)) SemidirectProduct.equivProd.injective

variable {α : Type} {e : α → Tree} {G X S : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (S a)]
  [∀ a, Fintype (S a)]

/-! ## A random order -/

theorem papprox_order [∀ a, DecidableEq (S a)] {T : ∀ a, Finset (S a)} (hS : Listed e S) (hT : PTime e T) :
    PApprox e fun a => law fun π : Equiv.Perm {τ // τ ∈ T a} => Equiv.Perm.ofSubtype π := by
  have members := Listed.coeFinset hT
  obtain ⟨number, hnumber, -⟩ := members.exists_equivFin
  have numbered := (PTime.equiv hnumber).weaken (ι := fun a => Equiv.Perm (Fin (Fintype.card {τ // τ ∈ T a})))
  have draw : PApprox e fun a => unif (Equiv.Perm {τ // τ ∈ T a}) :=
    (PApprox.law (f := fun a π => (number a).symm.permCongr π) (.perm (by ptime))
      ((numbered.equivTrans .var).equivTrans numbered.equivSymm)).congr fun a =>
        (law_bijective (number a).symm.permCongr.bijective).symm
  have table : PTime (ext e fun a => Equiv.Perm {τ // τ ∈ T a}) fun p (τ : S p.1) =>
      if h : τ ∈ T p.1 then (p.2 ⟨τ, h⟩).1 else τ := by ptime
  refine draw.map (.equiv (table.congr fun p => funext fun τ => ?_))
  split_ifs with mem
  exacts [Equiv.Perm.ofSubtype_apply_of_mem p.2 mem, Equiv.Perm.ofSubtype_apply_of_not_mem p.2 mem]

/-! ## The wreath product -/

variable [∀ a, Group (G a)]

namespace Wreath
variable {w : ∀ a, Wreath (S a) (G a)}

@[ptime] theorem ptime_mk {keys : ∀ a, S a → G a} {π : ∀ a, Equiv.Perm (S a)} (hkeys : PTime e keys) (hπ : PTime e π) :
    PTime e fun a => (⟨keys a, π a⟩ : Wreath (S a) (G a)) :=
  hkeys.pair hπ

@[ptime] theorem ptime_left {τ : ∀ a, S a} (h : PTime e w) (hτ : PTime e τ) : PTime e fun a => (w a).left (τ a) :=
  .app (fun a => (w a).left) τ (PTree.fst h) hτ

@[ptime] theorem ptime_right (h : PTime e w) : PTime e fun a => (w a).right := PTree.snd h

@[ptime] theorem ptime_diagonal {g : ∀ a, G a} (hS : Listed e S) (hg : PTime e g) :
    PTime e fun a => diagonal (S := S a) (g a) := by
  unfold diagonal
  ptime

theorem paction [∀ a, MulAction (G a) (X a)] (hS : Listed e S) (h : PAction e G X) :
    PAction e (fun a => Wreath (S a) (G a)) fun a => S a → X a := by
  have := h.bounded
  exact ⟨by ptime, show PTime (Complexity.ext e fun a => Wreath (S a) (G a) × (S a → X a)) fun p σ =>
    p.2.1.left σ • p.2.2 (p.2.1.right.symm σ) by ptime⟩

end Wreath

/-! ## Literals and inferences -/

variable {P : ∀ a, Literal (G a)} {mask : ∀ a, Law (G a)} {cases : ∀ a, Finset (Option (S a))} (hS : Listed e S)
include hS

@[ptime] theorem PLiteral.everywhere (h : PLiteral e P) : PLiteral e fun a => (P a).everywhere (S := Option (S a)) := by
  constructor <;> dsimp only [Literal.everywhere] <;> ptime

@[ptime] theorem PInference.everywhere {I : ∀ a, Inference (G a) (X a) (Option (S a))} (h : PInference e I) :
    PInference e fun a => (I a).everywhere := by
  constructor <;> dsimp only [Inference.everywhere] <;> ptime

variable (hG : PGroup e G) (hmask : PApprox e mask) (hcases : PTime e cases)
include hG hmask hcases

@[ptime] theorem PInference.split {x : ∀ a, X a} (hx : PTime e x) :
    PInference e fun a => Inference.split (x a) (mask a) (cases a) := by
  constructor <;> dsimp only [Inference.split] <;> ptime

@[ptime] theorem PLiteral.spread [∀ a, DecidableEq (S a)] {t : ∀ a, Option (S a) → G a}
    (ht : PTime (ext e fun a => Option (S a)) fun p => t p.1 p.2) (h : PLiteral e P) :
    PLiteral e fun a => (P a).spread (mask a) (cases a) (t a) := by
  have order := papprox_order (by ptime) hcases
  refine ⟨show PApprox e fun a => (law fun π : Equiv.Perm {τ // τ ∈ cases a} => Equiv.Perm.ofSubtype π).bind fun π =>
    (Law.pi fun _ => mask a).map fun keys => (⟨keys, π⟩ : Wreath (Option (S a)) (G a)) from order.bind (by ptime), ?_⟩
  dsimp only [Literal.spread]
  ptime

end KeysThatCompose.Derivations
