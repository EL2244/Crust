import PlantedXor.Hybrids.Setting

/-!
# Sequences of hybrids (Section 11.1)

The proof never mentions an attacker. It connects two laws by a *sequence of hybrids*, in which each step is a negligible
statistical change or one use of planted XOR inside an efficient computation. `Hybrids/Reduction` turns such a sequence
into a reduction, which then serves for circuits and for algorithms without advice alike.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α]

/-- The randomized maps `K` and `K'` are connected by a sequence of hybrids, the same for all their inputs. The last two
rules are the paper's (Averaging) and (Post-processing). -/
inductive Hybrid : ∀ {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)],
    (∀ a, X a → Law (Y a)) → (∀ a, X a → Law (Y a)) → Prop
  | computational {w : ℕ} : Admissible α w →
    Hybrid (fun a (_ : Unit) => planted (q a ^ w) (strings w a) (summands w a)) fun _ _ => unif _
  | statistical {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {K K' : ∀ a, X a → Law (Y a)} {N : α → ℕ} :
    PBound code N → (∀ᶠ a in large α, ∀ x, Close (N a / 2 ^ q a) (K a x) (K' a x)) → Hybrid K K'
  | symm {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {K K' : ∀ a, X a → Law (Y a)} :
    Hybrid K K' → Hybrid K' K
  | trans {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {K K' K'' : ∀ a, X a → Law (Y a)} :
    Hybrid K K' → Hybrid K' K'' → Hybrid K K''
  | chain {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {n : α → ℕ} (H : ∀ a, X a → ℕ → Law (Y a)) :
    PTime code n → Hybrid (fun a (p : X a × Fin (n a)) => H a p.1 p.2) (fun a p => H a p.1 (p.2 + 1)) →
    Hybrid (fun a x => H a x 0) fun a x => H a x (n a)
  | average {X Y Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)] {K K' : ∀ a, X a → Law (Y a)} :
    Hybrid K K' → ∀ ρ : ∀ a, Z a → Law (X a), Sampled ρ →
    Hybrid (fun a z => (ρ a z).bind (K a)) fun a z => (ρ a z).bind (K' a)
  | process {X Y Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)] {K K' : ∀ a, X a → Law (Y a)} :
    Hybrid K K' → ∀ F : ∀ a, X a → Y a → Law (Z a), Sampled₂ F →
    Hybrid (fun a x => (K a x).bind (F a x)) fun a x => (K' a x).bind (F a x)

variable {X Y Z X' Y' : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)] [∀ a, Coded (X' a)]
  [∀ a, Coded (Y' a)] {K K' : ∀ a, X a → Law (Y a)} {L L' : ∀ a, X' a → Law (Y' a)} {μ ν : ∀ a, Law (Y a)}

/-- The laws `μ` and `ν` are connected by a sequence of hybrids. -/
abbrev Alike (μ ν : ∀ a, Law (Y a)) : Prop := Hybrid (fun a (_ : Unit) => μ a) fun a _ => ν a

@[inherit_doc] scoped infix:50 " ≈ₕ " => Alike

instance : Trans (α := ∀ a, X a → Law (Y a)) Hybrid Hybrid Hybrid := ⟨Hybrid.trans⟩
instance : Trans (α := ∀ a, Law (Y a)) Alike Alike Alike := ⟨Hybrid.trans⟩

namespace Hybrid

theorem of_eventuallyEq (h : ∀ᶠ a in large α, ∀ x, K a x = K' a x) : Hybrid K K' :=
  .statistical (.const 0) (h.mono fun _ h x => .of_eq (h x) (by positivity))

theorem of_eq (h : ∀ a x, K a x = K' a x) : Hybrid K K' := of_eventuallyEq (.of_forall h)

theorem refl (K : ∀ a, X a → Law (Y a)) : Hybrid K K := of_eq fun _ _ => rfl

theorem congr_eventually {L L' : ∀ a, X a → Law (Y a)} (h : Hybrid K K') (eq : ∀ᶠ a in large α, ∀ x, L a x = K a x)
    (eq' : ∀ᶠ a in large α, ∀ x, L' a x = K' a x) : Hybrid L L' :=
  ((of_eventuallyEq eq).trans h).trans (of_eventuallyEq eq').symm

theorem congr {L L' : ∀ a, X a → Law (Y a)} (h : Hybrid K K') (eq : ∀ a x, L a x = K a x)
    (eq' : ∀ a x, L' a x = K' a x) : Hybrid L L' := h.congr_eventually (.of_forall eq) (.of_forall eq')

/-- The input may be computed. -/
theorem comap (h : Hybrid K K') (f : ∀ a, Z a → X a) (hf : Fast f := by fast) :
    Hybrid (fun a z => K a (f a z)) fun a z => K' a (f a z) :=
  h.average (fun a z => .pure (f a z)) (PApprox.pure hf)

/-- The output may be processed by an efficient function. -/
theorem map (h : Hybrid K K') (f : ∀ a, X a → Y a → Z a) (hf : Fast₂ f := by fast) :
    Hybrid (fun a x => (K a x).map (f a x)) fun a x => (K' a x).map (f a x) :=
  h.process (fun a x y => .pure (f a x y)) (PApprox.pure hf)

/-- **A reduction.** It draws `z`, calls the unknown map once on `input x z`, and goes on with `F`. -/
theorem reduce (h : Hybrid K K') (ρ : ∀ a, X' a → Law (Z a)) (input : ∀ a, X' a → Z a → X a)
    (F : ∀ a, X' a → Z a → Y a → Law (Y' a))
    (eq : ∀ᶠ a in large α, ∀ x, L a x = (ρ a x).bind fun z => (K a (input a x z)).bind (F a x z))
    (eq' : ∀ᶠ a in large α, ∀ x, L' a x = (ρ a x).bind fun z => (K' a (input a x z)).bind (F a x z))
    (hρ : Sampled ρ := by fast) (hinput : Fast₂ input := by fast) (hF : Sampled₃ F := by fast) : Hybrid L L' :=
  (((h.comap (fun a (p : X' a × Z a) => input a p.1 p.2) hinput).process (fun a p => F a p.1 p.2) (by fast)).average
    (fun a x => (ρ a x).map fun z => (x, z)) (by fast)).congr_eventually eq eq'

/-- A reduction that is given one sample of `μ` or of `ν`. -/
theorem use (h : μ ≈ₕ ν) (F : ∀ a, X' a → Y a → Law (Y' a)) (eq : ∀ᶠ a in large α, ∀ x, L a x = (μ a).bind (F a x))
    (eq' : ∀ᶠ a in large α, ∀ x, L' a x = (ν a).bind (F a x)) (hF : Sampled₂ F := by fast) : Hybrid L L' :=
  ((comap h (fun a (_ : X' a) => ()) (PTime.const ())).process F hF).congr_eventually eq eq'

theorem prod {M M' : ∀ a, X a → Law (Z a)} (h : Hybrid K K') (h' : Hybrid M M') (hM : Sampled M := by fast)
    (hK' : Sampled K' := by fast) : Hybrid (fun a x => (K a x).prod (M a x)) fun a x => (K' a x).prod (M' a x) :=
  (h.process (fun a x y => (M a x).map fun z => (y, z)) (by fast)).trans <|
    h'.reduce K' (fun _ x _ => x) (fun _ _ y z => .pure (y, z)) (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)

end Hybrid
end PlantedXor
