import Superlinear.Oracles.Circuits

/-! # A batch of copies of a program is an oracle circuit (Lemma 17.5)

The proof is by induction on the program. Each rule, applied once to the tensor powers of its arguments, gives the
tensor power of its result. Only the bits have to be put in another order, which is free. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {α β γ δ Λ Γ : Type} [Strings α] [Strings β] [Strings γ] [Strings δ] [Fintype Λ] [Fintype Γ]
  {F : α → β → ℝ} {N c c' s : ℕ}

namespace OracleCircuit

/-- Substitution in each copy. -/
def substituteEach (P : OracleCircuit O (tensor Λ F) c) {f : γ → α} {g : δ → β} (hf : HasCirc f s) (hg : HasCirc g 0)
    (injective : Function.Injective g) : OracleCircuit O (tensor Λ fun x y => F (f x) (g y)) (c + Fintype.card Λ * s) :=
  have input : HasCirc (fun (x : Λ → γ) l => f (x l)) (Fintype.card Λ * s) := by gates
  have output : HasCirc (fun (y : Λ → δ) l => g (y l)) 0 := by gates
  P.substitute input output injective.comp_left

/-- Composition in each copy. A product of sums is a sum of products. -/
def bindEach [DecidableEq Λ] [Fintype β] {H : α × β → γ → ℝ} (P : OracleCircuit O (tensor Λ F) c)
    (Q : OracleCircuit O (tensor Λ H) c') : OracleCircuit O (tensor Λ fun x z => ∑ y, F x y * H (x, y) z) (c + c') :=
  have zip : HasCirc (fun (p : (Λ → α) × (Λ → β)) l => (p.1 l, p.2 l)) 0 := by gates
  (P.bind (Q.substitute zip Circ.id Function.injective_id)).finish
    (fun x z => by simp only [tensor, Fintype.prod_sum, prod_mul_distrib]) le_rfl

/-- A Fourier transform in each copy. The product of the transforms is the transform of the product. -/
def fourierEach [DecidableEq Λ] [Fintype β] {Φ : α × β → Unit → ℝ} (P : OracleCircuit O (tensor Λ Φ) c) :
    OracleCircuit O (tensor Λ fun x y => coefficient (fun z => Φ (x, z) ()) y ^ 2) (2 * c + 7 * len (Λ → β) + 4) :=
  have zip : HasCirc (fun (p : (Λ → α) × (Λ → β)) l => (p.1 l, p.2 l)) 0 := by gates
  (P.substitute (δ := Unit) zip (Circ.const fun _ => ()) fun _ _ _ => rfl).fourier.finish
    (fun x y => (prod_pow _ _ _).trans (congrArg (· ^ 2) (coefficient_prod (fun l z => Φ (x l, z) ()) y).symm)) le_rfl

/-- Copies can be divided into groups. -/
def group (P : OracleCircuit O (tensor (Λ × Γ) F) c) : OracleCircuit O (tensor Λ (tensor Γ F)) c :=
  have input : HasCirc (fun (x : Λ → Γ → α) (l : Λ × Γ) => x l.1 l.2) 0 := by gates
  have output : HasCirc (fun (y : Λ → Γ → β) (l : Λ × Γ) => y l.1 l.2) 0 := by gates
  (P.substitute input output (Equiv.curry Λ Γ β).symm.injective).finish
    (fun x y => by simp only [tensor, Fintype.prod_prod_type]) le_rfl

/-- Groups of copies can be put into one list. -/
def ungroup {ι : Type} [Fintype ι] (P : OracleCircuit O (tensor ι (tensor Γ F)) c) (e : ι × Γ ≃ Λ) :
    OracleCircuit O (tensor Λ F) c :=
  have input : HasCirc (fun (x : Λ → α) i g => x (e (i, g))) 0 := by gates
  have output : HasCirc (fun (y : Λ → β) i g => y (e (i, g))) 0 := by gates
  (P.substitute input output ((Equiv.curry ι Γ β).injective.comp e.surjective.injective_comp_right)).finish
    (fun x y => by rw [tensor, ← e.prod_comp, Fintype.prod_prod_type]; rfl) le_rfl

end OracleCircuit

/-- **Lemma 17.5.** Copies `Λ` of a program that fill whole batches are an oracle circuit, at twice their cost. -/
theorem Runs.circuit (h : Runs O N F c) : ∀ (Λ : Type) [Fintype Λ] [Nonempty Λ], N ∣ Fintype.card Λ →
    Nonempty (OracleCircuit O (tensor Λ F) (Fintype.card Λ * (2 * c))) := by
  classical
  induction h with intro Λ _ _ batch
  | oracle => exact ⟨OracleCircuit.oracle.copies Λ⟩
  | signedSum h norm => exact ⟨(OracleCircuit.signedSum h norm).copies Λ⟩
  | substitute _ hf hg injective ih =>
    obtain ⟨P⟩ := ih Λ batch
    exact ⟨(P.substituteEach hf hg injective).le (by nlinarith)⟩
  | bind _ _ ih ih' =>
    obtain ⟨P⟩ := ih Λ batch
    obtain ⟨Q⟩ := ih' Λ batch
    exact ⟨(P.bindEach Q).le (by linarith)⟩
  | fourier _ ih =>
    obtain ⟨P⟩ := ih Λ batch
    exact ⟨P.fourierEach.le (by lengths; nlinarith [Fintype.card_pos (α := Λ)])⟩
  | together Γ _ ih =>
    obtain ⟨P⟩ := ih (Λ × Γ) (by simpa using Nat.mul_dvd_mul_right batch _)
    exact ⟨P.group.le (by lengths; linarith)⟩
  | @apart _ _ _ _ _ N _ Γ _ _ ih =>
    -- The copies `Λ` make up `N * k` groups of the size of `Γ`.
    obtain ⟨k, size⟩ := batch
    have e : Fin (N * k) × Γ ≃ Λ := Fintype.equivOfCardEq (by rw [size]; lengths; ring)
    have : Nonempty (Fin (N * k)) := Nonempty.map (fun l => (e.symm l).1) inferInstance
    obtain ⟨P⟩ := ih (Fin (N * k)) (by simp)
    exact ⟨(P.ungroup e).le (by rw [size]; lengths; linarith)⟩
  | mono _ divides le ih =>
    obtain ⟨P⟩ := ih Λ (divides.trans batch)
    exact ⟨P.le (by gcongr)⟩

/-- A program that needs no batch is an oracle circuit. -/
theorem Runs.single_circuit (h : Runs O 1 F c) : Nonempty (OracleCircuit O F (2 * c)) := by
  obtain ⟨P⟩ := h.circuit Unit (one_dvd _)
  have input : HasCirc (fun (x : α) (_ : Unit) => x) 0 := by gates
  have output : HasCirc (fun (y : β) (_ : Unit) => y) 0 := by gates
  exact ⟨(P.substitute input output fun _ _ same => congrFun same ()).finish (fun x y => by simp [tensor]) (by simp)⟩

end Superlinear.Recursion
