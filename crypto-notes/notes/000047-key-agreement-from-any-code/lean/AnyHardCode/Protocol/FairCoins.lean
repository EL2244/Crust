import AnyHardCode.Protocol.Conversation
import AnyHardCode.Protocol.Strings
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Approximate

/-! # From exact draws to fair coins -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

variable {α : Type} {e : α → Tree}

/-- `N` more bits of accuracy pay for a factor `N`. -/
theorem mul_accuracy_le (N t : ℕ) {τ : ℕ} (h : t + N ≤ τ) : N * (1 / 2 ^ τ : ℝ) ≤ 1 / 2 ^ t :=
  calc _ ≤ 2 ^ N * (1 / 2 ^ (t + N) : ℝ) := by gcongr; exacts [mod_cast N.lt_two_pow_self.le, one_le_two]
    _ = _ := by field

namespace Conversation

/-- A randomized map on short inputs, computed from fair coins to within `2^(-t)`. -/
theorem exists_coins {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (f : ∀ a, X a → Law (Y a))
    (hf : PApprox (ext e X) fun p => f p.1 p.2) (hX : Bounded e X) {t : α → ℕ} (ht : PTime e t) :
    ∃ (r : α → ℕ) (g : ∀ a, X a → Str (r a) → Y a), PTime e r ∧
      PTime (ext (ext e X) fun p => Str (r p.1)) (fun q => g q.1.1 q.1.2 q.2) ∧
      ∀ a x, Close (1 / 2 ^ t a) (law (g a x)) (f a x) := by
  obtain ⟨ρ, hρ, close⟩ := hf.exists_sample ht.weaken
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (Z := fun a _ => Y a) (f := fun a x => ρ ⟨a, x⟩) hρ hX
  exact ⟨r, g, hr, hg, fun a x => eq a x ▸ close ⟨a, x⟩⟩

/-- Secrets, memories and messages are short, and each turn can be drawn to any accuracy in polynomial time. -/
protected structure Efficient (e : α → Tree) {A B M N : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (M a)]
    [∀ a, Coded (N a)] (C : ∀ a, Conversation (A a) (B a) (M a) (N a)) : Prop where
  shortA : Bounded e A
  shortB : Bounded e B
  shortM : Bounded e M
  shortN : Bounded e N
  rounds : PTime e fun a => (C a).rounds
  secretA : PApprox e fun a => (C a).secretA
  secretB : PApprox e fun a => (C a).secretB
  hello : PTime e fun a => (C a).hello
  alice : PApprox (ext e fun a => A a × N a) fun p => (C p.1).alice p.2.1 p.2.2
  bob : PApprox (ext e fun a => B a × M a) fun p => (C p.1).bob p.2.1 p.2.2
  keyA : PTime (ext e fun a => A a × N a) fun p => (C p.1).keyA p.2.1 p.2.2
  keyB : PTime (ext e B) fun p => (C p.1).keyB p.2

variable {I : Type} [Coded I] {A B M N : I → Type} [∀ x, Coded (A x)] [∀ x, Coded (B x)] [∀ x, Coded (M x)]
  [∀ x, Coded (N x)] {C : ∀ x, Conversation (A x) (B x) (M x) (N x)}

/-- **An efficient conversation is a uniform bit agreement,** up to statistical distance `2^(-t)`. -/
theorem Efficient.exists_bitAgreement (hC : Conversation.Efficient enc C) {t W : I → ℕ} (ht : PTime enc t)
    (hW : PTime enc W) (fits : ∀ x, (C x).Fits (W x)) :
    ∃ P : I → BitAgreement, IsUniform P ∧ ∀ x, (P x).messages = 2 * (C x).rounds ∧
      SendsAtMost (P x) (4 * W x + 2 * (2 * (C x).rounds) + 1 : ℕ) ∧
      Close (1 / 2 ^ t x) (sessions (P x)) ((C x).sessions.map Session.written) := by
  obtain ⟨shortA, shortB, shortM, shortN, rounds, secretA, secretB, hello, alice, bob, keyA, keyB⟩ := hC
  have accuracy : PTime enc fun x => t x + 4 * ((C x).rounds + 1) := by polytime
  obtain ⟨μ, hμ, closeA⟩ := secretA.exists_sample accuracy
  obtain ⟨ν, hν, closeB⟩ := secretB.exists_sample accuracy
  obtain ⟨r, f, hr, hf, closeF⟩ := exists_coins (fun x p => (C x).alice p.1 p.2) alice (shortA.prod shortN) accuracy
  obtain ⟨s, g, hs, hg, closeG⟩ := exists_coins (fun x p => (C x).bob p.1 p.2) bob (shortB.prod shortM) accuracy
  have parties : EfficientParties fun x => (C x).protocol (fun a n => f x (a, n)) (fun b m => g x (b, m)) (μ x) (ν x) := by
    constructor <;> dsimp only [protocol, replay, coins] <;> polytime
  choose P uniform messages bits close using parties.exists_bitAgreement hW
  refine ⟨P, uniform, fun x => ⟨messages x, bits x, ?_⟩⟩
  have fair := close_protocol (fun a n => closeF x (a, n)) (fun b m => closeG x (b, m)) (closeA x) (closeB x)
  refine (close x _ _ fair (fits x)).mono (le_of_eq_of_le ?_ (mul_accuracy_le (4 * ((C x).rounds + 1)) _ le_rfl))
  push_cast
  ring

end Conversation
end AnyHardCode
