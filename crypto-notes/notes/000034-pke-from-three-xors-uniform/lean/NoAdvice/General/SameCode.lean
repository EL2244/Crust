import NoAdvice.PublicKeys.Setup

/-! # Parameters with the same code

A parameter of the construction holds data that only the proof of security uses: the gates of the hard circuit, and the
length of a pad's key. Its code omits them. Whatever is computed from the code is therefore the same for all their
values, and the reduction may choose them after the scheme is fixed. This is why the schemes do not depend on the three
objects. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ}

/-- A statement about a context and about the parameter a : α that each of its points selects. -/
abbrev Premise (α : Type) : Type 1 := ∀ ⦃γ : Type⦄ [HasInput γ], (γ → Unif.Tree) → (γ → α) → Prop

/-- The premise holds after a change of the data that the code e omits. -/
def UpToCode (e : α → Unif.Tree) (ok : Premise α) : Premise α := fun γ _ e' ψ =>
  ∃ ψ' : γ → α, (∀ x, e (ψ' x) = e (ψ x)) ∧ ok e' ψ'

theorem same_value {g : α → Unif.Tree} (h : PTree e g) {a a' : α} (same : e a = e a') : g a = g a' :=
  let ⟨_, _, _, run⟩ := h
  Eval.unique (same ▸ run a) (run a')

theorem same_number (h : PTime e n) {a a' : α} (same : e a = e a') : n a = n a' := enc_injective (same_value h same)

theorem same_test {Q : α → Prop} (h : PDec e Q) {a a' : α} (same : e a = e a') : Q a ↔ Q a' := by
  simpa using enc_injective (same_value h same)

variable {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} {ψ ψ' : γ → α} (same : ∀ x, e (ψ x) = e (ψ' x))
include same

/-- Whether a computed generator is pseudorandom depends only on the code. -/
theorem same_generator {G : ∀ a, V (n a) → V (n a) × F2} (hn : PTime e n)
    (time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) (h : LooksUniform e' fun x => G (ψ x)) :
    LooksUniform e' fun x => G (ψ' x) := by
  have by_codes {n n' : ℕ} {G : V n → V n × F2} {G' : V n' → V n' × F2} (eq : n = n')
      (h : ∀ k k', enc k = enc k' → enc (G k) = enc (G' k')) : (⟨n, G⟩ : Σ n, V n → V n × F2) = ⟨n', G'⟩ := by
    subst eq
    exact congrArg _ (funext fun k => enc_injective (h k k rfl))
  let whole (a : α) : Σ n, V n → V n × F2 := ⟨n a, G a⟩
  have equal : (fun x => whole (ψ x)) = fun x => whole (ψ' x) := funext fun x =>
    by_codes (same_number hn (same x)) fun k k' eq =>
      same_value time (a := ⟨ψ x, k⟩) (a' := ⟨ψ' x, k'⟩) (congrArg₂ Unif.Tree.node (same x) eq)
  exact (congrArg (fun F : γ → Σ n, V n → V n × F2 => LooksUniform e' fun x => (F x).2) equal).mp h

/-- Whether a computed obfuscator is secure depends only on the code. -/
theorem same_obfuscator {l s r b M : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)} (hO : UObf e O M)
    (h : HidesCircuits e' fun x => O (ψ x)) : HidesCircuits e' fun x => O (ψ' x) := by
  obtain ⟨hl, hs, hr, hb, ⟨_, maker, -⟩, eval⟩ := hO
  have obf : PTime (ext e fun a => Desc (l a) (s a) × V (r a)) fun p => (O p.1).obf p.2 :=
    maker.ptime (by ptime) (by ptime)
  have by_codes {l l' s s' r r' b b' : ℕ} {O : Obf l s r b} {O' : Obf l' s' r' b'}
      (hl : l = l') (hs : s = s') (hr : r = r') (hb : b = b')
      (obf : ∀ k k', enc k = enc k' → enc (O.obf k) = enc (O'.obf k'))
      (eval : ∀ k k', enc k = enc k' → enc (O.eval k) = enc (O'.eval k')) :
      (⟨l, s, r, b, O⟩ : Σ l s r b, Obf l s r b) = ⟨l', s', r', b', O'⟩ := by
    subst hl hs hr hb
    rw [show O = O' from congrArg₂ Obf.mk (funext fun k => enc_injective (obf k k rfl))
      (funext fun k => enc_injective (eval k k rfl))]
  let whole (a : α) : Σ l s r b, Obf l s r b := ⟨l a, s a, r a, b a, O a⟩
  have equal : (fun x => whole (ψ x)) = fun x => whole (ψ' x) := funext fun x =>
    by_codes (same_number hl (same x)) (same_number hs (same x)) (same_number hr (same x)) (same_number hb (same x))
      (fun k k' eq => same_value obf (a := ⟨ψ x, k⟩) (a' := ⟨ψ' x, k'⟩) (congrArg₂ Unif.Tree.node (same x) eq))
      fun k k' eq => same_value eval (a := ⟨ψ x, k⟩) (a' := ⟨ψ' x, k'⟩) (congrArg₂ Unif.Tree.node (same x) eq)
  exact (congrArg (fun F : γ → Σ l s r b, Obf l s r b => HidesCircuits e' fun x => (F x).2.2.2.2) equal).mp h

end NoAdvice
