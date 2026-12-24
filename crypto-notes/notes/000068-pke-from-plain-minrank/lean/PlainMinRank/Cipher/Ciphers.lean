import PlainMinRank.Cipher.AndGates

/-!
# One-time secret-key ciphers (Definition 6.7)

Only decryption has to be efficient. Unlike in the paper, decryption never errs: the rare bad keys are excluded when a cipher is
built. Long messages are sent in a chain of ciphertexts, in place of the paper's tree.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

/-- A cipher with keys of `M` bits and messages whose bits are indexed by `ι`. Decryption takes `g` AND gates. -/
structure Cipher (M : ℕ) (ι : Type) (g : ℕ) where
  Text : Type
  [group : AddCommGroup Text]
  /-- A random key, with its encryption function, in which the coins are fixed. -/
  keys : Law (Str M × ((ι → F2) → Text))
  /-- What a ciphertext is to look like. -/
  dummy : Law Text
  decrypt : Text × Str M → ι → F2
  computes : Computes g (fun x => x) decrypt
  correct : ∀ x ∈ keys.support, ∀ message, decrypt (x.2 message, x.1) = message

attribute [instance] Cipher.group

/-- The cipher hides the message `f u`, where `u` is the key. -/
def Cipher.Hides {M g : ℕ} {ι : Type} (C : Cipher M ι g) (𝒟 : Tests) (ε : ℝ) (f : Str M → ι → F2) : Prop :=
  𝒟.Near ε (C.keys.map fun x => x.2 (f x.1)) C.dummy

namespace Tests

/-- There is a cipher that hides every fixed message. -/
def HasCipher (𝒟 : Tests) (ε : ℝ) (M : ℕ) (ι : Type) (g : ℕ) : Prop :=
  ∃ C : Cipher M ι g, ∀ message, C.Hides 𝒟 ε fun _ => message

/-- There is a cipher that hides every affine function of its own key. -/
def HasKDMCipher (𝒟 : Tests) (ε : ℝ) (M : ℕ) (ι : Type) (g : ℕ) : Prop :=
  ∃ C : Cipher M ι g, ∀ f, Affine f → C.Hides 𝒟 ε f

variable {𝒟 : Tests} {ε : ℝ} {M g : ℕ}

theorem HasKDMCipher.hasCipher {ι : Type} (h : 𝒟.HasKDMCipher ε M ι g) : 𝒟.HasCipher ε M ι g :=
  h.imp fun _ h message => h _ (.const message)

/-- **Step 1 of Lemma 13.6.** Each key encrypts one bit of the message and the next key. -/
theorem HasCipher.chain (h : 𝒟.HasCipher ε M (Option (Fin M)) g) (k : ℕ) : 𝒟.HasCipher (k * ε) M (Fin k) (g * k) := by
  induction k with
  | zero =>
    exact ⟨⟨F2, .pure 0, .pure 0, fun _ => 0, .of_affine, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => .of_eq (by simp) rfl⟩
  | succ k ih =>
    obtain ⟨C, first⟩ := h
    obtain ⟨D, rest⟩ := ih
    let head (x : (C.Text × D.Text) × Str M) := C.decrypt (x.1.1, x.2)
    let tail (x : (C.Text × D.Text) × Str M) := D.decrypt (x.1.2, fun j => head x (some j))
    have computes_head : Computes g (fun x => x) head := C.computes.apply _
    have computes_tail : Computes (g * k) (fun x => (x, head x)) tail := D.computes.apply _
    refine ⟨⟨C.Text × D.Text,
      (C.keys.prod D.keys).map fun x => (x.1.1, fun message => (x.1.2 (·.elim (message 0) x.2.1), x.2.2 (Fin.tail message))),
      C.dummy.prod D.dummy, fun x => Fin.cons (head x none) (tail x),
      computes_head.trans (computes_tail.finish (.pi fun i => ?_)), fun _ hx message => ?_⟩, fun message => ?_⟩
    · cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> affine
    · obtain ⟨x, both, rfl⟩ := Law.mem_support_map.1 hx
      obtain ⟨hC, hD⟩ := Law.mem_support_prod.1 both
      simp only [head, tail, C.correct _ hC, Option.elim, D.correct _ hD, Fin.cons_self_tail]
    · have one := Near.bind D.keys fun y _ => Near.map (first (·.elim (message 0) y.1)) fun c => (c, y.2 (Fin.tail message))
      have two := Near.process' (rest (Fin.tail message)) C.dummy fun d c => (c, d)
      exact ((one.trans two).congr (by same_law) (by same_law)).mono (by push_cast; linarith)

end Tests
end PlainMinRank
