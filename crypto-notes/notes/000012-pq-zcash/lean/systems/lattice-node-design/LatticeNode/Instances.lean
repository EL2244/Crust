import LatticeNode.LongRun
import LatticeNode.Gadgets
import LatticeNode.Arithmetic
/-! Data that meet the hypotheses of close_fact, Lazy.digest and useHint_all. -/
namespace LatticeNode
open Table LongRun in
/-- The two parts of the joint payment merge into one that covers its four positions, and the bundle root hashes it. -/
theorem LongRun.closed : E.PC sh ((4 : Nat) : Fp) D2 (2 ^ 4 - 1) ((4 : Nat) : Fp) 0 ∧ E.Hs .bd [sh, D2, 0, ((4 : Nat) : Fp)] rb ∧
    E.BundleFact rb := by
  have p1 := part (mask := 13) (cnt := 3) (val := -500) (· ∈ [0, 2, 3]) ok1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := part (mask := 2) (cnt := 1) (val := 500) (· = 1) ok2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p : E.PC sh ((4 : Nat) : Fp) D2 (2 ^ 4 - 1) ((4 : Nat) : Fp) 0 := by
    convert p1.merge p2 (c := 4) (by norm_num) (by norm_num) using 1 <;> norm_num
  have h : E.Hs .bd [sh, D2, 0, ((4 : Nat) : Fp)] rb := by decide +kernel
  exact ⟨p, h, close_fact (by norm_num) p h⟩

/-- Every nonempty list has a lazy state. -/
theorem Lazy.total {F σ : Type} [Field F] (π : σ → σ) (add : σ → Nat → F → σ) (iv : σ) (g : Nat) (x : F) (xs : List F) :
    ∃ s, Lazy π add iv g (x :: xs) s := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨_, .init⟩
  | append_singleton xs y ih => obtain ⟨s, h⟩ := ih; exact ⟨_, h.ext (x := y)⟩
/-- Addition into slot i of the state. -/
def addAt {F : Type} [Field F] (s : Nat → F) (i : Nat) (x : F) : Nat → F := fun j => if j = i then s j + x else s j
/-- With that addition and any permutation, the hypotheses of Lazy.digest hold for every nonempty list. -/
theorem Lazy.met {F : Type} [Field F] (π : (Nat → F) → Nat → F) (iv : Nat → F) (g : Nat) (x : F) (xs : List F) :
    ∃ s, (∀ (s : Nat → F) i, addAt s i 0 = s) ∧ Lazy π addAt iv g (x :: xs) s :=
  (Lazy.total π addAt iv g x xs).imp fun _ h => ⟨fun s i => funext fun j => by simp [addAt], h⟩

namespace Arith
/-- The remainder γ₂ + 3 with a hint bit, or 5 without. -/
def Rem.ex (hp : Bool) : Rem := ⟨5, false, false, hp, false, by decide, by decide⟩
/-- The 2048 coefficients of ML-DSA-87, of which 75 lie outside the narrow range, meet the hypotheses of useHint_all. -/
theorem useHint_met : ∃ (y w K : Fin 2048 → Int) (r : Fin 2048 → Rem), (∀ i, 0 ≤ w i ∧ w i < 16) ∧
    (∀ i, y i = 2 * γ₂ * w i + (r i).val + q * K i) ∧ ∑ i, (r i).count = 75 ∧ ∀ i, i.1 < 75 → γ₂ < (r i).val :=
  ⟨_, fun i => i.1 % 16, fun i => i.1, fun i => .ex (i.1 < 75), fun i => by dsimp only; omega, fun _ => rfl, by decide +kernel,
    fun i h => by simp [h, Rem.ex, Rem.val, γ₂]⟩
end Arith
end LatticeNode
#print axioms LatticeNode.LongRun.closed
#print axioms LatticeNode.Lazy.met
#print axioms LatticeNode.Arith.useHint_met
