import Shared.Probability.Basic
import Shared.Quantum.Permutation.Databases
import QuantumLubyRackoff.Xor
import QuantumLubyRackoff.FiveRounds.Forests
import QuantumLubyRackoff.FiveRounds.Rigid

/-! # Good databases (Section 11.1)

The key is the pair (f₁, f₅) of outer functions, and an ideal entry is a plaintext (ℓ, r) with its ciphertext (u, d).
Together they determine a = ℓ + f₁ r and c = u + f₅ d. The two ends of the network are symmetric, so we number them: the side
`false` has f₁, the plaintext, a and r, and the side `true` has f₅, the ciphertext, c and d. A query `(s, x)` gives the block
`x` on the side `s`. The comments speak of forward queries, but every lemma covers both directions. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Finset Shared.Quantum

abbrev Key (G : Type) : Type := (G → G) × (G → G)

abbrev Entry (G : Type) : Type := (G × G) × (G × G)

/-- The ideal world has a uniform permutation of the blocks. -/
abbrev ideal (G : Type) := IdealOracle.permutation (G × G)

/-- The component of a key or an entry on the side `s`. -/
def pick {α : Type} (s : Bool) (p : α × α) : α := if s then p.2 else p.1

variable {G : Type} {s : Bool} {x : G × G} {I J : Finset (Entry G)}

@[simp] theorem pick_entry (s : Bool) (x y : G × G) : pick s ((ideal G).entry (s, x) y) = x := by cases s <;> rfl

@[simp] theorem pick_not_entry (s : Bool) (x y : G × G) : pick (!s) ((ideal G).entry (s, x) y) = y := by cases s <;> rfl

theorem entry_pick (s : Bool) (e : Entry G) : (ideal G).entry (s, pick s e) (pick (!s) e) = e := by cases s <;> rfl

/-- The right half r or d of an entry. It does not depend on the key. -/
def half (s : Bool) (e : Entry G) : G := (pick s e).2

/-- The graph with an edge (r, d) for each entry has no cycle. -/
def IsForest [DecidableEq G] (I : Finset (Entry G)) : Prop := Acyclic (half false) (half true) I

theorem isForest_iff [DecidableEq G] (s : Bool) : IsForest I ↔ Acyclic (half s) (half !s) I := by
  cases s
  exacts [Iff.rfl, ⟨Acyclic.symm, Acyclic.symm⟩]

variable [AddCommGroup G] {k : Key G}

/-- The left half of a block after the outer round on the side `s`. -/
def mix (k : Key G) (s : Bool) (x : G × G) : G := x.1 + pick s k x.2

@[simp] theorem mix_mix [Module (ZMod 2) G] (k : Key G) (s : Bool) (l r : G) : mix k s (mix k s (l, r), r) = l :=
  cancel_xor_right _ _

theorem mix_injective (k : Key G) (s : Bool) : Function.Injective fun x => (mix k s x, x.2) :=
  (leftRound (pick s k)).injective

/-- The word a or c of an entry. -/
def word (k : Key G) (s : Bool) (e : Entry G) : G := mix k s (pick s e)

def IsRigid (k : Key G) (I : Finset (Entry G)) : Prop := Rigid (word k false) (word k true) I

theorem isRigid_iff (s : Bool) : IsRigid k I ↔ Rigid (word k s) (word k !s) I := by
  cases s
  exacts [Iff.rfl, ⟨Rigid.symm, Rigid.symm⟩]

theorem IsRigid.injOn (h : IsRigid k I) (s : Bool) : Set.InjOn (word k s) I := ((isRigid_iff s).1 h).left

/-- The query has the same word a as an entry of the database. -/
def Repeats (k : Key G) (s : Bool) (x : G × G) (I : Finset (Entry G)) : Prop := ∃ e ∈ I, word k s e = mix k s x

/-- **Definition 11.1.** -/
def Good [DecidableEq G] (k : Key G) (I : Finset (Entry G)) : Prop := IsRigid k I ∧ IsForest I

theorem good_empty [DecidableEq G] : Good k ∅ := ⟨rigid_empty, acyclic_empty⟩

theorem Good.mono [DecidableEq G] (h : Good k I) (sub : J ⊆ I) : Good k J := ⟨Rigid.mono h.1 sub, Acyclic.mono h.2 sub⟩

/-! ## What is used about the key -/

variable [Fintype G]

/-- Each outer function is XOR-universal, even given the other. -/
def Universal (keys : Law (Key G)) : Prop := ∀ (s : Bool) {w w' : G}, w ≠ w' → ∀ target : (G → G) → G,
  (keys.pr fun k => pick s k w + pick s k w' = target (pick (!s) k)) = 1 / Fintype.card G

theorem universal_prod {f₁ f₅ : Law (G → G)} (h₁ : XorUniversal f₁) (h₅ : XorUniversal f₅) : Universal (f₁.prod f₅) := by
  intro s w w' ne target
  have each {F : Law (G → G)} (h : XorUniversal F) (v : G) : (F.pr fun f => f w + f w' = v) = 1 / Fintype.card G := by
    rw [← pr_unif_eq v, ← h w w' ne, Law.pr_map]
  cases s
  · exact (f₁.pr_prod' f₅ _).trans ((f₅.ex_congr fun f => each h₁ (target f)).trans (f₅.ex_const _))
  · exact (f₁.pr_prod f₅ _).trans ((f₁.ex_congr fun f => each h₅ (target f)).trans (f₁.ex_const _))

/-- Two distinct blocks get the same word with probability 0 if their right halves agree, and 1/N otherwise. -/
theorem Universal.pr_mix_eq [DecidableEq G] [Module (ZMod 2) G] {keys : Law (Key G)} (h : Universal keys) (s : Bool)
    (x x' : G × G) : (keys.pr fun k => mix k s x = mix k s x') =
      if x.2 = x'.2 then if x = x' then 1 else 0 else 1 / (Fintype.card G : ℝ) := by
  split_ifs with right equal
  · simp [equal]
  · exact keys.pr_eq_zero fun k same => equal (mix_injective k s (Prod.ext same right))
  · rw [← h s right fun _ => x.1 + x'.1]
    refine keys.pr_congr fun k => ?_
    unfold mix
    constructor <;> intro same <;> linear_combination (norm := cancel_xor) same

end QuantumLubyRackoff.Five
