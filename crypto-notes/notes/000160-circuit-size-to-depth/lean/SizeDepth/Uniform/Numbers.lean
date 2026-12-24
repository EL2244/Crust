import SizeDepth.Uniform.Logic
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Pull

/-!
# Numbers that formulas can check

A formula has one bit of output. It handles a number by guessing it and checking the guess on the side.
-/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω Ω' ι κ ν : Type} [Coded ι] [Coded κ] [Coded ν] [DecidableEq ν] {e : Ω → Tree} {e' : Ω' → Tree}
  {x : Ω → ι → Bool} {d g f f' n w : Ω → ℕ}

/-- Uniform formulas decide whether a proposed number is `f ω`. -/
def Checkable (e : Ω → Tree) (f : Ω → ℕ) (ν : Type) [Coded ν] [DecidableEq ν] (x : Ω → ι → Bool) (d g : Ω → ℕ) : Prop :=
  Definable (ext e fun _ => Binary ℕ) (fun p => f p.1 = p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1

/-- Uniform formulas decide, given `i`, whether a proposed number is `f ω i`. -/
def CheckableSeq (e : Ω → Tree) (f : Ω → ℕ → ℕ) (ν : Type) [Coded ν] [DecidableEq ν] (x : Ω → ι → Bool) (d g : Ω → ℕ) :
    Prop :=
  Checkable (ext e fun _ => Binary ℕ) (fun p => f p.1 p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1

/-- The second part of an input may be computed, by formulas, from the first part and something else. -/
theorem Definable.subst_right {κ' : Type} [Coded κ'] {P : Ω → Prop} {y : Ω → κ → Bool} {y' : Ω → κ' → Bool}
    (h : Definable e P ν (fun ω => Sum.elim (x ω) (y ω)) d g)
    (hy : Definable (ext e fun _ => κ) (fun p => y p.1 p.2 = true) ν (fun p => Sum.elim (x p.1) (y' p.1))
      (fun p => d p.1) fun p => g p.1) :
    Definable e P ν (fun ω => Sum.elim (x ω) (y' ω)) d g := by
  have side : PDec (ext e fun _ => ι ⊕ κ) fun p => p.2.isLeft = true :=
    .sumCases (f := fun _ s => s.isLeft = true) .var (.const (true = true)) (.const (false = true))
  have var : PTime (ext e fun _ => ι ⊕ κ) fun p => p.2 := .var
  have left : PTime (sub (ext e fun _ => ι ⊕ κ) fun p => p.2.isLeft = true) fun p => p.1.2.getLeft p.2 :=
    .of_some (var.getLeft?.restrict.congr fun ⟨⟨_, .inl _⟩, _⟩ => rfl)
  have right : PTime (sub (ext e fun _ => ι ⊕ κ) fun p => ¬p.2.isLeft = true)
      fun p => p.1.2.getRight (Sum.not_isLeft.1 p.2) :=
    .of_some (var.getRight?.restrict.congr fun | ⟨⟨_, .inl _⟩, h⟩ => (h rfl).elim | ⟨⟨_, .inr _⟩, _⟩ => rfl)
  refine h.subst (.branch side ((Definable.lookup (left.inl (γ := fun _ => κ'))).congr ?_)
    ((hy.pull (fun p : {p : Σ _ : Ω, ι ⊕ κ // ¬p.2.isLeft = true} => ⟨p.1.1, p.1.2.getRight (Sum.not_isLeft.1 p.2)⟩)
      (.ext_mk (by ptree) right)).congr ?_))
  exacts [fun ⟨⟨_, .inl _⟩, _⟩ => .rfl, fun | ⟨⟨_, .inl _⟩, h⟩ => (h rfl).elim | ⟨⟨_, .inr _⟩, _⟩ => .rfl]

namespace Checkable

theorem pull (h : Checkable e f ν x d g) (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) :
    Checkable e' (fun ω => f (φ ω)) ν (fun ω => x (φ ω)) (fun ω => d (φ ω)) fun ω => g (φ ω) :=
  Definable.pull h (fun p : Σ _ : Ω', Binary ℕ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Binary ℕ)

theorem congr (h : Checkable e f ν x d g) (eq : ∀ ω, f' ω = f ω) : Checkable e f' ν x d g := (funext eq : f' = f) ▸ h

theorem of_btime (h : BTime e f) : Checkable e f ν x d g := Definable.of_pdec (.eqBinary h.weaken PTime.var)

theorem eq (h : Checkable e f ν x d g) (hn : BTime e n) : Definable e (fun ω => f ω = n ω) ν x d g :=
  Definable.pull h (fun ω => ⟨ω, ⟨n ω⟩⟩) (PTime.ptree_ext hn)

/-- More input does no harm. -/
theorem inl {y : Ω → κ → Bool} (h : Checkable e f ν x d g) : Checkable e f ν (fun ω => Sum.elim (x ω) (y ω)) d g :=
  Definable.subst h ((Definable.lookup (i := fun p : Σ _ : (Σ _ : Ω, Binary ℕ), ι => (.inl p.2 : ι ⊕ κ)) (by polytime)).congr
    fun _ => .rfl)

/-- A case distinction on the short data. -/
theorem branch {Q : Ω → Prop} (hQ : PDec e Q)
    (yes : Checkable (sub e Q) (fun p => f p.1) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1)
    (no : Checkable (sub e fun ω => ¬Q ω) (fun p => f p.1) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Checkable e f ν x d g :=
  Definable.branch hQ.weaken
    (Definable.pull yes (fun p : {p : Σ _ : Ω, Binary ℕ // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self)
    (Definable.pull no (fun p : {p : Σ _ : Ω, Binary ℕ // ¬Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self)

/-- A number is checked digit by digit. -/
theorem of_bits {Q : Ω → ℕ → Prop} (hw : PTime e w) (short : HasBits w d) (lt : ∀ ω, f ω < 2 ^ w ω)
    (h : Definable (ext e fun _ => Binary ℕ) (fun p => Q p.1 p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1)
    (digit : ∀ ω, ∀ l < w ω, Q ω l ↔ (f ω).testBit l = true) : Checkable e f ν x d g := by
  refine Definable.congr (P := fun p => p.2.val < 2 ^ w p.1 ∧ ∀ l < w p.1, Q p.1 l ↔ p.2.val.testBit l = true)
    (.and (.of_pdec (by polytime)) (.forall_lt hw.btime.weaken (short.comp _)
      (.iff (h.pull (fun q : Σ _ : (Σ _ : Ω, Binary ℕ), Binary ℕ => ⟨q.1.1, q.2⟩) (by ptree))
        (.of_pdec (by polytime [ptime_testBit]))))) fun ⟨ω, a⟩ => ⟨?_, ?_⟩
  · exact fun (eq : f ω = a.val) => eq ▸ ⟨lt ω, digit ω⟩
  · refine fun ⟨small, same⟩ => Nat.eq_of_testBit_eq fun l => ?_
    rcases Nat.lt_or_ge l (w ω) with low | high
    · exact Bool.eq_iff_iff.2 ((digit ω l low).symm.trans (same l low))
    · have := Nat.pow_le_pow_right Nat.two_pos high
      rw [Nat.testBit_lt_two_pow ((lt ω).trans_le this), Nat.testBit_lt_two_pow (small.trans_le this)]

/-- **Guess and check.** A formula may use a number of `O(d)` bits that it can check. -/
theorem guess {P : Ω → ℕ → Prop} (hf : Checkable e f ν x d g) (hn : BTime e n) (short : HasBits n d) (lt : ∀ ω, f ω < n ω)
    (h : Definable (ext e fun _ => Binary ℕ) (fun p => P p.1 p.2.val) ν (fun p => x p.1) (fun p => d p.1) fun p => g p.1) :
    Definable e (fun ω => P ω (f ω)) ν x d g :=
  (Definable.exists_lt (P := fun ω a => f ω = a ∧ P ω a) hn short (.and hf h)).congr fun ω =>
    ⟨fun holds => ⟨_, lt ω, rfl, holds⟩, fun ⟨_, _, eq, holds⟩ => eq ▸ holds⟩

/-- The same for a fixed number of numbers. -/
theorem guess_all {ρ : Type} [Finite ρ] [Coded ρ] {f : Ω → ρ → ℕ} {P : Ω → (ρ → ℕ) → Prop}
    (hf : ∀ r, Checkable e (fun ω => f ω r) ν x d g) (hn : BTime e n) (short : HasBits n d) (lt : ∀ ω r, f ω r < n ω)
    (h : Definable (ext e fun _ => ρ → Binary ℕ) (fun p => P p.1 fun r => (p.2 r).val) ν (fun p => x p.1) (fun p => d p.1)
      fun p => g p.1) :
    Definable e (fun ω => P ω (f ω)) ν x d g := by
  classical
  have filled (l : List ρ) : Definable (ext e fun _ => ρ → Binary ℕ)
      (fun p => P p.1 fun r => if r ∈ l then f p.1 r else (p.2 r).val) ν (fun p => x p.1) (fun p => d p.1)
      fun p => g p.1 := by
    induction l with
    | nil => exact h.congr (by simp)
    | cons s l ih =>
      refine (guess (P := fun p a => P p.1 fun r => if r ∈ l then f p.1 r else (if r = s then ⟨a⟩ else p.2 r).val)
        ((hf s).pull Sigma.fst ptree_ext) hn.weaken (short.comp _) (fun p => lt p.1 s)
        (ih.pull (fun q : Σ _ : (Σ _ : Ω, ρ → Binary ℕ), Binary ℕ => ⟨q.1.1, fun r => if r = s then q.2 else q.1.2 r⟩)
          ((ptree_ext.pull _ ptree_ext).node (PTime.pi_const fun r => ?_)))).congr fun p => ?_
      · exact .ite (.const _) .var (by polytime)
      · exact iff_of_eq (congrArg _ (funext fun r => by by_cases r = s <;> simp [*]))
  exact ((filled (allOf ρ)).pull (fun ω => ⟨ω, fun _ => ⟨0⟩⟩) (PTime.ptree_ext (.const _))).congr (by simp)

/-- A function of a fixed number of checkable numbers. -/
theorem comp_all {ρ : Type} [Finite ρ] [Coded ρ] {f : Ω → ρ → ℕ} {F : Ω → (ρ → ℕ) → ℕ}
    (h : Checkable (ext e fun _ => ρ → Binary ℕ) (fun p => F p.1 fun r => (p.2 r).val) ν (fun p => x p.1) (fun p => d p.1)
      fun p => g p.1)
    (hf : ∀ r, Checkable e (fun ω => f ω r) ν x d g) (hn : BTime e n) (short : HasBits n d) (lt : ∀ ω r, f ω r < n ω) :
    Checkable e (fun ω => F ω (f ω)) ν x d g :=
  guess_all (P := fun (p : Σ _ : Ω, Binary ℕ) v => F p.1 v = p.2.val) (fun r => (hf r).pull Sigma.fst ptree_ext) hn.weaken
    (short.comp _) (fun p => lt p.1)
    (Definable.pull h (fun q : Σ _ : (Σ _ : Ω, Binary ℕ), ρ → Binary ℕ => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) (by ptree))

end Checkable

namespace CheckableSeq

variable {F : Ω → ℕ → ℕ}

theorem pull (h : CheckableSeq e F ν x d g) (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) :
    CheckableSeq e' (fun ω => F (φ ω)) ν (fun ω => x (φ ω)) (fun ω => d (φ ω)) fun ω => g (φ ω) :=
  Checkable.pull h (fun p : Σ _ : Ω', Binary ℕ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Binary ℕ)

/-- An equation about a term of the sequence, under any number of quantifiers. -/
theorem eq (h : CheckableSeq e F ν x d g) {φ : Ω' → Ω} {i a : Ω' → ℕ} (hφ : PTree e' fun ω => e (φ ω) := by ptree)
    (hi : BTime e' i := by polytime) (ha : BTime e' a := by polytime) :
    Definable e' (fun ω => F (φ ω) (i ω) = a ω) ν (fun ω => x (φ ω)) (fun ω => d (φ ω)) fun ω => g (φ ω) :=
  (Checkable.pull h (fun ω => ⟨φ ω, ⟨i ω⟩⟩) (hφ.node hi)).eq ha

/-- The term at a checkable position. -/
theorem comp (h : CheckableSeq e F ν x d g) (hf : Checkable e f ν x d g) (hn : BTime e n) (short : HasBits n d)
    (lt : ∀ ω, f ω < n ω) : Checkable e (fun ω => F ω (f ω)) ν x d g :=
  Checkable.guess (P := fun (p : Σ _ : Ω, Binary ℕ) a => F p.1 a = p.2.val) (hf.pull Sigma.fst ptree_ext) hn.weaken
    (short.comp _) (fun p => lt p.1) h.eq

end CheckableSeq

end SizeDepth
