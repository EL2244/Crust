import Shared.Complexity.Classes.Recognized
import OTThreshold.Background.Predictors

/-! # What can be computed from what

In the library's calculus, `PTime c f` says that `f x` can be computed in polynomial time from the code `c x`. The code need
not determine `x`. So if `x` ranges over executions and `c x` is a party's view, then `PTime c f` says that this party can
compute `f`. Only at the very end is such a claim turned into an algorithm that is defined on all inputs. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {α γ : Type} {e : α → Tree} {c : γ → Tree} {U V ι J : α → Type} [∀ a, Coded (U a)] [∀ a, Coded (V a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (J a)]

/-- Whoever can compute `e` and `f` can compute `g`. -/
def Yields (e : α → Tree) (f : ∀ a, U a) (g : ∀ a, V a) : Prop :=
  ∀ ⦃γ : Type⦄ ⦃c : γ → Tree⦄ (a : γ → α),
    PTree c (fun x => e (a x)) → PTime c (fun x => f (a x)) → PTime c fun x => g (a x)

/-- Given `e`, the values `f` and `g` are the same information. -/
structure Equivalent (e : α → Tree) (f : ∀ a, U a) (g : ∀ a, V a) : Prop where
  forth : Yields e f g
  back : Yields e g f

namespace Equivalent
variable {W Z : α → Type} [∀ a, Coded (W a)] [∀ a, Coded (Z a)] {f : ∀ a, U a} {g : ∀ a, V a} {f' : ∀ a, W a} {g' : ∀ a, Z a}

theorem refl : Equivalent e f f := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem trans (h : Equivalent e f g) (h' : Equivalent e g g') : Equivalent e f g' :=
  ⟨fun _ _ a he hf => h'.forth a he (h.forth a he hf), fun _ _ a he hg => h.back a he (h'.back a he hg)⟩

theorem pull (h : Equivalent e f g) (φ : γ → α) : Equivalent (fun x => e (φ x)) (fun x => f (φ x)) fun x => g (φ x) :=
  ⟨fun _ _ a => h.forth fun x => φ (a x), fun _ _ a => h.back fun x => φ (a x)⟩

theorem pair (h : Equivalent e f g) (h' : Equivalent e f' g') : Equivalent e (fun a => (f a, f' a)) fun a => (g a, g' a) :=
  ⟨fun _ _ a he hf => (h.forth a he hf.fst).pair (h'.forth a he hf.snd),
    fun _ _ a he hg => (h.back a he hg.fst).pair (h'.back a he hg.snd)⟩

theorem with_unit : Equivalent e (fun a => (f a, ())) f := ⟨fun _ _ _ _ h => h.fst, fun _ _ _ _ h => h.pair (.const _)⟩

theorem assoc : Equivalent e (fun a => (f a, g a, f' a)) fun a => ((f a, g a), f' a) :=
  ⟨fun _ _ _ _ h => (h.fst.pair h.snd.fst).pair h.snd.snd, fun _ _ _ _ h => h.fst.fst.pair (h.fst.snd.pair h.snd)⟩

theorem shuffle : Equivalent e (fun a => ((f a, f' a), g a, g' a)) fun a => ((f a, g a), f' a, g' a) := by
  constructor <;> exact fun _ _ _ _ h => (h.fst.fst.pair h.snd.fst).pair (h.fst.snd.pair h.snd.snd)

variable [∀ a, Finite (ι a)] {f : ∀ a, ι a → U a} {g : ∀ a, ι a → V a}

theorem zip : Equivalent e (fun a => (f a, g a)) fun a i => (f a i, g a i) :=
  ⟨fun _ _ _ _ h => .lam h.fst.listed (h.fst.unlam.pair h.snd.unlam),
    fun _ _ _ _ h => .pair (.lam h.listed h.unlam.fst) (.lam h.listed h.unlam.snd)⟩

theorem pi (h : Equivalent (fun p : Σ a, ι a => e p.1) (fun p => f p.1 p.2) fun p => g p.1 p.2) : Equivalent e f g :=
  ⟨fun γ _ a he hf => .lam hf.listed (h.forth (fun p : Σ x : γ, ι (a x) => ⟨a p.1, p.2⟩) (he.pull _ ptree_ext) hf.unlam),
    fun γ _ a he hg => .lam hg.listed (h.back (fun p : Σ x : γ, ι (a x) => ⟨a p.1, p.2⟩) (he.pull _ ptree_ext) hg.unlam)⟩

end Equivalent

/-! ## Algorithms that are given the security parameter -/

section
variable {A B A' B' : ℕ → Type} [∀ κ, Coded (A κ)] [∀ κ, Coded (B κ)] [∀ κ, Coded (A' κ)] [∀ κ, Coded (B' κ)] {κ : α → ℕ}
  {f : ∀ κ, A κ → B κ} {v : ∀ a, A (κ a)}

/-- The argument of `f κ` can be computed from its value. -/
def Readable (f : ∀ κ, A κ → B κ) : Prop := Yields (fun p : Σ κ, A κ => enc p.1) (fun p => f p.1 p.2) fun p => p.2

theorem Yields.map {u : ∀ a, U a} (h : Yields (fun a => enc (κ a)) u v) (hf : Efficient f) :
    Yields (fun a => enc (κ a)) u fun a => f (κ a) (v a) := fun _ _ a hκ hu => hf.call hκ (h a hκ hu)

theorem Readable.equivalent (read : Readable f) (hf : Efficient f) :
    Equivalent (fun a => enc (κ a)) v fun a => f (κ a) (v a) :=
  ⟨Equivalent.refl.forth.map hf, fun _ _ a => read fun x => ⟨κ (a x), v (a x)⟩⟩

theorem Readable.prod {g : ∀ κ, A' κ → B' κ} (hf : Readable f) (hg : Readable g) :
    Readable fun κ (x : A κ × A' κ) => (f κ x.1, g κ x.2) := fun _ _ p hκ h =>
  (hf (fun x => ⟨(p x).1, (p x).2.1⟩) hκ h.fst).pair (hg (fun x => ⟨(p x).1, (p x).2.2⟩) hκ h.snd)

/-- A computation that works on the values of `v` is made total by a clock and a default answer. -/
theorem Yields.exists_efficient {Z : Type} [Coded Z] [Nonempty Z] {z : α → Z} (h : Yields (fun a => enc (κ a)) v z)
    (hZ : Recognized (enc : Unit → Tree) fun _ => Z := by ptime) :
    ∃ g : ∀ κ, A κ → Z, Efficient g ∧ ∀ a, g (κ a) (v a) = z a := by
  let input (x : α) : Σ κ, A κ := ⟨κ x, v x⟩
  have read : PTime (fun x => enc (encode (input x))) input := .of_encode PTree.self
  obtain ⟨M, c, outputs⟩ := PTime.exists_machine (x := fun x => encode (input x)) (y := fun x => encode (z x))
    (h (fun x => x) (PTree.fst read) (PTree.snd read)).encode
  have recognized : Recognized (enc : (Σ κ, A κ) → Tree) fun _ => Z := hZ.pull (fun _ => ()) (.const _)
  let clocked (p : Σ κ, A κ) : Z :=
    (ofPrefix Z ((M.result (encode p) (((encode p).length + 2) ^ c)).getD [])).getD (Classical.arbitrary Z)
  have fast : PTime enc clocked := by unfold clocked; ptime
  refine ⟨fun κ v => clocked ⟨κ, v⟩, fast.polyTime, fun x => show clocked (input x) = z x from ?_⟩
  simp only [clocked, TuringMachine.result_eq_some.2 (outputs x), Option.getD_some, ofPrefix_encode]

end

/-! ## Tables and sequences -/

/-- A subroutine is called on a parameter and an argument that can be computed. -/
theorem ptime_on {β : (Σ a, U a) → Type} [∀ p, Coded (β p)] {f : ∀ p, β p} (h : PTime (ext e U) f) (a : γ → α)
    {u : ∀ x, U (a x)} (ha : PTree c fun x => e (a x)) (hu : PTime c u) : PTime c fun x => f ⟨a x, u x⟩ :=
  h.pull (fun x => ⟨a x, u x⟩) (ha.node hu)

section
variable [∀ a, Finite (ι a)] [∀ a, Finite (J a)]

theorem ptime_column {m : ∀ a, J a → ι a → U a} (h : PTime e m) : PTime (ext e ι) fun p j => m p.1 j p.2 := by
  have := h.listed
  ptime

theorem ptime_reindex {φ : ∀ a, ι a → J a} (h : PTime e φ) : PTime (ext e fun a => J a → U a) fun p i => p.2 (φ p.1 i) := by
  have := h.listed
  ptime

theorem ptime_of_columns {m : ∀ a, J a → ι a → U a} (hJ : Listed e J) (hι : Listed e ι)
    (h : PTime (ext e ι) fun p j => m p.1 j p.2) : PTime e m :=
  .lam hJ (ptime_column (m := fun a i j => m a j i) (.lam hι h))

end

theorem ptime_index {n : α → ℕ} : PTime (ext e fun a => Fin (n a)) fun p => p.2.val := by ptime

theorem ptime_of_ofFn {n : α → ℕ} {m : ∀ a, Fin (n a) → U a} (h : PTime e fun a => List.ofFn (m a)) : PTime e m :=
  .lam (.fin (h.length.congr fun _ => List.length_ofFn.symm)) <| .of_some <|
    (PTime.getElem? (h.weaken (ι := fun a => Fin (n a))) ptime_index).congr fun p => by simp

theorem readable_ofFn {X : Type} [Coded X] {n : ℕ → ℕ} : Readable fun κ (x : Fin (n κ) → X) => List.ofFn x :=
  fun _ _ _ _ => ptime_of_ofFn

/-- The first `k` terms of a sequence. -/
def before {M : Type} (m : ℕ → M) (k : ℕ) : Fin k → M := fun j => m j

/-- A list that grows by one term at a time. -/
theorem eq_ofFn_before {M : Type} {l : ℕ → List M} {m : ℕ → M} {n : ℕ} (start : l 0 = [])
    (step : ∀ k < n, l k = .ofFn (before m k) → l (k + 1) = l k ++ [m k]) : l n = .ofFn (before m n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    replace ih := ih fun k lt => step k (Nat.lt_succ_of_lt lt)
    rw [step n n.lt_succ_self ih, ih, List.ofFn_succ_last]
    rfl

theorem ptime_entry {m : ∀ a, ℕ → U a} {k j : α → ℕ} (h : PTime e fun a => before (m a) (k a)) (hj : PTime e j)
    (lt : ∀ a, j a < k a) : PTime e fun a => m a (j a) :=
  PTime.app (fun a => before (m a) (k a)) (fun a => ⟨j a, lt a⟩) h hj

/-- A stretch of a known sequence, starting at position `d`. -/
theorem ptime_stretch {m m' : ∀ a, ℕ → U a} {k d l : α → ℕ} (h : PTime e fun a => before (m a) (k a)) (hd : PTime e d)
    (hl : PTime e l) (le : ∀ a, d a + l a ≤ k a) (same : ∀ a, ∀ j < l a, m' a j = m a (d a + j)) :
    PTime e fun a => before (m' a) (l a) :=
  .lam (.fin hl) <| PTime.congr (ptime_entry (m := fun p : Σ a, Fin (l a) => m p.1) h.weaken
    (hd.weaken.addNat ptime_index) fun p => (Nat.add_lt_add_left p.2.2 _).trans_le (le p.1)) fun p => same p.1 p.2 p.2.2

end OTThreshold
