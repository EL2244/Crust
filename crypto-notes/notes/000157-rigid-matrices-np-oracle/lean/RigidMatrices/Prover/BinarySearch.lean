import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Classes.RecognizedNumbers

/-!
# Binary search with an NP oracle

If "`t` is at most `M`" is in NP, then the oracle finds the number `M`, one binary digit at a time. In particular it
finds the largest number with a property in NP. Numbers have polynomially many digits, so any witness can be treated as
one, and this one procedure serves for both the binary search and the prefix search of the paper.

We use the shared library's calculus for polynomial time. The machine is given the code `e a` of its parameters `a`.
`PTime e f` says that it computes `f a`, and `BTime e f` that it computes the number `f a` in binary. `PIn e p NP` says
that `p a` is an NP question about the code.
-/

noncomputable section

namespace RigidMatrices

open Complexity Classical

variable {α : Type} {e : α → Tree} {T : Lang} {L M n : α → ℕ} {q : α → ℕ → Prop} {β : α → Type} [∀ a, Coded (β a)]

/-- `f` is computed in polynomial time with an oracle for `T`. -/
abbrev WithOracle (T : Lang) (e : α → Tree) (f : ∀ a, β a) : Prop := OTime e f fun _ x => decide (x ∈ T)

/-- The code of the parameters together with one more number, in binary. -/
abbrev withNumber (e : α → Tree) : (Σ _ : α, Binary ℕ) → Tree := ext e fun _ => Binary ℕ

/-- A result that has been written next to the input can be read. -/
theorem ptime_last_result (e : α → Tree) (f : ∀ a, β a) : PTime (fun a => ext e β ⟨a, f a⟩) f := PTree.self.snd

namespace WithOracle

/-- The machine first computes another code, and then works on that. -/
theorem trans {code : α → Tree} {f : ∀ a, β a} (first : WithOracle T e code) (hf : WithOracle T code f) :
    WithOracle T e f :=
  OTime.andThen first (OTime.pull hf id PTree.self.snd)

/-- The machine writes a result next to its input. -/
theorem keep {f : ∀ a, β a} (hf : WithOracle T e f) : WithOracle T e fun a => ext e β ⟨a, f a⟩ :=
  OTime.andThen hf (PTime.oTime PTree.self)

/-- An array is computed entry by entry. -/
theorem array {f : ∀ a, Fin (n a) → β a} (hn : WithOracle T e n)
    (hf : WithOracle T (ext e fun a => Fin (n a)) fun x => f x.1 x.2) : WithOracle T e f := by
  have of_list {e : α → Tree} {l : ∀ a, List (β a)} (same : ∀ a, l a = (List.finRange (n a)).map (f a))
      (hl : PTime e l) : PTime e f := by
    have length : PTime e n := hl.length.congr (by simp [same])
    exact PTime.congr (f := fun a (i : Fin (n a)) => (l a)[i.val]'(by simp [same])) (by polytime) (by simp [same])
  have list := OTime.map (f := f) (O := fun _ x => decide (x ∈ T)) (ptime_last_result e n).finRange
    (OTime.pull hf id (PTree.self.fst.fst.node PTree.self.snd))
  exact OTime.andThen hn (list.andThen (of_list (fun _ => rfl) (ptime_last_result _ _)).oTime)

end WithOracle

/-- An NP verifier can guess a number. -/
theorem pIn_exists_le (hL : BTime e L) (hq : PIn (withNumber e) (fun x => q x.1 x.2.val) NP) :
    PIn e (fun a => ∃ w ≤ L a, q a w) NP := by
  obtain ⟨b, hb, short⟩ := SmallIf.le_binary hL
  have guess := PIn.exists_short (C := NP) (q := fun a (w : Binary ℕ) => w.val ≤ L a ∧ q a w.val) .binaryNat
    (.guard (.leBinary (.val .var) hL.weaken) hq) hb fun a w h => ⟨w, short a w h.1, h⟩
  exact (guess.mono (withWitness_withWitness (C := P)).le).congr fun a =>
    ⟨fun ⟨w, h⟩ => ⟨⟨w⟩, h⟩, fun ⟨w, h⟩ => ⟨w.val, h⟩⟩

/-- One comparison gives the next binary digit. -/
theorem next_digit (M j : ℕ) : M / 2 ^ j =
    if (2 * (M / 2 ^ (j + 1)) + 1) * 2 ^ j ≤ M then 2 * (M / 2 ^ (j + 1)) + 1 else 2 * (M / 2 ^ (j + 1)) := by
  simp only [← Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  generalize M / 2 ^ j = x
  split_ifs <;> omega

variable (hard : HardFor NP T)
include hard

/-- **Binary search.** The oracle finds a number `M`, if lower bounds on it have certificates. -/
theorem binary_search (hL : BTime e L) (le : ∀ a, M a ≤ L a)
    (h : PIn (withNumber e) (fun x => x.2.val ≤ M x.1) NP) : WithOracle T e fun a => Binary.mk (M a) := by
  obtain ⟨k, hk, lt⟩ := hL.exists_length
  obtain ⟨b, hb, short⟩ := SmallIf.le_binary hL
  -- After `i` steps we know the first `i` of the `k` digits. We ask whether the next one is a one.
  have question : BTime (ext (ext e fun _ => ℕ) fun _ => Binary ℕ) fun x =>
    (2 * x.2.val + 1) * 2 ^ (k x.1.1 - (x.1.2 + 1)) := by polytime
  have ask := hard.oTime (h.pull (fun x : Σ _ : Σ _ : α, ℕ, Binary ℕ =>
    ⟨x.1.1, ⟨(2 * x.2.val + 1) * 2 ^ (k x.1.1 - (x.1.2 + 1))⟩⟩) (PTree.self.fst.fst.node question))
  have step := ask.apply (fun x answer => Binary.mk (if answer = true then 2 * x.2.val + 1 else 2 * x.2.val))
    (show BTime _ _ by polytime)
  have start : PTime e fun a => Binary.mk (M a / 2 ^ k a) :=
    (PTime.const (Binary.mk 0)).congr fun a => congrArg Binary.mk (Nat.div_eq_of_lt ((le a).trans_lt (lt a)))
  refine (OTime.recurrence_of_small (σ := fun a i => Binary.mk (M a / 2 ^ (k a - i)))
    (fun a i x => ⟨if (2 * x.val + 1) * 2 ^ (k a - (i + 1)) ≤ M a then 2 * x.val + 1 else 2 * x.val⟩)
    (fun a i hi => ?_) hk start (step.congr (by simp)) hb
    fun a i _ => short a _ ((Nat.div_le_self _ _).trans (le a))).congr (by simp)
  simpa only [show k a - i = k a - (i + 1) + 1 by omega, Binary.mk.injEq] using next_digit (M a) (k a - (i + 1))

/-- The oracle finds the largest number with a property in NP. -/
theorem exists_largest (hL : BTime e L) (hq : PIn (withNumber e) (fun x => q x.1 x.2.val) NP)
    (solvable : ∀ a, ∃ v ≤ L a, q a v) :
    ∃ w : α → ℕ, (WithOracle T e fun a => Binary.mk (w a)) ∧
      ∀ a, w a ≤ L a ∧ q a (w a) ∧ ∀ v ≤ L a, q a v → v ≤ w a := by
  have largest (a : α) : ∃ w ≤ L a, q a w ∧ ∀ v ≤ L a, q a v → v ≤ w :=
    have ⟨_, le, h⟩ := solvable a
    ⟨_, Nat.findGreatest_le _, Nat.findGreatest_spec le h, fun _ => Nat.le_findGreatest⟩
  choose w le good above using largest
  -- A lower bound on `w` is certified by a number above it that has the property.
  have certified := pIn_exists_le (e := withNumber e) (q := fun x v => x.2.val ≤ v ∧ q x.1 v) hL.weaken
    (.guard (.leBinary (.val PTime.var.weaken) (.val .var)) (hq.pull _ (ptree_ext.ext_map _)))
  refine ⟨w, binary_search hard hL le (certified.congr fun x => ?_), fun a => ⟨le a, good a, above a⟩⟩
  exact ⟨fun below => ⟨_, le _, below, good _⟩, fun ⟨v, bound, below, h⟩ => below.trans (above _ v bound h)⟩

end RigidMatrices
