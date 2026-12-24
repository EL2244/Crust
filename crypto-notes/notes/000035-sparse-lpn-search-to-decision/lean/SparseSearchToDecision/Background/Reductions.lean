import Shared.Complexity.Machines.Time
import Shared.Cryptography.Efficient
import SparseSearchToDecision.Background.Circuits
import SparseSearchToDecision.QuantitativeDefinitions

/-!
# Plugging an oracle into a reduction

With an oracle that runs in probabilistic polynomial time, a reduction that runs in polynomial time is again such an
algorithm. With a circuit as its oracle, a reduction is a randomized circuit.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography

/-- The circuit has one copy of the oracle for each call. -/
theorem Reduction.randomCirc {X Q Y : Type} [Bits X] [Bits Q] [Bits Y] {R : Reduction X Q Y} {D : Q → F2}
    {s before after : ℕ} (asks : HasCirc R.questions before) (oracle : HasCirc D s) (ends : HasCirc R.output after) :
    RandomCirc (R.run (deterministic D)) (R.calls * s + before + after) := by
  have fixed (coins : Str R.coins) : HasCirc (fun x => R.output (x, coins, fun i => D (R.questions (x, coins) i)))
      (R.calls * s + before + after) := by
    have copies : HasCirc (fun (q : Fin R.calls → Q) i => D (q i)) (R.calls * s) :=
      (HasCirc.pi_const fun i => oracle.comp_proj (by fun_prop)).mono (by simp)
    exact (copies.comp (asks.comp_proj (f := fun x => (x, coins)) (by fun_prop))).share
      (ends.comp_proj (f := fun p : X × Str R.calls => (p.1, coins, p.2)) (by fun_prop))
  refine (RandomCirc.coins (unif _) fun coins => .pure (fixed coins)).congr fun x => ?_
  simp [Reduction.run, deterministic]

variable {α γ : Type} [Coded α] {X Q Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (Y a)]
  {T : α → ℕ} {R : ∀ a, Reduction (X a) (Q a) (Y a)} {e : γ → Tree} {a : γ → α}

/-- On parameters for which `T` is polynomial, all parts of the reduction take polynomial time. -/
theorem RunsIn.parts (h : RunsIn T R) (ha : PTime e a) (small : PBound e fun c => T (a c)) :
    (PTime e fun c => (R (a c)).coins) ∧ (PTime e fun c => (R (a c)).calls) ∧
    (PTime (ext e fun c => X (a c) × Str (R (a c)).coins) fun p => (R (a p.1)).questions p.2) ∧
    PTime (ext e fun c => X (a c) × Str (R (a c)).coins × Str (R (a c)).calls) fun p => (R (a p.1)).output p.2 :=
  ⟨h.coins.ptime ha small, h.calls.ptime ha small,
    h.questions.ptime (x := fun p : Σ c, X (a c) × Str (R (a c)).coins => ⟨a p.1, p.2⟩)
      (by ptime) (small.pull _ ptree_ext),
    h.output.ptime (x := fun p : Σ c, X (a c) × Str (R (a c)).coins × Str (R (a c)).calls => ⟨a p.1, p.2⟩)
      (by ptime) (small.pull _ ptree_ext)⟩

/-- If `T` is polynomial and the answers of the oracle can be sampled in polynomial time, then so can the output. -/
theorem RunsIn.psample (h : RunsIn T R) (ha : PTime e a) (small : PBound e fun c => T (a c))
    {D : ∀ c, Q (a c) → Law F2} {x : ∀ c, X (a c)} (oracle : PSample (ext e fun c => Q (a c)) fun p => D p.1 p.2)
    (hx : PTime e x) : PSample e fun c => (R (a c)).run (D c) (x c) := by
  obtain ⟨coins, calls, questions, output⟩ := h.parts ha small
  simp only [Reduction.run, Law.bind_eq, Law.pure_eq]
  ptime

/-- With a circuit of size `s` as its oracle, the reduction is a randomized circuit of size `(s + 1) poly(T)`. -/
theorem RunsIn.randomCirc [∀ a, Bits (X a)] [∀ a, Bits (Q a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (X a))]
    [∀ a, Coded (Idx (Q a))] [∀ a, Coded (Idx (Y a))] (h : RunsIn T R) (hX : PSpace (paddedBy T) X)
    (hQ : PSpace (paddedBy T) Q) (hY : PSpace (paddedBy T) Y) :
    ∃ c : ℕ, ∀ (a : α) (s : ℕ) (D : Q a → F2), HasCirc D s →
      RandomCirc ((R a).run (deterministic D)) ((s + 1) * (codeLength a + T a + 1) ^ c) := by
  obtain ⟨coins, calls, questions, output⟩ := h.parts (PTime.paddedBy_self (T := T)) (PTime.paddedBy_bound T).pbound
  obtain ⟨before, small_before, asks⟩ := PTime.hasCirc (f := fun a => (R a).questions) questions (by ptime) (by ptime)
  obtain ⟨after, small_after, ends⟩ := PTime.hasCirc (f := fun a => (R a).output) output (by ptime) hY
  obtain ⟨c, total⟩ := pbound_paddedBy_iff.1 ((calls.pbound.add small_before).add small_after)
  refine ⟨c, fun a s D oracle => (Reduction.randomCirc (asks a) oracle (ends a)).mono ?_⟩
  calc _ ≤ (s + 1) * ((R a).calls + before a + after a) :=
        Nat.le.intro (k := (R a).calls + s * (before a + after a)) (by ring)
    _ ≤ _ := Nat.mul_le_mul_left _ (total a)

end SparseSearchToDecision
