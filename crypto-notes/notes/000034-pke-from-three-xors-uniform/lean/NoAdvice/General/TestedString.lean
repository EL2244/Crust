import NoAdvice.General.SameCode
import NoAdvice.General.Sizes

/-! # Public strings that are tested

The generator and the noisy tables are built on set systems, which are read from public random strings. An algorithm
tests that a string describes a suitable set system, and nearly every string does. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

variable {α γ : Type} {e : α → Unif.Tree} {e' : γ → Unif.Tree} {J : α → ℕ}

/-- A public random string of `w a` bits, and a test that all but a fraction 2^-J of the strings pass. -/
structure TestedString (e : α → Unif.Tree) (J : α → ℕ) : Type where
  w : α → ℕ
  passes : (Σ a, V (w a)) → Prop
  length : PTime e w
  test : PDec (ext e fun a => V (w a)) passes
  rare : ∀ a, Rare (J a) fun y : V (w a) => ¬passes ⟨a, y⟩

namespace TestedString
variable (S : TestedString e J)

/-- A parameter together with a string that has passed the test. -/
abbrev Passed : Type := {x // S.passes x}

abbrev code : S.Passed → Unif.Tree := sub (ext e fun a => V (S.w a)) S.passes

theorem expSize {n : α → ℕ} (h : ExpSize e n) : ExpSize S.code fun x => n x.1.1 :=
  (h.string S.length).comp Subtype.val

/-- The string is read from the beginning of a list. -/
def read (a : α) (y : List F2) : Σ a, V (S.w a) := ⟨a, prefixOf _ y⟩

theorem ptree_read {ψ : γ → α} {y : γ → List F2} (hψ : PTree e' fun x => e (ψ x)) (hy : PTime e' y) :
    PTree e' fun x => ext e (fun a => V (S.w a)) (S.read (ψ x) (y x)) :=
  have := S.length.pull ψ hψ
  hψ.node (show PTime e' fun x => prefixOf (S.w (ψ x)) (y x) by unfold prefixOf; ptime)

theorem rare_read {a : α} {B : ℕ} (long : S.w a ≤ B) :
    Rare (J a) fun y : V B => ¬S.passes (S.read a (List.ofFn y)) :=
  (pr_of_unif (law_prefixOf long) fun y => ¬S.passes ⟨a, y⟩).trans_le (S.rare a)

/-- A string that has passed the test still passes it after a change of the data that the code omits. -/
theorem exists_same [HasInput γ] {ok : Premise α} (ψ : γ → S.Passed) (h : UpToCode e ok e' fun x => (ψ x).1.1) :
    ∃ ψ' : γ → S.Passed, (∀ x, S.code (ψ' x) = S.code (ψ x)) ∧ ok e' fun x => (ψ' x).1.1 := by
  obtain ⟨φ, same, holds⟩ := h
  have copy {n n' : ℕ} (eq : n = n') (y : V n') : ∃ y' : V n, enc y' = enc y := by
    subst eq
    exact ⟨y, rfl⟩
  choose y eq using fun x => copy (same_number S.length (same x)) (ψ x).1.2
  have codes (x) : ext e (fun a => V (S.w a)) ⟨φ x, y x⟩ = ext e (fun a => V (S.w a)) (ψ x).1 :=
    congrArg₂ Unif.Tree.node (same x) (eq x)
  exact ⟨fun x => ⟨⟨φ x, y x⟩, (same_test S.test (codes x)).2 (ψ x).2⟩, codes, holds⟩

end TestedString
end NoAdvice
