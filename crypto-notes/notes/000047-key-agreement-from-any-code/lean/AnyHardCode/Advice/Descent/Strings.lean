import AnyHardCode.Protocol.Strings
import Shared.Complexity.Classes.OracleCalculus

/-! # Protocol strings

The parties of a uniform protocol are promised a well-formed input. To give a meaning to every string, they read their input
from its front, and stop when they have used up their time or have said too much. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography OnStrings

variable {I : Type} [Coded I] {P : I → BitAgreement}

/-! ## Machines with a clock -/

/-- The code that stands at the front of a string. -/
private def front (z : Word) : Complexity.Tree := (Complexity.Tree.parse z).fst

private theorem front_encode (x : I) (padding : Word) : front (encode x ++ padding) = enc x := by
  rw [front, encode, Complexity.Tree.parse_word_append]
  rfl

private theorem ptime_front : PTime enc front := (PTree.parse PTime.self).fst

private theorem exists_function {A Y : Type} [Coded A] [Coded Y] [Inhabited Y] {f : I → A → Y} (time : Efficient f)
    (hY : Recognized enc fun _ : Complexity.Tree => Y := by ptime) :
    ∃ g : Word → A → Y, Efficient g ∧ ∀ x padding, g (encode x ++ padding) = f x := by
  obtain ⟨g, total, agrees⟩ := (efficient_iff.1 time).exists_on_trees default hY
  refine ⟨fun z a => g (.node (front z) (enc a)), efficient_iff.2 (total.pull _ (PTree.node ptime_front.weaken PTime.var)),
    fun x padding => ?_⟩
  simp only [front_encode]
  exact funext fun a => agrees ⟨x, a⟩

private theorem exists_law {μ : I → Law Word} (time : Samplable μ) :
    ∃ ν : Word → Law Word, Samplable ν ∧ ∀ x padding, ν (encode x ++ padding) = μ x := by
  obtain ⟨r, f, hr, hf, draws⟩ := samplable_iff.1 time
  obtain ⟨coins, count, same⟩ := hr.exists_on_trees 0
  obtain ⟨g, total, agrees⟩ := hf.exists_on_trees []
  refine ⟨fun z => law fun c : Str (coins (front z)) => g (.node (front z) (enc c)), samplable_iff.2
    ⟨_, _, count.pull front ptime_front, by exact total.pull _ (PTree.node ptime_front.weaken PTime.var), fun _ => rfl⟩,
    fun x padding => ?_⟩
  beta_reduce
  rw [front_encode, same, draws]
  exact congrArg law (funext fun c => agrees ⟨x, c⟩)

/-! ## A limit on the transcript -/

/-- With a polynomial limit, the total work of efficient parties is polynomial. -/
theorem EfficientParties.isUniform_limit (parties : EfficientParties P) {W : I → ℕ} (hW : PTime enc W) :
    IsUniform fun x => limit (P x) (W x) := by
  obtain ⟨secretA, secretB, messages, sayA, sayB, keyA, keyB⟩ := parties
  obtain ⟨c, polynomial⟩ := PTime.pbound (e := enc) (n := fun x => W x + 2 * (P x).messages + 1) (by polytime)
  have cuts {say : (Σ _ : I, Word × List Word) → Word} (time : PTime (ext enc fun _ => Word × List Word) say) :
      Efficient fun x p => cut (W x) p.2 (say ⟨x, p⟩) := efficient_iff.2 (by polytime)
  refine ⟨samplable_iff.2 secretA, samplable_iff.2 secretB, messages.polyTime, cuts sayA, cuts sayB, efficient_iff.2 keyA,
    efficient_iff.2 keyB, c, fun x a _ b _ => ?_⟩
  rw [codeLength_eq x]
  exact_mod_cast (limit_short (P x) (W x) a b _).trans (polynomial x)

/-- A limit that the parties keep anyway changes nothing. -/
theorem sessions_limit {P : BitAgreement} {W : ℕ} (short : SendsAtMost P W) : sessions (limit P W) = sessions P := by
  have same (a b : Word) (i : ℕ) (short : codeLength (P.history a b i) ≤ W) : (limit P W).history a b i = P.history a b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Protocol.history] at short ⊢
      rw [ih (by rw [Length.concat] at short; omega), limit_next, cut, ite_eq_left short]
  refine Law.bind_congr_support _ fun a ha => Law.map_congr_support _ fun b hb => ?_
  rw [show (limit P W).transcript a b = P.transcript a b from same a b _ (mod_cast short a ha b hb)]
  rfl

/-- The parties can read their input from the front of any string. -/
theorem IsUniform.exists_on_strings (uniform : IsUniform P) :
    ∃ P' : Word → BitAgreement, IsUniform P' ∧ ∀ x padding, (P' (encode x ++ padding)).error = (P x).error ∧
      ∀ E : Eve, E.advantage (P' (encode x ++ padding)) = E.advantage (P x) := by
  obtain ⟨secretA, drawA, _⟩ := exists_law uniform.secretA
  obtain ⟨secretB, drawB, _⟩ := exists_law uniform.secretB
  obtain ⟨messages, count, _⟩ := (polyTime_iff_ptime.1 uniform.messages).exists_on_trees 0
  obtain ⟨sayA, alice, _⟩ := exists_function uniform.sayA
  obtain ⟨sayB, bob, _⟩ := exists_function uniform.sayB
  obtain ⟨keyA, aliceKey, _⟩ := exists_function uniform.keyA
  obtain ⟨keyB, bobKey, _⟩ := exists_function uniform.keyB
  obtain ⟨c, short⟩ := uniform.short
  let Q (z : Word) : BitAgreement :=
    { secretA := secretA z, secretB := secretB z, messages := messages (front z)
      sayA := (sayA z).curry, sayB := (sayB z).curry, keyA := (keyA z).curry, keyB := (keyB z).curry }
  have parties : EfficientParties Q := ⟨samplable_iff.1 drawA, samplable_iff.1 drawB, count.pull front ptime_front,
    efficient_iff.1 alice, efficient_iff.1 bob, efficient_iff.1 aliceKey, efficient_iff.1 bobKey⟩
  let P' (z : Word) := limit (Q z) (((front z).size + 1) ^ c)
  refine ⟨P', parties.isUniform_limit (((ptime_size (e := enc)).pull front ptime_front).succ.powConst c), fun x padding => ?_⟩
  have same : sessions (P' (encode x ++ padding)) = sessions (P x) := by
    simp only [P', Q, front_encode, Function.curry_uncurry, ← codeLength_eq, *]
    exact sessions_limit (mod_cast short x)
  exact ⟨congrArg (Law.pr · Session.Fails) same, fun E => by rw [Eve.advantage_eq, Eve.advantage_eq, same]⟩

end AnyHardCode
