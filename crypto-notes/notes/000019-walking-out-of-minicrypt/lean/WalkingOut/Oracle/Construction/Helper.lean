import WalkingOut.Oracle.Construction.AllLengths

/-!
# The function that does Eve's computation (Section 10.3)

Given a description of a query algorithm and the answers so far, the helper function returns one bit of the algorithm's
next action. With it, an algorithm that makes few queries has a small circuit, however long it thinks between them.

Eve's algorithm depends on the helper function, since the parties may ask it too. There is no circle: it depends only on
the values at short strings, and its own description is longer than those.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Function

namespace Helper

/-! ## Running an algorithm one action at a time -/

/-- A query algorithm that asks strings and outputs a bit. -/
abbrev Algorithm : Type := QueryAlg BitList F2 F2

/-- Bit `i` of the first query, or the output if there is none. -/
def action : Algorithm → ℕ → F2
  | .ret a, _ => a
  | .ask q _, i => q.getD i 0

/-- The rest of an algorithm after one answer. -/
def feed : Algorithm → F2 → Algorithm
  | .ret a, _ => .ret a
  | .ask _ k, r => k r

variable {A : Algorithm} {L N T : ℕ}

theorem atMost_feed (few : A.AtMost (N + 1)) (r : F2) : (feed A r).AtMost N := by
  cases A <;> simp_all [feed]

theorem within_feed (lengths : A.Within (·.length = L)) (r : F2) : (feed A r).Within (·.length = L) := by
  cases A <;> simp_all [feed]

theorem run_feed (lengths : A.Within (·.length = L)) (b : BitList → F2) :
    A.run b = (feed A (b (List.ofFn fun i : Fin L => action A i))).run b := by
  obtain _ | ⟨q, k⟩ := A
  · rfl
  · obtain rfl : q.length = L := lengths.1
    simp [feed, action]

/-- The oracle `G` tells the actions of the algorithms `A a`. To learn bit `i`, a circuit asks the string `about i a`,
followed by the answers so far. -/
structure Tells {α : Type} [Bits α] (G : BitList → F2) (about : ℕ → α → BitList) (A : α → Algorithm) : Prop where
  wired : ∀ i, Wired (about i)
  action_eq : ∀ i a answers, G (about i a ++ answers) = action (answers.foldl feed (A a)) i

namespace Tells
variable {α : Type} [Bits α] {G b : BitList → F2} {about : ℕ → α → BitList} {A : α → Algorithm}

theorem hasCircWith_action (h : Tells G about A) {i : ℕ} (short : ∀ a, (about i a).length ≤ T) :
    HasCircWith (onWords G).gates (fun a => action (A a) i) T :=
  ((h.wired i).query G short).congr fun a => by simpa using (h.action_eq i a []).symm

theorem feed (h : Tells G about A) :
    Tells G (fun i (p : α × F2) => about i p.1 ++ [p.2]) fun p => feed (A p.1) p.2 where
  wired i := ((h.wired i).comp IsProj.id.fst).append (.ofFn (n := 1) (y := fun (p : α × F2) _ => p.2) (by fun_prop))
  action_eq i p answers := by simpa using h.action_eq i p.1 (p.2 :: answers)

/-- Then a circuit can run the algorithms. For each of the `N` queries it has `L` gates that spell the query and one
that asks it. One more gate gives the output. -/
theorem hasCircWith_run (h : Tells G about A) (few : ∀ a, (A a).AtMost N) (lengths : ∀ a, (A a).Within (·.length = L))
    (short : ∀ i ≤ L, ∀ a, (about i a).length + N ≤ T)
    (ask : HasCircWith (onWords G).gates (fun q : Str L => b (List.ofFn q)) T) :
    HasCircWith (onWords G).gates (fun a => (A a).run b) ((N * (L + 1) + 1) * T) := by
  induction N generalizing α with
  | zero =>
    have output (a : α) : (A a).run b = action (A a) 0 := by
      have := few a
      cases _ : A a <;> simp_all [action]
    exact ((h.hasCircWith_action (short 0 L.zero_le)).congr output).mono (by simp)
  | succ N ih =>
    have answer := ask.comp (.pi_const (f := fun a (i : Fin L) => action (A a) i) fun i =>
      h.hasCircWith_action fun a => le_of_add_le_left (short i i.is_le' a))
    have rest := ih h.feed (fun p => atMost_feed (few p.1) p.2) (fun p => within_feed (lengths p.1) p.2)
      fun i le p => by simpa +arith using short i le p.1
    exact ((answer.share rest).congr fun a => run_feed (lengths a) b).mono (by rw [Fintype.card_fin]; linarith)

end Tells

/-! ## Defining the helper function -/

/-- The function that answers `n` in unary, followed by `u`, with `Φ H₀ n u`. Here `H₀` consists of its own values on
strings of at most `n` bits, so this is a recursion on the length. -/
def byLength (Φ : (BitList → F2) → ℕ → BitList → F2) (query : BitList) : F2 :=
  let shorter (v : BitList) : F2 := if _ : v.length < query.length then byLength Φ v else 0
  extend (fun p : ℕ × BitList => unary p.1 ++ p.2) (fun p => Φ (trunc p.1 shorter) p.1 p.2) 0 query
termination_by query.length

theorem byLength_eq (Φ : (BitList → F2) → ℕ → BitList → F2) (n : ℕ) (u : BitList) :
    byLength Φ (unary n ++ u) = Φ (trunc n (byLength Φ)) n u := by
  have readable : Injective fun p : ℕ × BitList => unary p.1 ++ p.2 := fun _ _ => by simp [Prod.ext_iff]
  rw [byLength]
  refine (readable.extend_apply _ _ (n, u)).trans (congrArg (Φ · n u) (funext fun v => ?_))
  exact if_ctx_congr Iff.rfl (fun short => dite_eq_left (by simp; omega)) fun _ => rfl

variable {Input : ℕ → ℕ → Type} [∀ n k, Bits (Input n k)] [∀ n k, Faithful (Input n k)]

/-- One function tells the actions of a whole family of algorithms. An algorithm is described by three numbers `n`, `k`
and `Z`, by `Z` bits of advice and by its input, and it may depend on the function's values on strings of at most `n`
bits. -/
theorem exists_helper (A : (BitList → F2) → ∀ n k Z, Str Z → Input n k → Algorithm) :
    ∃ H : BitList → F2, ∀ n k Z advice a i answers,
      H (unary n ++ unary k ++ unary Z ++ List.ofFn advice ++ List.ofFn (inRow a) ++ unary i ++ answers) =
        action (answers.foldl feed (A (trunc n H) n k Z advice a)) i := by
  let write (n : ℕ) : (Σ k Z, Str Z × Input n k × ℕ × BitList) → BitList := fun ⟨k, Z, advice, a, i, answers⟩ =>
    unary k ++ unary Z ++ List.ofFn advice ++ List.ofFn (inRow a) ++ unary i ++ answers
  have readable (n : ℕ) : Injective (write n) := by
    rintro ⟨k, Z, advice, a, i, answers⟩ ⟨k', Z', advice', a', i', answers'⟩ same
    simp only [write, List.append_assoc, unary_append_inj] at same
    obtain ⟨rfl, rfl, same⟩ := same
    simpa using same
  refine ⟨byLength fun H₀ n => extend (write n)
    (fun ⟨k, Z, advice, a, i, answers⟩ => action (answers.foldl feed (A H₀ n k Z advice a)) i) 0,
    fun n k Z advice a i answers => ?_⟩
  simp only [List.append_assoc (unary n), byLength_eq]
  exact (readable n).extend_apply _ _ ⟨k, Z, advice, a, i, answers⟩

end Helper

/-- If there are at most `2^Z` things, then each can be named by `Z` bits. -/
theorem exists_names {I β : Type} [Finite I] [Nonempty β] (f : I → β) (Z : ℕ) (few : Nat.card I ≤ 2 ^ Z) :
    ∃ named : Str Z → β, ∀ i, ∃ y, named y = f i :=
  let ⟨name, distinct⟩ := exists_code I few
  ⟨extend name f (Classical.arbitrary _), fun i => ⟨_, distinct.extend_apply _ _ i⟩⟩

open Helper in
/-- **Computation is free.** For all `n` and `k`, let `f` compute a bit from advice, an input and the forests. It may
depend on the values of the helper function on strings of at most `n` bits. With a suitable helper function, `f` has
circuits of size `O(Z³)` whenever it takes `Z` queries of `Z` bits, and `Z` bits also suffice for the advice and the
input. -/
theorem Forests.computation_is_free (F : Forests) {I α : ℕ → ℕ → Type} [∀ n k, Finite (I n k)] [∀ n k, Bits (α n k)]
    [∀ n k, Faithful (α n k)] (f : (BitList → F2) → ∀ n k, I n k → α n k → F.Config → F2) :
    ∃ H : BitList → F2, ∀ n k Z (advice : I n k), n ≤ Z → k ≤ Z → len (α n k) ≤ Z → Nat.card (I n k) ≤ 2 ^ Z →
      (∀ a, ByQueries F.elementary (·.length = Z) Z (f (trunc n H) n k advice a)) →
      ∀ x, HasCircWith (F.oracle x H).gates (f (trunc n H) n k advice · x) (7 * (Z + 1) ^ 3) := by
  -- Name each piece of advice by `Z` bits, and fix an algorithm for each function that has a cheap one.
  choose! named all_named using fun H₀ n k Z => exists_names (f H₀ n k) Z
  have : Nonempty Algorithm := ⟨.ret 0⟩
  choose! algorithm few lengths computes using
    fun Z (g : F.Config → F2) (cheap : ByQueries F.elementary (·.length = Z) Z g) => cheap
  obtain ⟨H, helps⟩ := exists_helper fun H₀ n k Z y a => algorithm Z (named H₀ n k Z y a)
  refine ⟨H, fun n k Z advice n_le k_le short_input short_advice cheap x => ?_⟩
  obtain ⟨y, names⟩ := all_named (trunc n H) n k Z short_advice advice
  -- The circuit has the name `y` wired in. Its queries to the helper function have at most `7 (Z + 1)` bits.
  have tells : Tells (F.onStrings x H)
      (fun i a => 0 :: (unary n ++ unary k ++ unary Z ++ List.ofFn y ++ List.ofFn (inRow a) ++ unary i))
      fun a => algorithm Z (f (trunc n H) n k advice a) :=
    { wired i := .cons 0 (((Wired.const _).append (.ofFn isProj_inRow)).append (.const _))
      action_eq i a := names ▸ helps n k Z y a i }
  have circuit := tells.hasCircWith_run (b := F.elementary x) (T := 7 * (Z + 1)) (fun a => few _ _ (cheap a))
    (fun a => lengths _ _ (cheap a)) (fun i le a => by simp; omega)
    (((Wired.ofFn IsProj.id).cons 1).query (F.onStrings x H) fun _ => by simp)
  exact (circuit.congr fun a => (computes _ _ (cheap a) x).symm).mono (by nlinarith)

end WalkingOut.Oracle
