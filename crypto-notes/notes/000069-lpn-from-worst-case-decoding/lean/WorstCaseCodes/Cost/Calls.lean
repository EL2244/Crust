import Shared.Cryptography.Efficient
import Shared.Probability.MarkovChain
import WorstCaseCodes.Definitions

/-!
# Sampling in polynomial time with a randomized oracle

`PCalls e μ O` says that one can draw exactly from `μ a` in polynomial time, given the code `e a` of the parameters and the
oracle `O a`. It is the shared library's `PSample` with an oracle, and the tactic `polytime` proves it from the rules below.
The oracle may depend on a part of `a` that the code does not show. That is how one algorithm is made to serve all oracles.

An algorithm here is a function of the answers that it has received. Two algorithms are run in a row by giving the first
answers to one and the remaining answers to the other. To treat coins in the same way, each answer comes with a fair coin.
At the end (`PCalls.exists_algorithm`) all coins are tossed in advance, which gives a `RandomizedOracleAlgorithm`.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography

/-! ## Lists of answers -/

section Answers
variable {Q A Y : Type} (O : Q → Law A)

/-- The oracle that adds a fair coin to each answer. -/
def withCoin (q : Q) : Law (F2 × A) := (unif F2).prod (O q)

private theorem answers_first (query : List A → Q) (t : ℕ) :
    answers O query (t + 1) = (O (query [])).bind fun a => (answers O (fun l => query (a :: l)) t).map (a :: ·) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [answers, ih]; rfl

/-- An algorithm that asks `s` questions as `first` does, and then draws from `rest l` if the answers were `l`. -/
private theorem answers_split {query first : List A → Q} {out : List A → Y} {rest : List A → Law Y} {s t : ℕ}
    (before : ∀ l, l.length < s → query l = first l)
    (after : ∀ l, l.length = s → (answers O (fun l' => query (l ++ l')) t).map (fun l' => out (l ++ l')) = rest l) :
    (answers O query (t + s)).map out = (answers O first s).bind rest := by
  induction s generalizing query first out rest with
  | zero => exact after [] rfl
  | succ s ih =>
    simp only [← add_assoc, answers_first, before [] s.succ_pos, Law.bind_map, Law.map_map, Law.bind_bind, Law.map_bind]
    exact Law.bind_congr _ fun a => ih (fun l short => before (a :: l) (by simpa)) fun l full => after (a :: l) (by simpa)

/-- Further questions do no harm if their answers are ignored. -/
private theorem answers_ignored (query : List A → Q) (out : List A → Y) {s t : ℕ} (le : s ≤ t) :
    ((answers O query t).map fun l => out (l.take s)) = (answers O query s).map out := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact answers_split O (fun _ _ => rfl) fun l full => by simp [List.take_left' full]

/-- The coins can all be tossed in advance. -/
private theorem answers_withCoin (query : List (F2 × A) → Q) (t : ℕ) :
    answers (withCoin O) query t = ((unif F2).iid (Fin t)).bind fun ρ =>
      (answers O (fun l => query ((List.ofFn ρ).zip l)) t).map (List.ofFn ρ).zip := by
  induction t generalizing query with
  | zero => simp [answers]
  | succ t ih =>
    simp only [answers_first, ih, Law.iid, Law.pi_finCons (n := t), withCoin, Law.prod_bind, Law.bind_bind, Law.map_bind,
      Law.bind_map, Law.map_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons, List.zip_nil_right]
    exact Law.bind_congr _ fun _ => Law.bind_comm ..

end Answers

/-! ## The two notions -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {Q A X Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (A a)]
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {O : ∀ a, Q a → Law (A a)}

/-- Some question and some answer can be written down, and all answers are short. -/
structure Callable (e : α → Tree) (Q A : α → Type) [∀ a, Coded (Q a)] [∀ a, Coded (A a)] : Prop where
  question : ∃ q : ∀ a, Q a, PTime e q
  answer : ∃ y : ∀ a, A a, PTime e y
  short : Bounded e A

theorem Callable.pull (h : Callable e Q A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Callable e' (fun a => Q (φ a)) fun a => A (φ a) :=
  let ⟨_, hq⟩ := h.question
  let ⟨_, hy⟩ := h.answer
  ⟨⟨_, hq.pull φ hφ⟩, ⟨_, hy.pull φ hφ⟩, h.short.pull φ hφ⟩

/-- Given the code `e a` and the oracle `O a`, one can draw exactly from `μ a` in polynomial time. -/
def PCalls (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) (O : ∀ a, Q a → Law (A a)) : Prop :=
  ∃ (calls : α → ℕ) (query : ∀ a, List (F2 × A a) → Q a) (out : ∀ a, List (F2 × A a) → Y a), PTime e calls ∧
    PTime (ext e fun a => List (F2 × A a)) (fun p => query p.1 p.2) ∧
    PTime (ext e fun a => List (F2 × A a)) (fun p => out p.1 p.2) ∧
    ∀ a, (answers (withCoin (O a)) (query a) (calls a)).map (out a) = μ a

namespace PCalls
variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)} {f : ∀ a, X a → Law (Y a)}

/-! ## Single steps -/

theorem congr (h : PCalls e ν O) (eq : ∀ a, ν' a = ν a) : PCalls e ν' O := (funext eq : ν' = ν) ▸ h

theorem pull (h : PCalls e ν O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PCalls e' (fun a => ν (φ a)) fun a => O (φ a) :=
  let ⟨_, query, out, hcalls, hquery, hout, eq⟩ := h
  have along := hφ.ext_map fun a => List (F2 × A a)
  ⟨_, fun a => query (φ a), fun a => out (φ a), hcalls.pull φ hφ, hquery.pull _ along, hout.pull _ along, fun a => eq (φ a)⟩

theorem ask {q : ∀ a, Q a} (hO : Callable e Q A) (hq : PTime e q) : PCalls e (fun a => O a (q a)) O :=
  let ⟨y, hy⟩ := hO.answer
  ⟨fun _ => 1, fun a _ => q a, fun a l => l.head?.elim (y a) (·.2), .const 1, hq.weaken, by polytime,
    fun a => Law.prod_map_snd (unif F2) (O a (q a))⟩

theorem coin (hO : Callable e Q A) : PCalls e (fun _ => unif F2) O :=
  let ⟨q, hq⟩ := hO.question
  ⟨fun _ => 1, fun a _ => q a, fun _ l => l.head?.elim 0 (·.1), .const 1, hq.weaken, by polytime,
    fun a => Law.prod_map_fst (unif F2) (O a (q a))⟩

@[ptime] theorem map {g : ∀ a, X a → Y a} (h : PCalls e μ O) (hg : PTime (ext e X) fun p => g p.1 p.2) :
    PCalls e (fun a => (μ a).map (g a)) O :=
  let ⟨_, query, out, hcalls, hquery, hout, eq⟩ := h
  ⟨_, query, fun a l => g a (out a l), hcalls, hquery, hg.substAlong _ ptree_ext hout,
    fun a => congrArg (·.map (g a)) (eq a)⟩

@[ptime] theorem optionElim {o : ∀ a, Option (X a)} {y : ∀ a, Y a} (hO : Callable e Q A) (ho : PTime e o) (hy : PTime e y)
    (hf : PCalls (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    PCalls e (fun a => (o a).elim (Law.pure (y a)) (f a)) O := by
  obtain ⟨q, hq⟩ := hO.question
  obtain ⟨calls, query, out, hcalls, hquery, hout, eq⟩ := hf
  obtain ⟨calls, rfl⟩ : ∃ c : ∀ a, X a → ℕ, calls = fun p => c p.1 p.2 := ⟨fun a x => calls ⟨a, x⟩, rfl⟩
  refine ⟨fun a => (o a).elim 0 (calls a), fun a l => (o a).elim (q a) fun x => query ⟨a, x⟩ l,
    fun a l => (o a).elim (y a) fun x => out ⟨a, x⟩ l, by polytime, by polytime, by polytime, fun a => ?_⟩
  dsimp only
  cases o a
  exacts [rfl, eq ⟨a, _⟩]

/-! ## One algorithm after another -/

/-- Over inputs of polynomial length, the number of questions need not depend on the input. -/
theorem common {I : ∀ a, X a → Prop} (h : PCalls (ext e X) (fun p => f p.1 p.2) fun p => O p.1) (small : SmallIf e I) :
    ∃ (calls : α → ℕ) (query : ∀ a, X a → List (F2 × A a) → Q a) (out : ∀ a, X a → List (F2 × A a) → Y a), PTime e calls ∧
      PTime (ext (ext e X) fun p => List (F2 × A p.1)) (fun p => query p.1.1 p.1.2 p.2) ∧
      PTime (ext (ext e X) fun p => List (F2 × A p.1)) (fun p => out p.1.1 p.1.2 p.2) ∧
      ∀ a x, I a x → (answers (withCoin (O a)) (query a x) (calls a)).map (out a x) = f a x := by
  obtain ⟨calls, query, out, hcalls, hquery, hout, eq⟩ := h
  obtain ⟨size, hsize, short⟩ := small
  obtain ⟨bound, hbound, le⟩ := PBound.uniform (m := fun a x => calls ⟨a, x⟩) hcalls.pbound hsize
  obtain ⟨most, hmost, le'⟩ := hbound.exists_ptime
  exact ⟨most, fun a x => query ⟨a, x⟩, fun a x l => out ⟨a, x⟩ (l.take (calls ⟨a, x⟩)), hmost, hquery,
    hout.substAlong (f := out) _ ptree_ext (.take hcalls.weaken .var),
    fun a x hx => (answers_ignored _ _ _ ((le a x (short a x hx)).trans (le' a))).trans (eq ⟨a, x⟩)⟩

@[ptime] protected theorem bind (hO : Callable e Q A) (h : PCalls e μ O)
    (hf : PCalls (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : PCalls e (fun a => (μ a).bind (f a)) O := by
  obtain ⟨s, first, result, hs, hfirst, hresult, eq⟩ := h
  obtain ⟨t, second, out, ht, hsecond, hout, eq'⟩ := common (e := e) (O := O) (f := fun a l => f a (result a l))
    (hf.pull (fun p : Σ a, List (F2 × A a) => ⟨p.1, result p.1 p.2⟩) (ptree_ext.node hresult))
    (.length_le hs.pbound (.prod (.const F2) hO.short))
  refine ⟨fun a => t a + s a, fun a l => if l.length < s a then first a l else second a (l.take (s a)) (l.drop (s a)),
    fun a l => out a (l.take (s a)) (l.drop (s a)), by polytime, by polytime, by polytime, fun a => ?_⟩
  simp only [← eq, Law.map_bind]
  exact answers_split _ (fun _ short => ite_eq_left short) fun l full => by
    simpa [full, Nat.not_lt.2 (Nat.le_add_right _ _)] using eq' a l full.le

/-! ## Loops -/

section Blocks
variable {Q A S : Type}

/-- Feed the next `s` answers, if there are that many, to the function that updates the state. -/
private def feed (s : ℕ) (next : S → List A → S) (p : S × List A) : S × List A :=
  if p.2.length < s then p else (next p.1 (p.2.take s), p.2.drop s)

/-- A loop is run on consecutive blocks of answers. -/
private theorem answers_blocks (O : Q → Law A) (query : S → List A → Q) (next : S → List A → S) (s n : ℕ) (x : S)
    {step : S → Law S} {I : S → Prop} (start : I x) (stays : ∀ x l, I x → I (next x l))
    (block : ∀ x, I x → (answers O (query x) s).map (next x) = step x) :
    ((answers O (fun l => query ((feed s next)^[n] (x, l)).1 ((feed s next)^[n] (x, l)).2) (n * s)).map
      fun l => ((feed s next)^[n] (x, l)).1) = (Law.pure x).steps step n := by
  induction n generalizing x with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    rw [Law.steps_succ', Law.steps_eq_bind, Law.pure_bind, ← block x start, Law.map_bind, Nat.succ_mul]
    refine answers_split O (fun l short => ?_) fun l full => ?_
    · rw [Function.iterate_fixed (show feed s next (x, l) = (x, l) from ite_eq_left short)]
    · have fed (l' : List A) : feed s next (x, l ++ l') = (next x l, l') := by
        simp [feed, full, Nat.not_lt.2 (Nat.le_add_right _ _)]
      simpa only [Function.iterate_succ_apply, fed] using ih _ (stays x l start)

end Blocks

/-- Polynomially many steps of a process whose states stay short, because they satisfy the invariant `I`. -/
theorem steps {step : ∀ a, X a → Law (X a)} {x : ∀ a, X a} {n : α → ℕ} {I : ∀ a, X a → Prop} (hO : Callable e Q A)
    (small : SmallIf e I) (hI : PDec (ext e X) fun p => I p.1 p.2) (start : ∀ a, I a (x a))
    (stays : ∀ a x, I a x → ∀ y ∈ (step a x).support, I a y) (hx : PTime e x) (hn : PTime e n)
    (hstep : PCalls (ext e X) (fun p => step p.1 p.2) fun p => O p.1) :
    PCalls e (fun a => (Law.pure (x a)).steps (step a) (n a)) O := by
  classical
  obtain ⟨s, query, out, hs, hquery, hout, eq⟩ := hstep.common small
  -- The running time must be polynomial even on answers that the oracle never gives, so the invariant is enforced.
  let next (a : α) (x : X a) (l : List (F2 × A a)) : X a := if I a (out a x l) then out a x l else x
  have enforced (a x l) (hx : I a x) : I a (next a x l) := by unfold next; split_ifs <;> assumption
  have run : PTime (ext e fun a => List (F2 × A a)) fun p => (feed (s p.1) (next p.1))^[n p.1] (x p.1, p.2) := by
    have short := hO.short
    have state : SmallIf (ext e fun a => List (F2 × A a)) fun p => I p.1 :=
      let ⟨_, hsize, le⟩ := small
      ⟨_, hsize.pull _ ptree_ext, fun p => le p.1⟩
    refine .iterate_of_invariant (state.prod (.length_le (n := fun p => p.2.length) (by polytime) (by polytime)))
      (fun p i _ => ?_) (by polytime) (by polytime) (by polytime)
    refine Function.Iterate.rec (fun y : X p.1 × List (F2 × A p.1) => I p.1 y.1 ∧ y.2.length ≤ p.2.length)
      ⟨start _, le_rfl⟩ (fun y hy => ?_) i
    unfold feed
    split_ifs
    exacts [hy, ⟨enforced _ _ _ hy.1, by simp only [List.length_drop]; omega⟩]
  refine ⟨fun a => n a * s a, _, _, by polytime, ?_, ?_, fun a =>
    answers_blocks _ (query a) (next a) (s a) (n a) (x a) (start a) (enforced a) fun y hy => ?_⟩
  · polytime
  · polytime
  · rw [← eq a y hy]
    exact Law.map_congr_support _ fun l hl =>
      ite_eq_left (stays a y hy _ (eq a y hy ▸ Law.mem_support_map.2 ⟨l, hl, rfl⟩))

section Tables
variable {X Y : Type} [DecidableEq X] (f : X → Law Y)

/-- Draw the entry of a table that is next on a list. -/
private def fillNext (p : List X × (X → Y)) : Law (List X × (X → Y)) :=
  p.1.head?.elim (.pure p) fun x => (f x).map fun y => (p.1.tail, Function.update p.2 x y)

private theorem steps_fillNext [Finite X] {todo : List X} (distinct : todo.Nodup) (table : X → Y) :
    ((Law.pure (todo, table)).steps (fillNext f) todo.length).map (·.2) =
      Law.pi fun x => if x ∈ todo then f x else .pure (table x) := by
  induction todo generalizing table with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    let μ (z : X) := if z ∈ rest then f z else .pure (table z)
    have filled (y : Y) : (fun z => if z ∈ rest then f z else .pure (Function.update table x y z)) =
        Function.update μ x (.pure y) := funext fun z => by by_cases eq : z = x <;> simp [μ, eq, new]
    have all : (fun z => if z ∈ x :: rest then f z else .pure (table z)) = Function.update μ x (f x) :=
      funext fun z => by by_cases eq : z = x <;> simp [μ, eq]
    rw [List.length_cons, Law.steps_succ', Law.steps_eq_bind, Law.pure_bind, fillNext, all]
    simp only [List.head?_cons, Option.elim_some, List.tail_cons, Law.map_bind, Law.bind_map, ih distinct, filled,
      Law.pi_update]
    exact Law.bind_comm ..

end Tables

/-- Polynomially many independent samples. -/
@[ptime] theorem pi [∀ a, Finite (X a)] (hO : Callable e Q A) (hX : Listed e X) (hY : Bounded e Y)
    (hf : PCalls (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : PCalls e (fun a => Law.pi (f a)) O := by
  classical
  obtain ⟨blank, hblank⟩ : ∃ blank : ∀ a, X a → Y a, PTime e blank :=
    let ⟨_, _, out, _, _, hout, _⟩ := hf
    ⟨fun a x => out ⟨a, x⟩ [], .lam hX (hout.subst (f := out) .nil)⟩
  have loop := steps (O := O) (step := fun a => fillNext (f a)) (x := fun a => (allOf (X a), blank a))
    (n := fun a => (allOf (X a)).length) (I := fun a p => p.1.length ≤ (allOf (X a)).length ∧ True) hO
    ((SmallIf.length_le (by polytime) hX.bounded).prod (.of_bounded (P := fun _ _ => True) (by polytime)))
    (by polytime) (fun _ => ⟨le_rfl, trivial⟩) ?_ (by polytime) (by polytime) (by polytime)
  · refine (loop.map (g := fun _ p => p.2) PTime.var.snd).congr fun a => ?_
    simp only [steps_fillNext _ nodup_allOf, mem_allOf, ite_true]
  · rintro a ⟨_ | ⟨x, rest⟩, table⟩ short y possible
    · simp_all [fillNext]
    · obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 possible
      exact ⟨(Nat.le_succ _).trans short.1, trivial⟩

/-- What can be sampled without the oracle can be sampled with it. -/
theorem of_sample (hO : Callable e Q A) (h : PSample e ν) : PCalls e ν O := by
  obtain ⟨coins, g, hcoins, hg, eq⟩ := h
  refine ((pi (f := fun a (_ : Fin (coins a)) => unif F2) hO (.fin hcoins) (.const F2)
    (coin (hO.pull _ ptree_ext))).map hg).congr fun a => ?_
  rw [eq, law, unif_fun]

/-- First draw without the oracle, and then go on with it. -/
theorem after (hO : Callable e Q A) (h : PSample e μ) (hf : PCalls (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    PCalls e (fun a => (μ a).bind (f a)) O := .bind hO (of_sample hO h) hf

end PCalls

/-! ## The algorithm -/

/-- What is computed from a code depends only on that code. -/
private theorem eq_of_same_code {g : α → Tree} (h : PTree e g) (a a' : α) (same : e a = e a') : g a = g a' :=
  let ⟨_, _, _, run⟩ := h
  (run a).unique (same ▸ run a')

/-- A distribution that can be sampled with whatever oracle is supplied, from the code of the input alone, is the output of
one algorithm that runs in polynomial time. -/
theorem PCalls.exists_algorithm [Coded α] {μ : ∀ a, (Q a → Law (A a)) → Law (Y a)} [∀ a, Inhabited (A a)]
    (h : PCalls (fun p : Σ a, Q a → Law (A a) => enc p.1) (fun p => μ p.1 p.2) fun p => p.2) :
    ∃ M : RandomizedOracleAlgorithm α Q A Y, M.IsPolyTime ∧ ∀ a oracle, M.run a oracle = μ a oracle := by
  obtain ⟨calls, query, out, hcalls, hquery, hout, eq⟩ := h
  -- The three functions cannot depend on the oracle, so they may be taken at any one oracle.
  let any (a : α) : Σ a, Q a → Law (A a) := ⟨a, fun _ => .pure default⟩
  have number : PTime enc fun a => calls (any a) := hcalls.pull any .self
  let merge (p : Σ a, Str (calls (any a)) × List (A a)) : Σ q : Σ a, Q a → Law (A a), List (F2 × A q.1) :=
    ⟨any p.1, (List.ofFn p.2.1).zip p.2.2⟩
  have zipped : PTime (ext enc fun a => Str (calls (any a)) × List (A a)) fun p => (List.ofFn p.2.1).zip p.2.2 := by
    polytime
  refine ⟨⟨fun a => calls (any a), fun a => calls (any a), fun a p => query (any a) ((List.ofFn p.1).zip p.2),
    fun a p => out (any a) ((List.ofFn p.1).zip p.2)⟩, ⟨number.polyTime, number.polyTime, ?_, ?_⟩, fun a oracle => ?_⟩
  · exact efficient_iff.2 (hquery.pull merge (ptree_ext.node zipped))
  · exact efficient_iff.2 (hout.pull merge (ptree_ext.node zipped))
  have same_calls : calls ⟨a, oracle⟩ = calls (any a) := enc_injective (eq_of_same_code hcalls ⟨a, oracle⟩ (any a) rfl)
  have same_query : query ⟨a, oracle⟩ = query (any a) :=
    funext fun l => enc_injective (eq_of_same_code hquery ⟨⟨a, oracle⟩, l⟩ ⟨any a, l⟩ rfl)
  have same_out : out ⟨a, oracle⟩ = out (any a) :=
    funext fun l => enc_injective (eq_of_same_code hout ⟨⟨a, oracle⟩, l⟩ ⟨any a, l⟩ rfl)
  refine Eq.trans ?_ (eq ⟨a, oracle⟩)
  rw [same_calls, same_query, same_out, answers_withCoin, ← unif_fun]
  rfl

end WorstCaseCodes
