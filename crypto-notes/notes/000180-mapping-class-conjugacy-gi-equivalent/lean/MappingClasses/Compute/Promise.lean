import Shared.Complexity.PolyTime
import Shared.Complexity.Classes.RecognizedNumbers

/-!
# Algorithms with a promise

Most steps of the paper have the form "given such an input, one can find such an output in polynomial time". We write
this as `CanFind P Q`, and call the condition `P` on the input the *promise*. We ask that the algorithm be fast on all
inputs, and right on those that keep the promise. Then it can be called without precaution, even on a candidate that
turns out to be a wrong guess. An algorithm that is fast only under the promise gets a clock, and a loop gets a cap on
the length of its state.

Smaller steps are stated in the language of the shared library. The *code* of an object is the way in which an algorithm
stores it, and `e a` is the code of all the data `a` at hand.
* `PTime e f`: the value `f a` can be computed from `e a` in polynomial time. A plain natural number is written in
  unary.
* `BTime e n` and `PDec e p`: the same for a number in binary, and for the truth of a proposition.
* `PBound e n`: the number `n a` is at most polynomial. `SmallIf e P`: whatever satisfies `P a` has a *short* code, that
  is, one of polynomial length.
* `Recognized`: the codes of a type can be told from other strings in polynomial time.
* `ext e X` adds a variable of type `X` to the data, and `sub e P` keeps only the data that satisfy `P`.

The tactic `polytime` proves such statements for a formula from those for its ingredients, which are tagged `@[ptime]`.
-/

noncomputable section

namespace MappingClasses

open Complexity

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ] {P : α → Prop} {Q : α → β → Prop}

/-- Given `a` with `P a`, one can find `b` with `Q a b` in polynomial time. -/
def CanFind (P : α → Prop) (Q : α → β → Prop) : Prop := ∃ f : α → β, PolyTime f ∧ ∀ a, P a → Q a (f a)

/-- An algorithm for the problem. -/
@[irreducible] def CanFind.run (h : CanFind P Q) (a : α) : β := h.choose a

/-- The algorithm is right if the promise is kept. -/
theorem CanFind.spec (h : CanFind P Q) (a : α) (ha : P a) : Q a (h.run a) := by
  unfold CanFind.run
  exact h.choose_spec.2 a ha

/-- The algorithm is fast on all inputs. -/
@[ptime] theorem CanFind.ptime_run {A : Type} {e : A → Tree} {x : A → α} (h : CanFind P Q) (hx : PTime e x) :
    PTime e fun a => h.run (x a) := by
  unfold CanFind.run
  exact h.choose_spec.1.call hx

theorem CanFind.mono {P' : α → Prop} {Q' : α → β → Prop} (h : CanFind P Q) (hP : ∀ a, P' a → P a)
    (hQ : ∀ a b, P' a → Q a b → Q' a b) : CanFind P' Q' :=
  let ⟨f, fast, right⟩ := h
  ⟨f, fast, fun a ha => hQ a _ ha (right a (hP a ha))⟩

/-- One algorithm after another. The second sees the input and the output of the first. -/
theorem CanFind.bind {R : α → γ → Prop} (h : CanFind P Q)
    (h' : CanFind (fun p : α × β => P p.1 ∧ Q p.1 p.2) fun p c => R p.1 c) : CanFind P R :=
  ⟨fun a => h'.run (a, h.run a), by polytime, fun a ha => h'.spec (a, _) ⟨ha, h.spec a ha⟩⟩

/-- **The clock.** It is enough to be fast on the inputs that keep the promise. -/
theorem CanFind.of_ptime [Nonempty β] {f : {a // P a} → β} (fast : PTime (sub enc P) f) (right : ∀ a, Q a.1 (f a))
    (known : Recognized (enc : α → Tree) fun _ => β := by polytime) : CanFind P Q := by
  obtain ⟨g, total, agree⟩ := (PTime.polyTime (f := f) fast).exists_total
  refine ⟨fun a => (ofPrefix β (g (encode a))).getD (Classical.arbitrary β), ?_, fun a ha => ?_⟩
  · exact ((PTime.ofPrefix known (total.call PTime.self.encode)).optionGetD (.const _)).polyTime
  · simpa [show g (encode a) = _ from agree ⟨a, ha⟩] using right ⟨a, ha⟩

/-! ## Loops -/

section Loops

variable {A : Type} {e : A → Tree}

/-- A loop of `n` steps, in which a step is skipped if it would make the state longer than `bound`. -/
@[irreducible] def cappedIterate (bound : ℕ) (step : β → β) (n : ℕ) (start : β) : β :=
  (fun s => if codeLength (step s) ≤ bound then step s else s)^[n] start

@[ptime] theorem ptime_cappedIterate {bound n : A → ℕ} {step : A → β → β} {start : A → β} (hbound : PTime e bound)
    (hstep : PTime (ext e fun _ => β) fun p => step p.1 p.2) (hn : PTime e n) (hstart : PTime e start) :
    PTime e fun a => cappedIterate (bound a) (step a) (n a) (start a) := by
  unfold cappedIterate
  have small : SmallIf e fun a (s : β) => codeLength s ≤ bound a + codeLength (start a) :=
    ⟨_, hbound.pbound.add hstart.codeLength.pbound, fun _ s h => codeLength_eq s ▸ h⟩
  refine PTime.iterate_of_invariant small (fun a i _ => ?_)
    (PTime.ite (PDec.leNat hstep.codeLength hbound.weaken) hstep PTime.var) hn hstart
  exact Function.Iterate.rec (codeLength · ≤ bound a + codeLength (start a)) (by omega) (by grind) i

/-- The cap makes no difference if the states are short. -/
theorem cappedIterate_eq {bound n : ℕ} {step : β → β} {start : β}
    (short : ∀ i < n, codeLength (step (step^[i] start)) ≤ bound) :
    cappedIterate bound step n start = step^[n] start := by
  unfold cappedIterate
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih fun i h => short i (by omega), Function.iterate_succ_apply']
    exact ite_eq_left (short n n.lt_succ_self)

/-- **A loop with an invariant** `I a i s`, which holds of the state `s` after `i` steps and keeps the next state
short. -/
theorem canFind_loop (start : α → β) (step : α → β → β) (count bound : α → ℕ) (I : α → ℕ → β → Prop)
    (zero : ∀ a, P a → I a 0 (start a))
    (succ : ∀ a, P a → ∀ i < count a, ∀ s, I a i s → I a (i + 1) (step a s) ∧ codeLength (step a s) ≤ bound a)
    (hstart : PolyTime start := by polytime) (hstep : PolyTime fun p : α × β => step p.1 p.2 := by polytime)
    (hcount : PolyTime count := by polytime) (hbound : PolyTime bound := by polytime) :
    CanFind P fun a s => I a (count a) s := by
  refine ⟨fun a => cappedIterate (bound a) (step a) (count a) (start a), by polytime, fun a ha => ?_⟩
  have holds (i : ℕ) (le : i ≤ count a) : I a i ((step a)^[i] (start a)) := by
    induction i with
    | zero => exact zero a ha
    | succ i ih => exact Function.iterate_succ_apply' (step a) i _ ▸ (succ a ha i le _ (ih (by omega))).1
  dsimp only
  rw [cappedIterate_eq fun i lt => (succ a ha i lt _ (holds i lt.le)).2]
  exact holds _ le_rfl

/-! ## Binary search -/

open Classical in
/-- One step of a binary search. -/
def bisect.halve (p : ℕ → Prop) (s : Binary ℕ × Binary ℕ) : Binary ℕ × Binary ℕ :=
  if p ((s.1.val + s.2.val) / 2) then (⟨(s.1.val + s.2.val) / 2⟩, s.2) else (s.1, ⟨(s.1.val + s.2.val) / 2⟩)

/-- A place between `0` and `N` at which `p` changes from true to false, found by binary search. -/
@[irreducible] def bisect (p : ℕ → Prop) (N : ℕ) : ℕ := ((bisect.halve p)^[N.log2 + 1] (⟨0⟩, ⟨N⟩)).1.val

private theorem halve_le (p : ℕ → Prop) (N i : ℕ) :
    ((bisect.halve p)^[i] (⟨0⟩, ⟨N⟩)).1.val ≤ N ∧ ((bisect.halve p)^[i] (⟨0⟩, ⟨N⟩)).2.val ≤ N := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', bisect.halve]
    split <;> dsimp only <;> omega

theorem bisect_le (p : ℕ → Prop) (N : ℕ) : bisect p N ≤ N := by
  unfold bisect
  exact (halve_le p N _).1

/-- Binary search finds a change from true to false. The property need not be monotone. -/
theorem bisect_spec {p : ℕ → Prop} {N : ℕ} (first : p 0) (last : ¬ p N) :
    bisect p N < N ∧ p (bisect p N) ∧ ¬ p (bisect p N + 1) := by
  have search (i lo hi : ℕ) (h₁ : p lo) (h₂ : ¬ p hi) (le : lo ≤ hi) (close : hi ≤ lo + 2 ^ i) :
      ∃ k, ((bisect.halve p)^[i] (⟨lo⟩, ⟨hi⟩)).1.val = k ∧ p k ∧ ¬ p (k + 1) := by
    induction i generalizing lo hi with
    | zero => exact ⟨lo, rfl, h₁, by grind⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply, bisect.halve]
      dsimp only
      split
      exacts [ih _ _ ‹_› h₂ (by omega) (by omega), ih _ _ h₁ ‹_› (by omega) (by omega)]
  obtain ⟨k, eq, found⟩ := search (N.log2 + 1) 0 N first last N.zero_le (by simpa using Nat.lt_log2_self.le)
  obtain rfl : bisect p N = k := by rwa [bisect]
  exact ⟨(bisect_le p N).lt_of_ne fun eq => last (eq ▸ found.1), found⟩

@[ptime] theorem btime_bisect {p : A → ℕ → Prop} {N : A → ℕ}
    (hp : PDec (ext e fun _ => Binary ℕ) fun x => p x.1 x.2.val) (hN : BTime e N) :
    BTime e fun a => bisect (p a) (N a) := by
  obtain ⟨k, hk, lt⟩ := hN.exists_length
  have loop : PTime e fun a => (bisect.halve (p a))^[(N a).log2 + 1] (⟨0⟩, ⟨N a⟩) := by
    have test := hp.substAlong (p := fun a (x : Binary ℕ) => p a x.val) (fun q : Σ _, Binary ℕ × Binary ℕ => q.1)
      ptree_ext (i := fun q => ⟨(q.2.1.val + q.2.2.val) / 2⟩) (by polytime)
    classical
    exact PTime.iterate_of_invariant ((SmallIf.lt_two_pow hk.pbound).prod (SmallIf.lt_two_pow hk.pbound))
      (fun a i _ => (halve_le (p a) (N a) i).imp (·.trans_lt (lt a)) (·.trans_lt (lt a)))
      (PTime.ite test (by polytime) (by polytime)) (by polytime) (by polytime)
  unfold bisect
  exact loop.fst

end Loops

/-! ## Lengths of codes -/

theorem codeLength_list_le {l : List α} {n k : ℕ} (few : l.length ≤ n) (short : ∀ a ∈ l, codeLength a ≤ k) :
    codeLength l ≤ n * (k + 1) + 1 := by
  simp only [codeLength_eq] at short ⊢
  exact (size_enc_list_le short).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ few))

theorem codeLength_le_of_mem {l : List α} {a : α} (h : a ∈ l) : codeLength a ≤ codeLength l := by
  simpa only [codeLength_eq] using size_enc_le_of_mem h

/-- The output of a polynomial-time algorithm on a short input is short. -/
theorem exists_codeLength_le {f : α → β} (h : PolyTime f) :
    ∃ c, ∀ a n, codeLength a ≤ n → codeLength (f a) ≤ (n + 1) ^ c := by
  obtain ⟨c, hc⟩ := h.ptime.size
  simp only [codeLength_eq]
  exact ⟨c, fun a n le => (hc a).trans (Nat.pow_le_pow_left (by omega) c)⟩

end MappingClasses
