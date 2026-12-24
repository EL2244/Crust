import Shared.ProofSystems.Communication
/-!
# Rectangles and fooling sets

The inputs that give one transcript form a rectangle `A × B`. So a protocol needs many leaves, and hence many bits, if there
are many inputs no two of which can share a rectangle. As an example, equality of `n`-bit strings costs exactly `n + 1` bits.
-/
namespace Communication
variable {X Y Z X' Y' Z' : Type}

namespace Protocol

/-! ## Cost -/

theorem transcript_length_le (P : Protocol X Y Z) (x : X) (y : Y) : (P.transcript x y).length ≤ P.cost := by
  induction P with
  | output z => simp [transcript]
  | alice bit next ih => have := ih (bit x); cases h : bit x <;> simp_all [transcript, cost] <;> omega
  | bob bit next ih => have := ih (bit y); cases h : bit y <;> simp_all [transcript, cost] <;> omega

theorem leaves_pos (P : Protocol X Y Z) : 0 < P.leaves := by
  induction P with
  | output z => simp [leaves]
  | alice _ _ ih | bob _ _ ih => have := ih true; simp only [leaves]; omega

theorem leaves_le_two_pow_cost (P : Protocol X Y Z) : P.leaves ≤ 2 ^ P.cost := by
  induction P with
  | output z => simp [leaves, cost]
  | alice _ next ih | bob _ next ih =>
    have := ih false
    have := ih true
    have := Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_left (next false).cost (next true).cost)
    have := Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_right (next false).cost (next true).cost)
    simp only [leaves, cost]
    omega

/-! ## The rectangle property -/

/-- The transcript determines the output. -/
theorem run_eq_of_transcript_eq {P : Protocol X Y Z} {x x' : X} {y y' : Y}
    (h : P.transcript x y = P.transcript x' y') : P.run x y = P.run x' y' := by
  induction P with
  | output z => rfl
  | alice _ _ ih | bob _ _ ih =>
    obtain ⟨first, rest⟩ := List.cons.inj h
    simp only [run, first] at rest ⊢
    exact ih _ rest

/-- Cut and paste: if `(x, y)` and `(x', y')` give the same transcript, then `(x, y')` gives it too. -/
theorem cut_and_paste {P : Protocol X Y Z} {x x' : X} {y y' : Y} (h : P.transcript x y = P.transcript x' y') :
    P.transcript x y' = P.transcript x y := by
  induction P with
  | output z => rfl
  | alice _ _ ih | bob _ _ ih =>
    obtain ⟨first, rest⟩ := List.cons.inj h
    simp only [transcript, first] at rest ⊢
    rw [ih _ rest]

/-- The inputs with a given transcript form a rectangle. -/
theorem transcript_rectangle (P : Protocol X Y Z) (t : List Bool) :
    ∃ (A : X → Prop) (B : Y → Prop), ∀ x y, P.transcript x y = t ↔ A x ∧ B y :=
  ⟨fun x => ∃ y, P.transcript x y = t, fun y => ∃ x, P.transcript x y = t, fun x y =>
    ⟨fun h => ⟨⟨y, h⟩, ⟨x, h⟩⟩, fun ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ => (cut_and_paste (hx.trans hy.symm)).trans hx⟩⟩

/-- There are no more transcripts than leaves. -/
theorem length_le_leaves (P : Protocol X Y Z) (inputs : List (X × Y))
    (distinct : inputs.Pairwise fun p q => P.transcript p.1 p.2 ≠ P.transcript q.1 q.2) : inputs.length ≤ P.leaves := by
  have split (l : List (X × Y)) (side : X × Y → Bool) (n : Bool → Nat)
      (h : ∀ b, (l.filter (side · == b)).length ≤ n b) : l.length ≤ n false + n true := by
    have : l.length = (l.filter (side · == false)).length + (l.filter (side · == true)).length := by
      clear h
      induction l with
      | nil => rfl
      | cons p l ih => cases h : side p <;> simp [h] at ih ⊢ <;> omega
    exact this ▸ Nat.add_le_add (h false) (h true)
  induction P generalizing inputs with
  | output z =>
    match inputs, distinct with
    | [], _ | [_], _ => simp [leaves]
    | p :: q :: _, h => exact absurd rfl ((List.pairwise_cons.1 h).1 q List.mem_cons_self)
  | alice bit next ih =>
    refine split inputs (bit ·.1) (fun b => (next b).leaves) fun b => ih b _ ?_
    exact List.pairwise_filter.2 (distinct.imp fun h hp hq => by simp_all [transcript])
  | bob bit next ih =>
    refine split inputs (bit ·.2) (fun b => (next b).leaves) fun b => ih b _ ?_
    exact List.pairwise_filter.2 (distinct.imp fun h hp hq => by simp_all [transcript])

/-- The fooling-set bound. If `f` is not constant on the rectangle spanned by any two of the inputs, then a protocol for `f` has
a leaf for each of them. -/
theorem fooling_set {P : Protocol X Y Z} {f : X → Y → Z} (hP : P.Computes f) (inputs : List (X × Y))
    (fooling : inputs.Pairwise fun p q => ¬(f q.1 q.2 = f p.1 p.2 ∧ f p.1 q.2 = f p.1 p.2 ∧ f q.1 p.2 = f p.1 p.2)) :
    inputs.length ≤ P.leaves := by
  refine P.length_le_leaves inputs (fooling.imp fun h same => h ?_)
  simp only [← hP _ _]
  exact ⟨run_eq_of_transcript_eq same.symm, run_eq_of_transcript_eq (cut_and_paste same),
    run_eq_of_transcript_eq ((cut_and_paste same.symm).trans same.symm)⟩

/-! ## Building protocols -/

/-- Each party first applies a function to its input. -/
def comap (a : X' → X) (b : Y' → Y) : Protocol X Y Z → Protocol X' Y' Z
  | output z => output z
  | alice bit next => alice (fun x => bit (a x)) fun c => (next c).comap a b
  | bob bit next => bob (fun y => bit (b y)) fun c => (next c).comap a b

@[simp] theorem run_comap (P : Protocol X Y Z) (a : X' → X) (b : Y' → Y) (x : X') (y : Y') :
    (P.comap a b).run x y = P.run (a x) (b y) := by
  induction P <;> simp only [comap, run, *]

@[simp] theorem transcript_comap (P : Protocol X Y Z) (a : X' → X) (b : Y' → Y) (x : X') (y : Y') :
    (P.comap a b).transcript x y = P.transcript (a x) (b y) := by
  induction P <;> simp only [comap, transcript, *]

@[simp] theorem cost_comap (P : Protocol X Y Z) (a : X' → X) (b : Y' → Y) : (P.comap a b).cost = P.cost := by
  induction P <;> simp only [comap, cost, *]

@[simp] theorem leaves_comap (P : Protocol X Y Z) (a : X' → X) (b : Y' → Y) : (P.comap a b).leaves = P.leaves := by
  induction P <;> simp only [comap, leaves, *]

/-- Run a protocol, and then the protocol that its output selects. -/
def bind : Protocol X Y Z → (Z → Protocol X Y Z') → Protocol X Y Z'
  | output z, Q => Q z
  | alice bit next, Q => alice bit fun c => (next c).bind Q
  | bob bit next, Q => bob bit fun c => (next c).bind Q

@[simp] theorem run_bind (P : Protocol X Y Z) (Q : Z → Protocol X Y Z') (x : X) (y : Y) :
    (P.bind Q).run x y = (Q (P.run x y)).run x y := by
  induction P <;> simp only [bind, run, *]

@[simp] theorem transcript_bind (P : Protocol X Y Z) (Q : Z → Protocol X Y Z') (x : X) (y : Y) :
    (P.bind Q).transcript x y = P.transcript x y ++ (Q (P.run x y)).transcript x y := by
  induction P <;> simp only [bind, run, transcript, List.nil_append, List.cons_append, *]

theorem cost_bind_le (P : Protocol X Y Z) {Q : Z → Protocol X Y Z'} {c : Nat} (h : ∀ z, (Q z).cost ≤ c) :
    (P.bind Q).cost ≤ P.cost + c := by
  induction P with
  | output z => simpa [bind, cost] using h z
  | alice _ _ ih | bob _ _ ih => have := ih false; have := ih true; simp only [bind, cost]; omega

/-- The parties change places. -/
def swap : Protocol X Y Z → Protocol Y X Z
  | output z => output z
  | alice bit next => bob bit fun c => (next c).swap
  | bob bit next => alice bit fun c => (next c).swap

@[simp] theorem run_swap (P : Protocol X Y Z) (x : X) (y : Y) : P.swap.run y x = P.run x y := by
  induction P <;> simp only [swap, run, *]

@[simp] theorem transcript_swap (P : Protocol X Y Z) (x : X) (y : Y) : P.swap.transcript y x = P.transcript x y := by
  induction P <;> simp only [swap, transcript, *]

@[simp] theorem cost_swap (P : Protocol X Y Z) : P.swap.cost = P.cost := by
  induction P <;> simp only [swap, cost, *]

/-- Alice announces the last `n` binary digits of a number. -/
def announce (message : X → Nat) : Nat → Protocol X Y Nat
  | 0 => output 0
  | n + 1 => (announce message n).bind fun low =>
      alice (fun x => message x / 2 ^ n % 2 == 1) fun digit => output (low + 2 ^ n * digit.toNat)

@[simp] theorem run_announce (message : X → Nat) (n : Nat) (x : X) (y : Y) :
    (announce message n).run x y = message x % 2 ^ n := by
  induction n with
  | zero => simp [announce, run, Nat.mod_one]
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (message x / 2 ^ n) with h | h <;> simp [announce, run, ih, Nat.mod_pow_succ, h]

theorem cost_announce_le (message : X → Nat) (n : Nat) : (announce (Y := Y) message n).cost ≤ n := by
  induction n with
  | zero => simp [announce, cost]
  | succ n ih => exact Nat.le_trans (cost_bind_le _ (c := 1) fun _ => by simp [cost]) (by omega)

end Protocol
open Protocol

/-- The trivial protocol: Alice sends her input, written with `n` bits, and Bob replies with the value. -/
theorem trivial_protocol (f : X → Y → Bool) {n : Nat} (code : X → Nat) (short : ∀ x, code x < 2 ^ n)
    (injective : ∀ x x', code x = code x' → x = x') : ∃ P : Protocol X Y Bool, P.Computes f ∧ P.cost ≤ n + 1 := by
  classical
  refine ⟨(announce code n).bind fun m => bob (fun y => decide (∃ x, code x = m ∧ f x y = true)) output, fun x y => ?_, ?_⟩
  · simp only [run_bind, run_announce, Nat.mod_eq_of_lt (short x), run]
    exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨fun ⟨x', h, hf⟩ => injective x' x h ▸ hf, fun h => ⟨x, rfl, h⟩⟩)
  · exact Nat.le_trans (cost_bind_le _ (c := 1) fun _ => by simp [cost]) (Nat.succ_le_succ (cost_announce_le code n))

/-- For equality of `n`-bit numbers, the trivial protocol is the best. -/
theorem equality_cost {n : Nat} (hn : 1 ≤ n) {P : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool}
    (hP : P.Computes fun x y => x == y) : n + 1 ≤ P.cost := by
  have two : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have many := fooling_set hP ((⟨0, by omega⟩, ⟨1, two⟩) :: (List.finRange (2 ^ n)).map fun x => (x, x)) <| by
    refine List.pairwise_cons.2 ⟨by simp, List.pairwise_map.2 ((List.nodup_finRange _).imp fun h => ?_)⟩
    simp [h]
  have := Nat.le_trans many P.leaves_le_two_pow_cost
  simp only [List.length_cons, List.length_map, List.length_finRange] at this
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 this

end Communication
