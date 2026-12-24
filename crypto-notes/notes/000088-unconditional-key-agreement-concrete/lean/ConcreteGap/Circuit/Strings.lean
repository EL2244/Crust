import ConcreteGap.Circuit.Notation
import Shared.Complexity.PolyTime.Facts

/-!
# Bits, strings and tables

The everyday forms of `Makes`. A circuit is written as a term, much like a program: `Vec.of` is a parallel loop, `let_bits`
names a result, and `get` reads one. The term computes its own cost and values, and `as` restates them.

Inside a loop the situation is a pair `p`, where `p.2` is the counter and `p.1` is the situation outside. So in two nested loops,
`p.2` is the inner counter, `p.1.2` is the outer one, and `p.1.1` holds the parameters.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α α' ι ι' κ : Type} [Coded ι] [Coded ι'] [Coded κ]

open Classical in
/-- A truth value as a bit. -/
@[irreducible] def bitOf (P : Prop) : F2 := if P then 1 else 0

theorem bitOf_eq (P : Prop) [Decidable P] : bitOf P = if P then 1 else 0 := by unfold bitOf; congr

@[simp] theorem bitOf_eq_one {P : Prop} : bitOf P = 1 ↔ P := by unfold bitOf; split_ifs <;> simp [*]

section
variable (e : α → Tree) (Γ : Scope α ι) (s : α → ℕ)

/-- One bit is computed with `s` gates. -/
abbrev Bit (w : α → F2) : Prop := Makes e Γ s (fun _ (_ : Unit) => True) fun a _ => w a

/-- A statement is decided with `s` gates. -/
abbrev Test (P : α → Prop) : Prop := Bit e Γ s fun a => bitOf (P a)

/-- A string of `n` bits is computed with `s` gates. -/
abbrev Vec (n : α → ℕ) (y : α → ℕ → F2) : Prop := Makes e Γ s (fun a i => i < n a) y

/-- `n` strings of `m` bits are computed with `s` gates. -/
abbrev Mat (n m : α → ℕ) (y : α → ℕ → ℕ → F2) : Prop :=
  Makes e Γ s (fun a (k : ℕ × ℕ) => k.1 < n a ∧ k.2 < m a) fun a k => y a k.1 k.2

/-- `n` tables, each of `m` strings of `l` bits, are computed with `s` gates. -/
abbrev Cube (n m l : α → ℕ) (y : α → ℕ → ℕ → ℕ → F2) : Prop :=
  Makes e Γ s (fun a (k : ℕ × ℕ × ℕ) => k.1 < n a ∧ k.2.1 < m a ∧ k.2.2 < l a) fun a k => y a k.1 k.2.1 k.2.2

end

variable {e : α → Tree} {e' : α' → Tree} {Γ : Scope α ι} {Γ' : Scope α' ι'} {π : α' → α} {s t u : α → ℕ}

namespace Makes
variable {D D' : α → κ → Prop} {y z : α → κ → F2}

/-- The scope in which a result is at hand. -/
abbrev scope (_ : Makes e Γ s D y) : Scope α ι := Γ

/-- Restates the values. -/
theorem is (h : Makes e Γ s D y) (value : ∀ a, Γ.live a → ∀ k, D a k → y a k = z a k) : Makes e Γ s D z :=
  h.reindex (fun _ k => k) .var (fun _ _ => le_rfl) fun a live k hk => ⟨hk, value a live k hk⟩

/-- Restates the values and the cost. -/
theorem as (h : Makes e Γ s D y) (value : ∀ a, Γ.live a → ∀ k, D' a k → y a k = z a k := by intros; rfl)
    (cost : ∀ a, Γ.live a → s a ≤ t a := by count) (range : ∀ a, Γ.live a → ∀ k, D' a k → D a k := by in_range) :
    Makes e Γ t D' z :=
  h.reindex (fun _ k => k) .var cost fun a live k hk => ⟨range a live k hk, value a live k hk⟩

variable (h : Makes e Γ free D y) [Within e' Γ' e Γ π]
include h

/-- Reads one bit. -/
theorem get (f : α' → κ) (range : ∀ a, Γ'.live a → D (π a) (f a) := by in_range) (hf : PTime e' f := by ptime) :
    Bit e' Γ' free fun a => y (π a) (f a) :=
  (h.within (e' := e') (Γ' := Γ')).reindex (fun a _ => f a) hf.weaken (fun _ _ => le_rfl)
    fun a live _ _ => ⟨range a live, rfl⟩

/-- Reads a string. -/
theorem slice (n : α' → ℕ) (f : α' → ℕ → κ) (range : ∀ a, Γ'.live a → ∀ i < n a, D (π a) (f a i) := by in_range)
    (hf : PTime (counted e') fun p => f p.1 p.2 := by ptime) : Vec e' Γ' free n fun a i => y (π a) (f a i) :=
  (h.within (e' := e') (Γ' := Γ')).reindex f hf (fun _ _ => le_rfl) fun a live i hi => ⟨range a live i hi, rfl⟩

/-- Reads a table. -/
theorem block (n m : α' → ℕ) (f : α' → ℕ → ℕ → κ)
    (range : ∀ a, Γ'.live a → ∀ i < n a, ∀ k < m a, D (π a) (f a i k) := by in_range)
    (hf : PTime (ext e' fun _ => ℕ × ℕ) fun p => f p.1 p.2.1 p.2.2 := by ptime) :
    Mat e' Γ' free n m fun a i k => y (π a) (f a i k) :=
  (h.within (e' := e') (Γ' := Γ')).reindex (fun a (k : ℕ × ℕ) => f a k.1 k.2) hf (fun _ _ => le_rfl)
    fun a live k hk => ⟨range a live _ hk.1 _ hk.2, rfl⟩

end Makes

/-! ## Single gates -/

section Gates
variable {x y : α → F2} {P Q : α → Prop}

/-- A bit that the printer knows costs nothing. -/
theorem Bit.const (c : α → F2) (hc : PTime e c := by ptime) : Bit e Γ free c :=
  .wires (fun a _ => .inr (c a)) (by ptime) fun _ _ _ _ _ => rfl

theorem Bit.zero : Bit e Γ free fun _ => 0 := Bit.const _ (.const 0)

/-- A gate whose operation the printer chooses. -/
theorem Bit.gate (op : α → F2 → F2 → F2) (hx : Bit e Γ s x) (hy : Bit e Γ t y) (hop : PTime e op := by ptime) :
    Bit e Γ (fun a => s a + t a + 1) fun a => op a (x a) (y a) :=
  (Makes.bind hx fun _ => Makes.bind (s := t) (D := fun _ (_ : Unit) => True) (y := fun a _ => y a) hy.within fun _ =>
    Makes.gate op hop (.inl (.inr ())) (.inr ()) fun a _ h => congrArg₂ (op a) (h.1.2 () trivial) (h.2 () trivial)).mono
      fun _ _ => le_rfl

theorem Bit.op (op : F2 → F2 → F2) (hx : Bit e Γ s x) (hy : Bit e Γ t y) :
    Bit e Γ (fun a => s a + t a + 1) fun a => op (x a) (y a) := Bit.gate (fun _ => op) hx hy (.const op)

theorem Bit.add (hx : Bit e Γ s x) (hy : Bit e Γ t y) : Bit e Γ (fun a => s a + t a + 1) fun a => x a + y a :=
  Bit.op (· + ·) hx hy

theorem Bit.mul (hx : Bit e Γ s x) (hy : Bit e Γ t y) : Bit e Γ (fun a => s a + t a + 1) fun a => x a * y a :=
  Bit.op (· * ·) hx hy

theorem Test.eq (hx : Bit e Γ s x) (hy : Bit e Γ t y) : Test e Γ (fun a => s a + t a + 1) fun a => x a = y a :=
  Bit.op (fun u v => bitOf (u = v)) hx hy

/-- Any connective costs one gate. -/
theorem Test.op (c : Prop → Prop → Prop) (hP : Test e Γ s P) (hQ : Test e Γ t Q) :
    Test e Γ (fun a => s a + t a + 1) fun a => c (P a) (Q a) := by
  simpa only [bitOf_eq_one] using Bit.op (fun u v => bitOf (c (u = 1) (v = 1))) hP hQ

theorem Test.and (hP : Test e Γ s P) (hQ : Test e Γ t Q) : Test e Γ (fun a => s a + t a + 1) fun a => P a ∧ Q a :=
  Test.op And hP hQ

/-- A choice between two bits costs three gates. -/
theorem Bit.choose [∀ a, Decidable (P a)] (hP : Test e Γ s P) (hx : Bit e Γ t x) (hy : Bit e Γ free y) :
    Bit e Γ (fun a => s a + t a + 3) fun a => if P a then x a else y a :=
  .as (Bit.add (Bit.mul hP (Bit.op (· - ·) hx hy)) hy) fun a _ _ _ => by simp only [bitOf_eq]; split_ifs <;> ring

/-- A choice that the printer makes costs nothing. -/
theorem Bit.ite (c : α → Prop) [∀ a, Decidable (c a)] (yes : Bit e (Γ.assume c) s x) (no : Bit e (Γ.assume (¬c ·)) t y)
    (hc : PDec e c := by ptime) : Bit e Γ (fun a => if c a then s a else t a) fun a => if c a then x a else y a :=
  .cases c (yes.is fun _ live _ _ => (ite_eq_left live.2).symm) (no.is fun _ live _ _ => (ite_eq_right live.2).symm) hc

end Gates

/-! ## Parallel loops -/

/-- A string, bit by bit. -/
theorem Vec.of (n : α → ℕ) {s w} (body : Bit (counted e) (Γ.loop n) s w) (hn : PTime e n := by ptime) :
    Vec e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) n fun a i => w ⟨a, i⟩ :=
  (Makes.each n body hn).reindex (fun _ i => (i, ())) (by ptime) (fun _ _ => le_rfl) fun _ _ _ hi => ⟨⟨hi, trivial⟩, rfl⟩

/-- A table, string by string. -/
theorem Mat.of (n m : α → ℕ) {s y} (body : Vec (counted e) (Γ.loop n) s (fun p => m p.1) y) (hn : PTime e n := by ptime) :
    Mat e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) n m fun a i => y ⟨a, i⟩ := Makes.each n body hn

theorem Cube.of (n m l : α → ℕ) {s} {y : (Counted α) → ℕ × ℕ → F2}
    (body : Makes (counted e) (Γ.loop n) s (fun p k => k.1 < m p.1 ∧ k.2 < l p.1) y) (hn : PTime e n := by ptime) :
    Cube e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) n m l fun a i k j => y ⟨a, i⟩ (k, j) := Makes.each n body hn

/-- A table, entry by entry. -/
theorem Mat.entries (n m : α → ℕ) {s w} (body : Bit (counted (counted e)) ((Γ.loop n).loop fun p => m p.1) s w)
    (hn : PTime e n := by ptime) (hm : PTime e m := by ptime) :
    Mat e Γ (fun a => ∑ i ∈ range (n a), ∑ k ∈ range (m a), s ⟨⟨a, i⟩, k⟩) n m fun a i k => w ⟨⟨a, i⟩, k⟩ :=
  Mat.of n m (Vec.of _ body hm.weaken) hn

/-- Two sets of bits together. The printer knows which indices belong to the first. -/
theorem Makes.union {D D' : α → κ → Prop} {y z : α → κ → F2} (first : Makes e Γ s D y) (second : Makes e Γ t D' z)
    [∀ a k, Decidable (D a k)] (hD : PDec (ext e fun _ => κ) fun p => D p.1 p.2 := by ptime) :
    Makes e Γ (fun a => s a + t a) (fun a k => D a k ∨ D' a k) fun a k => if D a k then y a k else z a k :=
  Makes.bind first fun _ => Makes.bind (t := free) second.within fun _ =>
    .wires (fun a k => if D a k then .inl (.inl (.inr k)) else .inl (.inr k)) (by ptime) fun a x hx k hk => by
      split_ifs with h
      exacts [hx.1.2 k h, hx.2 k (hk.resolve_left h)]

/-- A string from two parts. -/
theorem Vec.append {m n : α → ℕ} {y z : α → ℕ → F2} (first : Vec e Γ s m y) (second : Vec e Γ t n z)
    (hm : PTime e m := by ptime) :
    Vec e Γ (fun a => s a + t a) (fun a => m a + n a) fun a i => if i < m a then y a i else z a (i - m a) :=
  .as (Makes.union first (Makes.reindex (t := t) (D' := fun a i => i - m a < n a) (z := fun a i => z a (i - m a)) second
    (fun a i => i - m a) (by ptime) (fun _ _ => le_rfl) fun _ _ _ h => ⟨h, rfl⟩))

/-! ## Sequential loops -/

/-- A loop whose state after `i` rounds is the string `y i` of `w i` bits. -/
theorem Vec.iterate (n : α → ℕ) (w : α → ℕ → ℕ) (y : α → ℕ → ℕ → F2) {s} (start : Vec e Γ t (w · 0) (y · 0))
    (body :
      Vec (counted e) ((Γ.loop n).push (fun p k => k < w p.1 p.2) fun p => y p.1 p.2) free
        (fun p => w p.1 p.2) (fun p => y p.1 p.2) →
      Vec (counted e) ((Γ.loop n).push (fun p k => k < w p.1 p.2) fun p => y p.1 p.2)
        s (fun p => w p.1 (p.2 + 1)) fun p => y p.1 (p.2 + 1))
    (hn : PTime e n := by ptime) (hw : PTime (counted e) fun p => w p.1 p.2 := by ptime) :
    Vec e Γ (fun a => t a + ∑ i ∈ range (n a), s ⟨a, i⟩) (fun a => w a (n a)) fun a => y a (n a) := by
  refine Makes.bind start fun first => ?_
  -- The first round reads the start, and the later ones read the state.
  have rounds := Makes.loop (e := e) (Γ := Γ.push (fun a k => k < w a 0) (y · 0)) (s := s) n
    (fun a i => if i = 0 then 0 else w a i) y (fun _ => rfl) (by
      have state := Makes.last (e := counted e) (Γ := (Γ.push (fun a k => k < w a 0) (y · 0)).loop n)
        (D := fun p k => k < if p.2 = 0 then 0 else w p.1 p.2) (y := fun p => y p.1 p.2)
      refine (Makes.bind (s := free) (t := s) (D := fun p k => k < w p.1 p.2) (y := fun p => y p.1 p.2) ?_ fun _ => ?_).mono
        (by simp)
      · exact (Makes.cases (fun p => p.2 = 0) (s := free) (t := free)
          (.as first.within (fun p live _ _ => by rw [live.2]) (by simp) fun p live k => by rw [live.2]; exact id)
          (.as state.within (by simp) (by simp) fun p live k => by simp [live.2]) (by ptime)).mono (by simp)
      · exact (body .last).within (π := fun p => p) (inside :=
          ⟨.self, fun _ h => h, fun i => i.elim (fun i => .inl (.inl (.inl i))) .inr, by ptime, fun _ _ h => ⟨h.1.1.1, h.2⟩⟩))
    hn (by ptime)
  refine (Makes.cases (fun a => n a = 0) (s := free) (t := fun a => ∑ i ∈ range (n a), s ⟨a, i⟩)
    (.as first.within (fun a live _ _ => by rw [live.2]) (by simp) fun a live k => by simp [live.2])
    (.as rounds.within (by simp) (by simp) fun a live k => by simp [live.2]) (by ptime)).mono fun a _ => ?_
  split_ifs <;> simp

/-- Each bit of a string is computed from the earlier ones. -/
theorem Vec.recurrence (n : α → ℕ) (y : α → ℕ → F2) {s}
    (body : Vec (counted e) ((Γ.loop n).push (fun p k => k < p.2) fun p => y p.1) free (fun p => p.2) (fun p => y p.1) →
      Bit (counted e) ((Γ.loop n).push (fun p k => k < p.2) fun p => y p.1) s fun p => y p.1 p.2)
    (hn : PTime e n := by ptime) : Vec e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) n y :=
  Makes.loop n (fun _ i => i) (fun a _ => y a) (fun _ => rfl) (Makes.bind (t := free) (body .last) fun _ =>
    .wires (fun p k => if k < p.2 then .inl (.inl (.inr k)) else .inl (.inr ())) (by ptime) fun p x hx k hk => by
      split_ifs with h
      exacts [hx.1.2 k h, (hx.2 () trivial).trans (congrArg (y p.1) (by omega))]) hn .var

/-- A bit that takes in one more bit, through one gate, in each of the rounds that satisfy `c`. -/
theorem Bit.fold (n : α → ℕ) (c : (Counted α) → Prop) [∀ p, Decidable (c p)] (op : (Counted α) → F2 → F2 → F2)
    (acc : α → ℕ → F2) {s w} (body : Bit (counted e) ((Γ.loop n).assume c) s w) (start : PTime e (acc · 0))
    (step : ∀ a i, acc a (i + 1) = if c ⟨a, i⟩ then op ⟨a, i⟩ (acc a i) (w ⟨a, i⟩) else acc a i) (hn : PTime e n)
    (hc : PDec (counted e) c) (hop : PTime (counted e) op) :
    Bit e Γ (fun a => ∑ i ∈ range (n a), if c ⟨a, i⟩ then s ⟨a, i⟩ + 1 else 0) fun a => acc a (n a) := by
  refine (Vec.iterate (e := e) (Γ := Γ) (t := free) (s := fun p => if c p then s p + 1 else 0) n (fun _ _ => 1)
    (fun a i _ => acc a i) ((Bit.const (Γ := Γ) _ start).slice _ fun _ _ => ()) (fun old => ?_) hn).reindex
      (fun _ _ => 0) (.const _) (by simp) fun _ _ _ _ => ⟨Nat.one_pos, rfl⟩
  have new := Makes.within (e' := counted e) (π := fun p => p)
    (Γ' := ((Γ.loop n).push (fun _ k => k < 1) fun p _ => acc p.1 p.2).assume c) body
    (inside := ⟨.self, fun _ h => h, fun i => .inl i, by ptime, fun _ _ h => h.1⟩)
  exact Makes.reindex (Bit.ite c (Bit.gate op (old.get fun _ => 0) new hop) (old.get fun _ => 0) hc) (fun _ _ => ())
    (.const _) (by simp) fun p _ _ _ => ⟨trivial, (step p.1 p.2).symm⟩

section Folds
variable (n : α → ℕ) {s : (Counted α) → ℕ} {w : (Counted α) → F2} {P : (Counted α) → Prop}

/-- A sum over the terms that the printer selects. -/
theorem Bit.sumWhere (c : (Counted α) → Prop) [∀ p, Decidable (c p)] (body : Bit (counted e) ((Γ.loop n).assume c) s w)
    (hn : PTime e n := by ptime) (hc : PDec (counted e) c := by ptime) :
    Bit e Γ (fun a => ∑ i ∈ range (n a) with c ⟨a, i⟩, (s ⟨a, i⟩ + 1)) fun a => ∑ i ∈ range (n a) with c ⟨a, i⟩, w ⟨a, i⟩ := by
  simp only [sum_filter]
  exact Bit.fold n c (fun _ => (· + ·)) (fun a m => ∑ i ∈ range m, if c ⟨a, i⟩ then w ⟨a, i⟩ else 0) body (.const 0)
    (fun a i => by rw [sum_range_succ]; split_ifs <;> simp) hn hc (.const _)

/-- A sum costs one gate for each term. -/
theorem Bit.sum (body : Bit (counted e) (Γ.loop n) s w) (hn : PTime e n := by ptime) :
    Bit e Γ (fun a => ∑ i ∈ range (n a), (s ⟨a, i⟩ + 1)) fun a => ∑ i ∈ range (n a), w ⟨a, i⟩ := by
  simpa only [filter_true_of_mem fun _ _ => trivial] using Bit.sumWhere (Γ := Γ) n (fun _ => True) body.within hn (.const _)

/-- A string is compared with one that the printer knows. -/
theorem Test.equals (c : (Counted α) → F2) (body : Bit (counted e) (Γ.loop n) s w) (hn : PTime e n := by ptime)
    (hc : PTime (counted e) c := by ptime) :
    Test e Γ (fun a => ∑ i ∈ range (n a), (s ⟨a, i⟩ + 1)) fun a => ∀ i < n a, w ⟨a, i⟩ = c ⟨a, i⟩ :=
  Bit.fold n (fun _ => True) (fun p u v => bitOf (u = 1 ∧ v = c p)) (fun a m => bitOf (∀ i < m, w ⟨a, i⟩ = c ⟨a, i⟩))
    body.within ((PTime.const (bitOf True)).congr (by simp))
    (fun a i => by simp only [ite_true, bitOf_eq_one, Nat.forall_lt_succ_right]) hn (.const _)
    (hc.finiteCases (δ := fun _ _ => F2 → F2 → F2) (f := fun _ (b u v : F2) => bitOf (u = 1 ∧ v = b)) fun _ => .const _)

/-- A conjunction costs one gate for each term. -/
theorem Test.all (body : Test (counted e) (Γ.loop n) s P) (hn : PTime e n := by ptime) :
    Test e Γ (fun a => ∑ i ∈ range (n a), (s ⟨a, i⟩ + 1)) fun a => ∀ i < n a, P ⟨a, i⟩ := by
  simpa only [bitOf_eq_one] using Test.equals n (fun _ => 1) body hn (.const _)

end Folds
end ConcreteGap.Circuit
