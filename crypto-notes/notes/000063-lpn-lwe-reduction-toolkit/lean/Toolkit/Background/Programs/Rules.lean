import Toolkit.Background.Probability.Independence
import Toolkit.Definitions.Reductions
/-! Programs for branches, tables, vectors and matrices, with their numbers of steps. -/
namespace Toolkit
noncomputable section
open Classical Law Matrix
variable {B : Operations} {X Y Z W : Type} [Layout X] [Layout Y] [Layout Z] [Layout W] {c d e : ℕ}

@[simp] theorem cells_atom (X : Type) : @cells X (.atom X) = 1 := rfl

@[simp] theorem cells_prod : cells (X × Y) = cells X + cells Y := rfl

@[simp] theorem cells_array (ι : Type) [Fintype ι] : cells (ι → X) = Fintype.card ι * cells X := by
  rw [← Nat.card_eq_fintype_card]; rfl

@[simp] theorem cells_matrix (m n : Type) [Fintype m] [Fintype n] :
    cells (Matrix m n X) = Fintype.card m * (Fintype.card n * cells X) := by
  rw [← cells_array n]; exact cells_array (X := n → X) m

/-! ## Sequencing -/

theorem Program.congr {f g : X → Law Y} (h : Program B f c) (e : ∀ x, g x = f x) : Program B g c := funext e ▸ h

theorem Computes.congr {f g : X → Y} (h : Computes B f c) (e : ∀ x, g x = f x) : Computes B g c := funext e ▸ h

/-- Run a known program on a computed argument. -/
@[elab_without_expected_type] theorem Program.call {g : Y → Law Z} {f : X → Y} (hg : Program B g d) (hf : Computes B f c) :
    Program B (fun x => g (f x)) (c + d) := hf.comp hg

theorem Program.draw {μ : Law Y} (h : Draws B μ c) : Program B (fun _ : X => μ) (c + 1) :=
  (h.call (Program.const (X := X) ())).le (by simp [add_comm])

theorem Computes.id : Computes B (fun x : X => x) 0 := Program.id

theorem Computes.const {y : Y} : Computes B (fun _ : X => y) (cells Y) := Program.const y

theorem Computes.fst {f : X → Y × Z} (h : Computes B f c) : Computes B (fun x => (f x).1) c := Program.fst.call h

theorem Computes.snd {f : X → Y × Z} (h : Computes B f c) : Computes B (fun x => (f x).2) c := Program.snd.call h

theorem Computes.pair {f : X → Y} {g : X → Z} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => (f x, g x)) (c + d) := Program.pair hf hg

@[elab_without_expected_type] theorem Program.call₂ {h : Y × Z → Law W} {f : X → Y} {g : X → Z} (hh : Program B h e)
    (hf : Computes B f c) (hg : Computes B g d) : Program B (fun x => h (f x, g x)) (c + d + e) := hh.call (hf.pair hg)

/-- `let y ← f x; g x y`. -/
theorem Program.bind {f : X → Law Y} {g : X → Y → Law Z} (hf : Program B f c)
    (hg : Program B (fun p : X × Y => g p.1 p.2) d) : Program B (fun x => f x >>= g x) (c + d) :=
  (((Program.id.pair hf).comp hg).congr fun _ => by simp).le (by simp)

theorem Program.map {f : X → Law Y} {g : X → Y → Z} (hf : Program B f c)
    (hg : Computes B (fun p : X × Y => g p.1 p.2) d) : Program B (fun x => (f x).map (g x)) (c + d) :=
  hf.bind (g := fun x y => pure (g x y)) hg

/-! ## Arrays and tables -/

section arrays
variable {ι κ : Type}

theorem Program.pi [Fintype ι] {f : X → ι → Law Y} (h : ∀ i, Program B (fun x => f x i) c) :
    Program B (fun x => pi (f x)) (Fintype.card ι * (c + 1)) :=
  (Program.array (c := fun _ => c) h).le (by simp)

theorem Computes.array [Fintype ι] {f : X → ι → Y} (h : ∀ i, Computes B (fun x => f x i) c) :
    Computes B f (Fintype.card ι * (c + 1)) :=
  (Program.pi (f := fun x i => pure (f x i)) h).congr fun _ => by simp

theorem Computes.get [Finite ι] {f : X → ι → Y} {i : ι} (h : Computes B f c) : Computes B (fun x => f x i) c :=
  (Program.get i).call h

theorem Computes.lookup [Finite ι] {f : X → ι → Y} {g : X → ι} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x (g x)) (c + d + (2 + Nat.card ι * (cells Y - 1))) := Program.lookup.call (hf.pair hg)

/-- Any function on a small type, as a table. -/
theorem Computes.table [Fintype ι] (t : ι → Y) :
    Computes B t (Fintype.card ι * cells Y + (2 + Nat.card ι * (cells Y - 1))) :=
  (Computes.lookup (f := fun _ => t) Computes.const Computes.id).le (by simp)

theorem Computes.sumElim [Fintype ι] [Fintype κ] {f : X → ι → Y} {g : X → κ → Y} (hf : Computes B f c)
    (hg : Computes B g d) :
    Computes B (fun x => Sum.elim (f x) (g x)) (c + d + (Fintype.card ι + Fintype.card κ)) :=
  Program.call (g := fun p : (ι → Y) × (κ → Y) => pure (Sum.elim p.1 p.2))
    ((Computes.array (c := 0) fun i => by cases i; exacts [Computes.id.fst.get, Computes.id.snd.get]).le (by simp))
      (hf.pair hg)

theorem Computes.reindex [Finite ι] [Fintype κ] {f : X → ι → Y} {r : κ → ι} (hf : Computes B f c) :
    Computes B (fun x => f x ∘ r) (c + Fintype.card κ) :=
  Program.call (g := fun a : ι → Y => pure (a ∘ r)) ((Computes.array (c := 0) fun _ => Computes.id.get).le (by simp)) hf

/-- Case on a computed index: every case is charged. -/
theorem Program.case [Fintype ι] {g : X → ι} {f : ι → X → Law Y} {c : ι → ℕ} (hg : Computes B g d)
    (hf : ∀ i, Program B (f i) (c i)) : Program B (fun x => f (g x) x)
      (∑ i, (c i + 1) + d + (2 + Nat.card ι * (cells Y - 1))) :=
  (((Program.array hf).map (g := fun x a => a (g x)) (d := 0 + (0 + d) + (2 + Nat.card ι * (cells Y - 1)))
    (Computes.id.snd.lookup (Program.call hg Computes.id.fst))).congr fun x =>
    Law.ext' fun φ => by rw [ex_map, ex_pi_apply]).le (by omega)

end arrays

/-! ## Branches -/

/-- A branch known when the program is written. -/
theorem Program.iteStatic {P : Prop} [Decidable P] {f g : X → Law Y} (hf : Program B f c) (hg : Program B g d) :
    Program B (fun x => if P then f x else g x) (max c d) := by
  split; exacts [hf.le (le_max_left _ _), hg.le (le_max_right _ _)]

theorem Computes.iteStatic {P : Prop} [Decidable P] {f g : X → Y} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => if P then f x else g x) (max c d) := by
  split; exacts [hf.le (le_max_left _ _), hg.le (le_max_right _ _)]

/-- A branch on a computed test. -/
theorem Program.ite {P : X → Prop} [∀ x, Decidable (P x)] {f g : X → Law Y} (hP : Computes B (fun x => decide (P x)) e)
    (hf : Program B f c) (hg : Program B g d) :
    Program B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * (cells Y - 1)) :=
  ((Program.case (f := fun b => cond b f g) (c := fun b => cond b c d) hP fun b => by cases b; exacts [hg, hf]).congr
    fun x => by by_cases h : P x <;> simp [h]).le (by simp; omega)

theorem Computes.ite {P : X → Prop} [∀ x, Decidable (P x)] {f g : X → Y} (hP : Computes B (fun x => decide (P x)) e)
    (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * (cells Y - 1)) :=
  (Program.ite hP hf hg).congr fun x => by by_cases h : P x <;> simp [h]

section
variable {P : X → Prop} [∀ x, Decidable (P x)] {A ι : Type}

theorem Program.iteCell {f g : X → Law A} (hP : Computes B (fun x => decide (P x)) e) (hf : Program B f c)
    (hg : Program B g d) :
    Program B (fun x => if P x then f x else g x) (e + c + d + 4) := (Program.ite hP hf hg).le (by simp)

theorem Computes.iteCell {f g : X → A} (hP : Computes B (fun x => decide (P x)) e) (hf : Computes B f c)
    (hg : Computes B g d) :
    Computes B (fun x => if P x then f x else g x) (e + c + d + 4) := (Computes.ite hP hf hg).le (by simp)

theorem Program.iteWide {f g : X → Law Y} (hP : Computes B (fun x => decide (P x)) e) (hf : Program B f c)
    (hg : Program B g d) :
    Program B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * cells Y) := (Program.ite hP hf hg).le (by omega)

theorem Computes.iteWide {f g : X → Y} (hP : Computes B (fun x => decide (P x)) e) (hf : Computes B f c)
    (hg : Computes B g d) :
    Computes B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * cells Y) := (Computes.ite hP hf hg).le (by omega)

theorem Computes.lookupCell [Finite ι] {f : X → ι → A} {g : X → ι} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x (g x)) (c + d + 2) := (hf.lookup hg).le (by simp)

theorem Computes.lookupWide [Fintype ι] {f : X → ι → Y} {g : X → ι} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x (g x)) (c + d + (2 + Fintype.card ι * cells Y)) :=
  (hf.lookup hg).le (by rw [Nat.card_eq_fintype_card]; gcongr; omega)

theorem Computes.tableCell [Fintype ι] (t : ι → A) : Computes B t (Fintype.card ι + 2) :=
  (Computes.table t).le (by simp)

/-- Select many rows along a computed index map in linear cost: transpose once, then read cell by cell. -/
theorem Computes.gather {κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] {f : X → ι → n → A} {g : X → κ → ι}
    (hf : Computes B f c) (hg : Computes B g d) : Computes B (fun x k => f x (g x k))
      (c + d + (Fintype.card n * (Fintype.card ι + 1) + Fintype.card κ * (Fintype.card n * 3 + 1))) := by
  have t : Computes B (fun (p : (ι → n → A) × (κ → ι)) j i => p.1 i j) (Fintype.card n * (Fintype.card ι * (0 + 1) + 1)) :=
    Computes.array fun _ => Computes.array fun _ => Computes.id.fst.get.get
  have u : Computes B (fun (p : (n → ι → A) × (κ → ι)) k j => p.1 j (p.2 k))
      (Fintype.card κ * (Fintype.card n * (0 + 0 + 2 + 1) + 1)) :=
    Computes.array fun _ => Computes.array fun _ => Computes.id.fst.get.lookupCell Computes.id.snd.get
  exact (Program.call₂ (Program.call₂ u t Computes.id.snd) hf hg).le (le_of_eq (by ring))

end

theorem Computes.decideTrue {f : X → Bool} (h : Computes B f c) : Computes B (fun x => decide (f x = true)) c :=
  h.congr fun _ => by simp

theorem Computes.not {P : X → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (¬ P x)]
    (h : Computes B (fun x => decide (P x)) c) :
    Computes B (fun x => decide (¬ P x)) (c + 4) :=
  ((Program.call (Computes.table Bool.not) h).le (by simp)).congr fun x => by by_cases h : P x <;> simp [h]

theorem Computes.and {P Q : X → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)] [∀ x, Decidable (P x ∧ Q x)]
    (h : Computes B (fun x => decide (P x)) c) (k : Computes B (fun x => decide (Q x)) d) :
    Computes B (fun x => decide (P x ∧ Q x)) (c + d + 5) :=
  Computes.congr ((h.ite k (Computes.const (y := false))).le (by simp)) fun x => by by_cases h : P x <;> simp [h]

theorem Computes.forall_mem {ι : Type} (s : Finset ι) {P : X → ι → Prop} (h : ∀ i, Computes B (fun x => decide (P x i)) c) :
    Computes B (fun x => decide (∀ i ∈ s, P x i)) (s.card * (c + 5) + 1) := by
  induction s using Finset.induction_on with
  | empty => exact Computes.congr ((Computes.const (y := true)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Computes.congr (((h a).and ih).le (by rw [Finset.card_insert_of_notMem ha]; nlinarith)) (by simp)

section
open Fintype (card)
variable {ι : Type}

/-- A counter step: apply the table `t` when the bit is set. -/
theorem Computes.stepIf [Fintype ι] (t : ι → ι) :
    Computes B (fun p : Bool × ι => bif p.1 then t p.2 else p.2) (card ι + 6) :=
  Computes.congr ((Computes.iteCell Computes.id.fst.decideTrue
    (Program.call (Computes.tableCell t) Computes.id.snd) Computes.id.snd).le (by simp))
    fun p => by cases p.1 <;> simp

theorem Computes.boolAnd {f g : X → Bool} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x && g x) (c + d + 5) :=
  Computes.congr ((Computes.iteCell hf.decideTrue hg (Computes.const (y := false))).le (by simp)) fun x =>
    by cases f x <;> simp

theorem Computes.xorPair : Computes B (fun p : Bool × Bool => xor p.1 p.2) 8 :=
  Computes.congr (Computes.stepIf Bool.not) fun p => by cases p.1 <;> simp

/-- A parity of stored bits (`p` flips at each bit equal to `w`): the table of `not` is written once. -/
theorem Computes.parity [DecidableEq ι] {v : X → ι → Bool} (h : ∀ i, Computes B (fun x => v x i) 0) {p : Finset ι → X → Bool}
    {z w : Bool}
    (p0 : ∀ x, p ∅ x = z) (p1 : ∀ a s, a ∉ s → ∀ x, p (insert a s) x = if v x a = w then !p s x else p s x)
    (s : Finset ι) : Computes B (p s) (7 * s.card + 1) := by
  have a : ∀ s : Finset ι, ∃ q : X × (Bool → Bool) → Bool, Computes B q (6 * s.card + 1) ∧ ∀ x, q (x, Bool.not) = p s x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Computes.const, fun x => (p0 x).symm⟩
    | insert a s ha ih =>
      obtain ⟨q, hq, e⟩ := ih
      have I : Computes B (fun y : (X × (Bool → Bool)) × Bool => y) 0 := Computes.id
      have b := Computes.decideTrue (Program.call (h a) I.fst.fst)
      have n := I.fst.snd.lookupCell I.snd
      rw [Finset.card_insert_of_notMem ha]
      cases w
      · exact ⟨_, (Program.call₂ (Computes.iteCell b I.snd n) Computes.id hq).le (by simp; omega), fun x => by
          rw [p1 a s ha, ← e]; cases k : v x a <;> simp [k]⟩
      · exact ⟨_, (Program.call₂ (Computes.iteCell b n I.snd) Computes.id hq).le (by simp; omega), fun x =>
        by rw [p1 a s ha, ← e]⟩
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ 2 ≤ s.card) with k | k | k
  · rw [Finset.card_eq_zero.1 k]; exact Computes.congr Computes.const p0
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 k
    exact Computes.congr ((Program.call (Computes.tableCell fun b => if b = w then !z else z) (h i)).le (by simp)) fun x =>
      by
      rw [← p0 x]; exact p1 i ∅ (by simp) x
  · obtain ⟨q, hq, e⟩ := a s
    exact Computes.congr ((Program.call₂ hq Computes.id (Computes.const (y := Bool.not))).le (by simp; omega)) fun x =>
      (e x).symm
end

/-! ## Ring elements, vectors and matrices -/

section arith
variable {R : Type} [Ring R] [Finite R] [Arith B R] {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
open Fintype (card)

theorem Computes.add {f g : X → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x + g x) (c + d + 1) :=
  Program.call Arith.add (hf.pair hg)

theorem Computes.sub {f g : X → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x - g x) (c + d + 1) :=
  Program.call Arith.sub (hf.pair hg)

theorem Computes.mul {f g : X → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x * g x) (c + d + 1) :=
  Program.call Arith.mul (hf.pair hg)

theorem Computes.neg {f : X → R} (hf : Computes B f c) : Computes B (fun x => - f x) (c + 2) :=
  Computes.congr (((Computes.const (y := 0)).sub hf).le (by simp; omega)) (by simp)

theorem Computes.eq {f g : X → R} [∀ x, Decidable (f x = g x)] (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => decide (f x = g x)) (c + d + 1) :=
  (Program.call Arith.eq (hf.pair hg)).congr fun x => by by_cases h : f x = g x <;> simp [h]

theorem Computes.sum {ι : Type} {s : Finset ι} {f : X → ι → R} (h : ∀ i, Computes B (fun x => f x i) c) :
    Computes B (fun x => ∑ i ∈ s, f x i) (s.card * (c + 1) + 1) := by
  induction s using Finset.induction_on with
  | empty => exact Computes.congr ((Computes.const (y := 0)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Computes.congr (((h a).add ih).le (by rw [Finset.card_insert_of_notMem ha]; nlinarith))
      fun _ => Finset.sum_insert ha

/-- A binary operation, given its cost on a pair of stored arguments. -/
theorem Computes.op₂ {k : ℕ} (op : Y → Z → W) (h : Computes B (fun p : Y × Z => op p.1 p.2) k) {f : X → Y} {g : X → Z}
    (hf : Computes B f c) (hg : Computes B g d) : Computes B (fun x => op (f x) (g x)) (c + d + k) :=
  Program.call h (hf.pair hg)

theorem Computes.entry {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n Y} {i j} (h : Computes B f c) :
    Computes B (fun x => f x i j) c := Computes.get (Computes.get (Y := n → Y) h)

theorem Computes.row {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n Y} {i} (h : Computes B f c) :
    Computes B (fun x => f x i) c := Computes.get (Y := n → Y) h

theorem Computes.of {m n : Type} [Finite m] [Finite n] {f : X → m → n → Y} (h : Computes B f c) :
    Computes B (fun x => Matrix.of (f x)) c := h

theorem Computes.matrix {f : X → Matrix m n Y} (h : ∀ i j, Computes B (fun x => f x i j) c) :
    Computes B f (card m * (card n * (c + 1) + 1)) := Computes.array (Y := n → Y) fun i => Computes.array fun j => h i j

theorem Computes.addVec {f g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x + g x) (c + d + card n * 2) :=
  Computes.op₂ (· + ·) (Computes.array fun _ => Computes.id.fst.get.add Computes.id.snd.get) hf hg

theorem Computes.subVec {f g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x - g x) (c + d + card n * 2) :=
  Computes.op₂ (· - ·) (Computes.array fun _ => Computes.id.fst.get.sub Computes.id.snd.get) hf hg

theorem Computes.mulVecs {f g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x * g x) (c + d + card n * 2) :=
  Computes.op₂ (· * ·) (Computes.array fun _ => Computes.id.fst.get.mul Computes.id.snd.get) hf hg

theorem Computes.negVec {f : X → n → R} (hf : Computes B f c) : Computes B (fun x => - f x) (c + card n * 3) :=
  Program.call (g := fun v : n → R => pure (-v)) (Computes.array fun _ => Computes.id.get.neg) hf

theorem Computes.smulVec {f : X → R} {g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x • g x) (c + d + card n * 2) :=
  Computes.op₂ (· • ·) (Computes.array fun _ => Computes.id.fst.mul Computes.id.snd.get) hf hg

theorem Computes.eqVec {f g : X → n → R} [∀ x, Decidable (f x = g x)] (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => decide (f x = g x)) (c + d + (card n * 6 + 1)) := by
  have h := Computes.forall_mem (B := B) (P := fun (p : (n → R) × (n → R)) i => p.1 i = p.2 i) Finset.univ
    fun _ => Computes.eq Computes.id.fst.get Computes.id.snd.get
  refine ((Program.call₂ h hf hg).le (by simp)).congr fun x => congrArg pure (decide_eq_decide.2 ?_)
  simp [funext_iff]

theorem Computes.dot {f g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x ⬝ᵥ g x) (c + d + (card n * 2 + 1)) :=
  Computes.op₂ (· ⬝ᵥ ·) (Computes.sum (c := 1) (s := Finset.univ) (f := fun (p : (n → R) × (n → R)) i => p.1 i * p.2 i)
    fun _ => Computes.id.fst.get.mul Computes.id.snd.get) hf hg

theorem Computes.mulVec {f : X → Matrix m n R} {g : X → n → R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x *ᵥ g x) (c + d + card m * (card n * 2 + 2)) :=
  Computes.op₂ (· *ᵥ ·) (Computes.array (c := card n * 2 + 1) fun i =>
    Computes.sum (c := 1) (s := Finset.univ) (f := fun (p : Matrix m n R × (n → R)) j => p.1 i j * p.2 j) fun _ =>
      Computes.id.fst.entry.mul Computes.id.snd.get) hf hg

theorem Computes.vecMul {f : X → m → R} {g : X → Matrix m n R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x ᵥ* g x) (c + d + card n * (card m * 2 + 2)) :=
  Computes.op₂ (· ᵥ* ·) (Computes.array (c := card m * 2 + 1) fun i =>
    Computes.sum (c := 1) (s := Finset.univ) (f := fun (p : (m → R) × Matrix m n R) j => p.1 j * p.2 j i) fun _ =>
      Computes.id.fst.get.mul Computes.id.snd.entry) hf hg

theorem Computes.addMat {f g : X → Matrix m n R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x + g x) (c + d + card m * (card n * 2 + 1)) :=
  Computes.op₂ (· + ·) (Computes.matrix fun _ _ => Computes.id.fst.entry.add Computes.id.snd.entry) hf hg

theorem Computes.subMat {f g : X → Matrix m n R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x - g x) (c + d + card m * (card n * 2 + 1)) :=
  Computes.op₂ (· - ·) (Computes.matrix fun _ _ => Computes.id.fst.entry.sub Computes.id.snd.entry) hf hg

theorem Computes.negMat {f : X → Matrix m n R} (hf : Computes B f c) :
    Computes B (fun x => - f x) (c + card m * (card n * 3 + 1)) :=
  Program.call (g := fun A : Matrix m n R => pure (-A)) (Computes.matrix fun _ _ => Computes.id.entry.neg) hf

theorem Computes.mulMat {f : X → Matrix l m R} {g : X → Matrix m n R} (hf : Computes B f c) (hg : Computes B g d) :
    Computes B (fun x => f x * g x) (c + d + card l * (card n * (card m * 2 + 2) + 1)) :=
  Computes.op₂ (· * ·) (Computes.matrix (c := card m * 2 + 1) fun i k =>
    Computes.sum (c := 1) (s := Finset.univ) (f := fun (p : Matrix l m R × Matrix m n R) j => p.1 i j * p.2 j k) fun _ =>
      Computes.id.fst.entry.mul Computes.id.snd.entry) hf hg

theorem Computes.transpose {f : X → Matrix m n Y} (hf : Computes B f c) :
    Computes B (fun x => (f x)ᵀ) (c + card n * (card m * 1 + 1)) :=
  Program.call (g := fun A : Matrix m n Y => pure Aᵀ) (Computes.matrix fun _ _ => Computes.id.entry) hf

theorem Computes.submatrix {m' n' : Type} [Finite m'] [Finite n'] {f : X → Matrix m' n' Y} {r : m → m'} {s : n → n'}
    (hf : Computes B f c) : Computes B (fun x => (f x).submatrix r s) (c + card m * (card n * 1 + 1)) :=
  Program.call (g := fun A : Matrix m' n' Y => pure (A.submatrix r s)) (Computes.matrix fun _ _ => Computes.id.entry) hf

theorem Program.uniform : Program B (fun _ : X => unif R) 2 := Program.draw Arith.draw

theorem Program.uniformArray [Finite Y] [Nonempty Y] (h : Program B (fun _ : X => unif Y) c) :
    Program B (fun _ : X => unif (n → Y)) (card n * (c + 1)) :=
  (Program.pi (f := fun _ _ => unif Y) fun _ => h).congr fun _ => unif_fun n Y

theorem Program.uniformMat : Program B (fun _ : X => unif (Matrix m n R)) (card m * (card n * 3 + 1)) :=
  Program.uniform.uniformArray.uniformArray

omit [Arith B R] in
/-- An inverse can be read from a table. -/
theorem inverse_table : Inverts B R (Nat.card R + 2) := by
  have := Fintype.ofFinite R
  exact (Computes.table _).le (by simp)

omit [Ring R] [Finite R] [Arith B R] in
theorem draw_columns {χ : Law (m → R)} (h : Draws B χ c) :
    Draws B (columns n χ) (card n * (c + card m + 1) + card m) :=
  (Program.map (g := fun _ E => (Matrix.of E)ᵀ) (Program.pi (f := fun _ (_ : n) => χ) fun _ => h)
    Computes.id.snd.of.transpose).le (le_of_eq (by ring))

end arith

end
end Toolkit
