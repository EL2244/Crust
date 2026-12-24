import DecodingToLWE.Preliminaries.Programs.Model

/-! # Building programs

One rule for each way of writing a function, with the cost that results: composition, pairs, arrays, tables and conditions. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
variable {B : Prims} {X Y Z W : Type} [Layout X] [Layout Y] [Layout Z] [Layout W] {c d e : ℕ}

attribute [simp] Law.bind_pure_comp

/-! ## Sizes -/

@[simp] theorem cells_atom (X : Type) : @cells X (.atom X) = 1 := rfl

@[simp] theorem cells_prod : cells (X × Y) = cells X + cells Y := rfl

@[simp] theorem cells_array (ι : Type) [Fintype ι] : cells (ι → X) = Fintype.card ι * cells X := by
  rw [← Nat.card_eq_fintype_card]; rfl

@[simp] theorem cells_matrix (m n : Type) [Fintype m] [Fintype n] :
    cells (Matrix m n X) = Fintype.card m * (Fintype.card n * cells X) := by
  rw [← cells_array n]; exact cells_array (X := n → X) m

/-! ## Composition and pairs -/

theorem Prog.congr {f g : X → Law Y} (h : Prog B f c) (e : ∀ x, g x = f x) : Prog B g c := funext e ▸ h

theorem Fn.congr {f g : X → Y} (h : Fn B f c) (e : ∀ x, g x = f x) : Fn B g c := funext e ▸ h

@[elab_without_expected_type] theorem Prog.call {g : Y → Law Z} {f : X → Y} (hg : Prog B g d) (hf : Fn B f c) :
    Prog B (fun x => g (f x)) (c + d) := (hf.comp hg).congr fun _ => by simp

theorem Fn.id : Fn B (fun x : X => x) 0 := Prog.id

theorem Fn.const {y : Y} : Fn B (fun _ : X => y) (cells Y) := Prog.draw _

theorem Fn.fst {f : X → Y × Z} (h : Fn B f c) : Fn B (fun x => (f x).1) c := Prog.fst.call h

theorem Fn.snd {f : X → Y × Z} (h : Fn B f c) : Fn B (fun x => (f x).2) c := Prog.snd.call h

theorem Fn.pair {f : X → Y} {g : X → Z} (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => (f x, g x)) (c + d) :=
  (Prog.pair hf hg).congr fun _ => by simp

@[elab_without_expected_type] theorem Prog.call₂ {h : Y × Z → Law W} {f : X → Y} {g : X → Z} (hh : Prog B h e)
    (hf : Fn B f c) (hg : Fn B g d) : Prog B (fun x => h (f x, g x)) (c + d + e) := hh.call (hf.pair hg)

/-- A later step may use both the input and the result of an earlier one. -/
theorem Prog.bind {f : X → Law Y} {g : X → Y → Law Z} (hf : Prog B f c)
    (hg : Prog B (fun p : X × Y => g p.1 p.2) d) : Prog B (fun x => f x >>= g x) (c + d) :=
  (((Prog.id.pair hf).comp hg).congr fun _ => by simp).le (by simp)

theorem Prog.map {f : X → Law Y} {g : X → Y → Z} (hf : Prog B f c)
    (hg : Fn B (fun p : X × Y => g p.1 p.2) d) : Prog B (fun x => g x <$> f x) (c + d) :=
  (hf.bind (g := fun x y => pure (g x y)) hg).congr fun _ => by simp

/-! ## Arrays and tables -/

section
variable {ι κ : Type}

theorem Prog.pi [Fintype ι] {f : X → ι → Law Y} (h : ∀ i, Prog B (fun x => f x i) c) :
    Prog B (fun x => pi (f x)) (Fintype.card ι * (c + 1)) :=
  (Prog.array (c := fun _ => c) h).le (by simp)

theorem Fn.array [Fintype ι] {f : X → ι → Y} (h : ∀ i, Fn B (fun x => f x i) c) :
    Fn B f (Fintype.card ι * (c + 1)) :=
  (Prog.pi (f := fun x i => pure (f x i)) h).congr fun _ => by simp

theorem Fn.get [Finite ι] {f : X → ι → Y} {i : ι} (h : Fn B f c) : Fn B (fun x => f x i) c := (Prog.get i).call h

theorem Fn.lookup [Finite ι] {f : X → ι → Y} {g : X → ι} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x (g x)) (c + d + (cells ι + 1 + Nat.card ι * (cells Y - 1))) := Prog.lookup.call (hf.pair hg)

/-- Any function on a small set is a look-up in a table of constants. -/
theorem Fn.table [Fintype ι] (t : ι → Y) : Fn B t (Fintype.card ι * cells Y + (cells ι + 1 + Nat.card ι * (cells Y - 1))) :=
  (Fn.lookup (f := fun _ => t) Fn.const Fn.id).le (by simp)

theorem Fn.sumElim [Fintype ι] [Fintype κ] {f : X → ι → Y} {g : X → κ → Y} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => Sum.elim (f x) (g x)) (c + d + (Fintype.card ι + Fintype.card κ)) :=
  Prog.call (g := fun p : (ι → Y) × (κ → Y) => pure (Sum.elim p.1 p.2))
    ((Fn.array (c := 0) fun i => by cases i; exacts [Fn.id.fst.get, Fn.id.snd.get]).le (by simp)) (hf.pair hg)

theorem Fn.reindex [Finite ι] [Fintype κ] {f : X → ι → Y} {r : κ → ι} (hf : Fn B f c) :
    Fn B (fun x => f x ∘ r) (c + Fintype.card κ) :=
  Prog.call (g := fun a : ι → Y => pure (a ∘ r)) ((Fn.array (c := 0) fun _ => Fn.id.get).le (by simp)) hf

/-- To branch on a value, run every branch and select one result. -/
theorem Prog.case [Fintype ι] {g : X → ι} {f : ι → X → Law Y} {c : ι → ℕ} (hg : Fn B g d)
    (hf : ∀ i, Prog B (f i) (c i)) : Prog B (fun x => f (g x) x)
    (∑ i, (c i + 1) + d + (cells ι + 1 + Nat.card ι * (cells Y - 1))) :=
  (((Prog.array hf).map (g := fun x a => a (g x)) (d := 0 + (0 + d) + (cells ι + 1 + Nat.card ι * (cells Y - 1)))
    (Fn.id.snd.lookup (Prog.call hg Fn.id.fst))).congr fun x =>
    ext_ex fun φ => by rw [ex_map, ex_pi_eval]).le (by omega)

end

/-! ## Conditions -/

/-- A condition that does not depend on the input is free. -/
theorem Prog.iteStatic {P : Prop} [Decidable P] {f g : X → Law Y} (hf : Prog B f c) (hg : Prog B g d) :
    Prog B (fun x => if P then f x else g x) (max c d) := by
  split; exacts [hf.le (le_max_left _ _), hg.le (le_max_right _ _)]

theorem Fn.iteStatic {P : Prop} [Decidable P] {f g : X → Y} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => if P then f x else g x) (max c d) := by
  split; exacts [hf.le (le_max_left _ _), hg.le (le_max_right _ _)]

theorem Prog.ite {P : X → Prop} [∀ x, Decidable (P x)] {f g : X → Law Y} (hP : Fn B (fun x => decide (P x)) e)
    (hf : Prog B f c) (hg : Prog B g d) : Prog B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * (cells Y - 1)) :=
  ((Prog.case (f := fun b => cond b f g) (c := fun b => cond b c d) hP fun b => by cases b; exacts [hg, hf]).congr
    fun x => by by_cases h : P x <;> simp [h]).le (by simp; omega)

theorem Fn.ite {P : X → Prop} [∀ x, Decidable (P x)] {f g : X → Y} (hP : Fn B (fun x => decide (P x)) e)
    (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * (cells Y - 1)) :=
  (Prog.ite hP hf hg).congr fun x => by by_cases h : P x <;> simp [h]

/-! ## The same with simpler costs, for results of one cell and of many -/

section
variable {P : X → Prop} [∀ x, Decidable (P x)] {A ι : Type}

theorem Prog.iteCell {f g : X → Law A} (hP : Fn B (fun x => decide (P x)) e) (hf : Prog B f c) (hg : Prog B g d) :
    Prog B (fun x => if P x then f x else g x) (e + c + d + 4) := (Prog.ite hP hf hg).le (by simp)

theorem Fn.iteCell {f g : X → A} (hP : Fn B (fun x => decide (P x)) e) (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => if P x then f x else g x) (e + c + d + 4) := (Fn.ite hP hf hg).le (by simp)

theorem Prog.iteWide {f g : X → Law Y} (hP : Fn B (fun x => decide (P x)) e) (hf : Prog B f c) (hg : Prog B g d) :
    Prog B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * cells Y) := (Prog.ite hP hf hg).le (by omega)

theorem Fn.iteWide {f g : X → Y} (hP : Fn B (fun x => decide (P x)) e) (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => if P x then f x else g x) (e + c + d + 4 + 2 * cells Y) := (Fn.ite hP hf hg).le (by omega)

theorem Fn.lookupCell [Finite ι] {f : X → ι → A} {g : X → ι} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x (g x)) (c + d + (cells ι + 1)) := (hf.lookup hg).le (by simp)

theorem Fn.lookupWide [Fintype ι] {f : X → ι → Y} {g : X → ι} (hf : Fn B f c) (hg : Fn B g d) :
    Fn B (fun x => f x (g x)) (c + d + (cells ι + 1 + Fintype.card ι * cells Y)) :=
  (hf.lookup hg).le (by rw [Nat.card_eq_fintype_card]; gcongr; omega)

theorem Fn.tableCell [Fintype ι] (t : ι → A) : Fn B t (Fintype.card ι + cells ι + 1) :=
  (Fn.table t).le (by simp)

/-- Selecting rows of a table, at positions that depend on the input. -/
theorem Fn.gather {κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] {f : X → ι → n → A} {g : X → κ → ι}
    (hf : Fn B f c) (hg : Fn B g d) : Fn B (fun x k => f x (g x k))
      (c + d + (Fintype.card n * (Fintype.card ι + 1) + Fintype.card κ * (Fintype.card n * (cells ι + 2) + 1))) := by
  have t : Fn B (fun (p : (ι → n → A) × (κ → ι)) j i => p.1 i j) (Fintype.card n * (Fintype.card ι * (0 + 1) + 1)) :=
    Fn.array fun _ => Fn.array fun _ => Fn.id.fst.get.get
  have u : Fn B (fun (p : (n → ι → A) × (κ → ι)) k j => p.1 j (p.2 k))
      (Fintype.card κ * (Fintype.card n * (0 + 0 + (cells ι + 1) + 1) + 1)) :=
    Fn.array fun _ => Fn.array fun _ => Fn.id.fst.get.lookupCell Fn.id.snd.get
  exact (Prog.call₂ (Prog.call₂ u t Fn.id.snd) hf hg).le (le_of_eq (by ring))

end

/-! ## Logic -/

theorem Fn.decideTrue {f : X → Bool} (h : Fn B f c) : Fn B (fun x => decide (f x = true)) c :=
  h.congr fun _ => by simp

theorem Fn.not {P : X → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (¬ P x)] (h : Fn B (fun x => decide (P x)) c) :
    Fn B (fun x => decide (¬ P x)) (c + 4) :=
  ((Prog.call (Fn.table Bool.not) h).le (by simp)).congr fun x => by by_cases h : P x <;> simp [h]

theorem Fn.and {P Q : X → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)] [∀ x, Decidable (P x ∧ Q x)]
    (h : Fn B (fun x => decide (P x)) c) (k : Fn B (fun x => decide (Q x)) d) :
    Fn B (fun x => decide (P x ∧ Q x)) (c + d + 5) :=
  Fn.congr ((h.ite k (Fn.const (y := false))).le (by simp)) fun x => by by_cases h : P x <;> simp [h]

theorem Fn.forall_mem {ι : Type} (s : Finset ι) {P : X → ι → Prop} (h : ∀ i, Fn B (fun x => decide (P x i)) c) :
    Fn B (fun x => decide (∀ i ∈ s, P x i)) (s.card * (c + 5) + 1) := by
  induction s using Finset.induction_on with
  | empty => exact Fn.congr ((Fn.const (y := true)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Fn.congr (((h a).and ih).le (by rw [Finset.card_insert_of_notMem ha]; nlinarith)) (by simp)

/-! ## More primitives -/

theorem Within.refl (B : Prims) : Within B B := ⟨id⟩

theorem Within.of_prims {B' : Prims} (h : ∀ X Y [Layout X] [Layout Y] f c, B X Y f c → B' X Y f c) : Within B B' := by
  refine ⟨fun p => ?_⟩
  induction p with
  | prim op => exact .prim (h _ _ _ _ op)
  | le _ le p => exact p.le le
  | comp _ _ p q => exact p.comp q
  | id => exact .id
  | draw μ => exact .draw μ
  | pair _ _ p q => exact p.pair q
  | fst => exact .fst
  | snd => exact .snd
  | array _ p => exact .array p
  | get i => exact .get i
  | lookup => exact .lookup

theorem Prog.lift {B' : Prims} [Within B B'] {f : X → Law Y} (h : Prog B f c) : Prog B' f c := Within.lift h

instance {B' : Prims} [Within B B'] {R : Type} [Ring R] [Finite R] [h : Arith B R] : Arith B' R :=
  ⟨h.add.lift, h.sub.lift, h.mul.lift, h.eq.lift⟩

end DecodingToLWE
