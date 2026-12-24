import RankBarrier.Tools.RankRatio
import Shared.Algebra.MvPolynomial.Homogeneous

/-!
# Building circuits

`Derives F s S S'` says that `s` gates compute all the values in `S'` from those in `S`. Every value carries a *grade*, which
is its degree or the set of positions that it involves. A sum keeps the grade, and a product joins two grades. The grades
make the resulting circuit homogeneous, set-multilinear or syntactically multilinear.
-/

namespace RankBarrier

open Complexity

/-- `Joins t t' t''` says that values of grades `t` and `t'` may be multiplied, and that the product has grade `t''`. -/
class Grades (T : Type) where
  Joins : T → T → T → Prop

/-- Degrees add. -/
instance : Grades ℕ := ⟨fun e e' e'' => e + e' = e''⟩

/-- Sets of positions must be disjoint. -/
instance {α : Type} [DecidableEq α] : Grades (Finset α) := ⟨fun S S' S'' => Disjoint S S' ∧ S ∪ S' = S''⟩

variable {F A T ι : Type} [Field F] [Ring A] [Algebra F A] [Grades T]

variable (F) in
/-- The graded values that one gate computes from those in `S`. -/
inductive OneGate (S : Set (T × A)) : T × A → Prop
  | zero (t : T) : OneGate S (t, 0)
  | add {t : T} {f g : A} : (t, f) ∈ S → (t, g) ∈ S → OneGate S (t, f + g)
  | smul {t : T} {f : A} (c : F) : (t, f) ∈ S → OneGate S (t, c • f)
  | mul {t t' t'' : T} {f g : A} : (t, f) ∈ S → (t', g) ∈ S → Grades.Joins t t' t'' → OneGate S (t'', f * g)

variable (F) in
/-- At most `s` gates compute all the graded values in `S'` from those in `S`. -/
inductive Derives : ℕ → Set (T × A) → Set (T × A) → Prop
  | done {s : ℕ} {S S' : Set (T × A)} : S' ⊆ S → Derives s S S'
  | gate {s : ℕ} {S S' : Set (T × A)} {x : T × A} : OneGate F S x → Derives s (insert x S) S' → Derives (s + 1) S S'

variable {S S' S'' : Set (T × A)} {s s' : ℕ} {t t' t'' : T} {f g : A}

theorem OneGate.mono {x : T × A} (h : OneGate F S x) (sub : S ⊆ S') : OneGate F S' x := by
  cases h with
  | zero t => exact .zero t
  | add hf hg => exact .add (sub hf) (sub hg)
  | smul c hf => exact .smul c (sub hf)
  | mul hf hg joins => exact .mul (sub hf) (sub hg) joins

theorem OneGate.derives {x : T × A} (h : OneGate F S x) : Derives F 1 S {x} := .gate h (.done (by simp))

namespace Derives

/-! ## Putting circuits together -/

theorem mono (h : Derives F s S S') (le : s ≤ s') : Derives F s' S S' := by
  induction h generalizing s' with
  | done sub => exact done sub
  | gate hx _ ih =>
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s' ≠ 0)
    exact gate hx (ih (by omega))

/-- More inputs do no harm. -/
theorem inputs (h : Derives F s S S'') (sub : S ⊆ S') : Derives F s S' S'' := by
  induction h generalizing S' with
  | done h => exact done (h.trans sub)
  | gate hx _ ih => exact gate (hx.mono sub) (ih (Set.insert_subset_insert sub))

/-- Outputs can be dropped. -/
theorem outputs (h : Derives F s S S') (sub : S'' ⊆ S') : Derives F s S S'' := by
  induction h with
  | done h => exact done (sub.trans h)
  | gate hx _ ih => exact gate hx (ih sub)

/-- A second circuit may use the inputs and the outputs of a first one, as often as it likes. -/
theorem andThen (h : Derives F s S S') (h' : Derives F s' (S ∪ S') S'') : Derives F (s + s') S S'' := by
  induction h with
  | done sub => exact (h'.inputs (Set.union_subset subset_rfl sub)).mono (by omega)
  | gate hx _ ih => exact (gate hx (ih (h'.inputs (Set.union_subset_union_left _ (Set.subset_insert _ _))))).mono (by omega)

theorem trans (h : Derives F s S S') (h' : Derives F s' S' S'') : Derives F (s + s') S S'' :=
  h.andThen (h'.inputs Set.subset_union_right)

/-- The inputs remain available. -/
theorem keep (h : Derives F s S S') : Derives F s S (S ∪ S') := by
  induction h with
  | done sub => exact done (Set.union_subset subset_rfl sub)
  | gate hx _ ih => exact gate hx (ih.outputs (Set.union_subset_union_left _ (Set.subset_insert _ _)))

theorem union (h : Derives F s S S') (h' : Derives F s' S S'') : Derives F (s + s') S (S' ∪ S'') :=
  h.andThen ((h'.inputs Set.subset_union_left).keep.outputs (Set.union_subset_union_left _ Set.subset_union_right))

theorem image {I : Finset ι} {x : ι → T × A} (h : ∀ i ∈ I, Derives F s S {x i}) : Derives F (I.card * s) S (x '' I) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact done (by simp)
  | insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.coe_insert, Set.image_insert_eq, ← Set.union_singleton]
    exact (ih fun j hj => h j (by simp [hj])).union (h i (by simp))

theorem range [Fintype ι] {x : ι → T × A} (h : ∀ i, Derives F s S {x i}) :
    Derives F (Fintype.card ι * s) S (Set.range x) :=
  (image (I := .univ) fun i _ => h i).outputs (by simp)

/-! ## Single values -/

theorem of_mem {x : T × A} (h : x ∈ S) : Derives F 0 S {x} := done (by simpa using h)

theorem zero (t : T) : Derives F 1 S {(t, 0)} := (OneGate.zero t).derives

theorem add (hf : Derives F s S {(t, f)}) (hg : Derives F s' S {(t, g)}) : Derives F (s + s' + 1) S {(t, f + g)} :=
  (hf.union hg).trans (OneGate.add (.inl rfl) (.inr rfl)).derives

theorem smul (hf : Derives F s S {(t, f)}) (c : F) : Derives F (s + 1) S {(t, c • f)} :=
  hf.trans (OneGate.smul c (Set.mem_singleton _)).derives

theorem mul (hf : Derives F s S {(t, f)}) (hg : Derives F s' S {(t', g)}) (joins : Grades.Joins t t' t'') :
    Derives F (s + s' + 1) S {(t'', f * g)} :=
  (hf.union hg).trans (OneGate.mul (.inl rfl) (.inr rfl) joins).derives

theorem sum {I : Finset ι} {f : ι → A} (h : ∀ i ∈ I, Derives F s S {(t, f i)}) :
    Derives F (I.card * (s + 1) + 1) S {(t, ∑ i ∈ I, f i)} := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero t
  | insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    exact ((h i (by simp)).add (ih fun j hj => h j (by simp [hj]))).mono (le_of_eq (by ring))

/-- A linear combination. -/
theorem span [Fintype ι] {g : ι → A} (h : ∀ i, Derives F s S {(t, g i)}) (hf : f ∈ Submodule.span F (Set.range g)) :
    Derives F (Fintype.card ι * (s + 2) + 1) S {(t, f)} := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hf
  exact sum fun i _ => (h i).smul (c i)

/-- A sum of at most `k` elements of `X`. -/
theorem sums {X : Set A} {k : ℝ} (hk : 1 ≤ k) (h : ∀ x ∈ X, Derives F s S {(t, x)}) (hf : f ∈ sums k X) :
    ∃ s' : ℕ, s' ≤ k * (s + 2) ∧ Derives F s' S {(t, f)} := by
  obtain ⟨j, hj, derives⟩ := sums_induction (P := fun j f => Derives F (j * (s + 1) + 1) S {(t, f)})
    (zero_le_one.trans hk) (by simpa using zero t) (fun j f x hx ih => ((h x hx).add ih).mono (le_of_eq (by ring))) hf
  refine ⟨_, ?_, derives⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_right hj (by positivity : (0 : ℝ) ≤ s + 1)]

/-! ## The circuit -/

/-- If the grades describe a grading `V` of the algebra, every computed value lies in the space of its grade. -/
theorem mem_grade (h : Derives F s S S') (V : T → Submodule F A) (inputs : ∀ x ∈ S, x.2 ∈ V x.1)
    (mul : ∀ t t' t'', Grades.Joins t t' t'' → ∀ f ∈ V t, ∀ g ∈ V t', f * g ∈ V t'') : ∀ x ∈ S', x.2 ∈ V x.1 := by
  induction h with
  | done sub => exact fun x hx => inputs x (sub hx)
  | gate hx _ ih =>
    refine ih (Set.forall_mem_insert.2 ⟨?_, inputs⟩)
    cases hx with
    | zero t => exact zero_mem _
    | add hf hg => exact add_mem (inputs _ hf) (inputs _ hg)
    | smul c hf => exact Submodule.smul_mem _ c (inputs _ hf)
    | mul hf hg joins => exact mul _ _ _ joins _ (inputs _ hf) _ (inputs _ hg)

/-- The gates, in order. -/
private theorem exists_sequence (h : Derives F s S S') :
    ∃ size ≤ s, ∃ v : Fin size → T × A, (∀ j, OneGate F (S ∪ v '' Set.Iio j) (v j)) ∧ S' ⊆ S ∪ Set.range v ∧
      ∀ j, Derives F s S {v j} := by
  induction h with
  | done sub => exact ⟨0, Nat.zero_le _, Fin.elim0, fun j => j.elim0, sub.trans Set.subset_union_left, fun j => j.elim0⟩
  | @gate s S S' x hx _ ih =>
    obtain ⟨size, le, v, gates, out, each⟩ := ih
    refine ⟨size + 1, by omega, Fin.cons x v, Fin.cases (hx.mono Set.subset_union_left) fun j => (gates j).mono ?_,
      out.trans ?_, Fin.cases (hx.derives.mono (by omega)) fun j => gate hx (each j)⟩
    · rintro y ((rfl | hy) | ⟨i, rfl⟩)
      exacts [.inr ⟨0, rfl⟩, .inl hy, .inr ⟨i.succ, rfl⟩]
    · rintro y ((rfl | hy) | ⟨i, hi, rfl⟩)
      exacts [.inr ⟨0, j.succ_pos, rfl⟩, .inl hy, .inr ⟨i.succ, Fin.succ_lt_succ_iff.2 hi, rfl⟩]

end Derives

/-- The operand has the grade `t`, given the grades of the variables and of the gates. A constant fits every grade. -/
def OperandHasGrade {size : ℕ} (ofVar : ι → T) (ofGate : Fin size → T) (j : Fin size) (t : T) : ι ⊕ F ⊕ Fin j → Prop
  | .inl i => ofVar i = t
  | .inr (.inl _) => True
  | .inr (.inr k) => ofGate ⟨k, k.2.trans j.2⟩ = t

/-- A gate of grade `t` is a sum or a scalar multiple within that grade, or else it joins the grades of its operands. -/
def RespectsGrades {j : ℕ} (has : T → ι ⊕ F ⊕ Fin j → Prop) (t : T) (op : ArithOp) (l r : ι ⊕ F ⊕ Fin j) : Prop :=
  (op = .add ∨ ∃ c, l = .inr (.inl c)) ∧ has t l ∧ has t r ∨ ∃ t₁ t₂, Grades.Joins t₁ t₂ t ∧ has t₁ l ∧ has t₂ r

/-- **A derivation from variables and constants is a circuit,** whose gates respect the grades. -/
theorem Derives.exists_circuit (h : Derives F s S {(t, f)}) (x : ι → A) (ofVar : ι → T)
    (leaves : ∀ y ∈ S, (∃ i, y = (ofVar i, x i)) ∨ ∃ c, y.2 = algebraMap F A c) :
    ∃ (C : ArithCircuit F ι Unit) (ofGate : Fin C.size → T), C.size ≤ s ∧ C.eval x () = f ∧
      (∀ j, Derives F s S {(ofGate j, C.value x j)}) ∧
      ∀ j, RespectsGrades (OperandHasGrade ofVar ofGate j) (ofGate j) (C.op j) (C.left j) (C.right j) := by
  obtain ⟨size, le, v, gates, out, each⟩ := h.exists_sequence
  let read (j : Fin size) : ι ⊕ F ⊕ Fin j → A := Sum.elim x (Sum.elim (algebraMap F A) fun k => (v ⟨k, k.2.trans j.2⟩).2)
  have operand (j : Fin size) : ∀ y ∈ S ∪ v '' Set.Iio j,
      ∃ o, read j o = y.2 ∧ OperandHasGrade ofVar (fun k => (v k).1) j y.1 o := by
    rintro y (hy | ⟨k, hk, rfl⟩)
    · obtain ⟨i, rfl⟩ | ⟨c, hc⟩ := leaves y hy
      exacts [⟨.inl i, rfl, rfl⟩, ⟨.inr (.inl c), hc.symm, trivial⟩]
    · exact ⟨.inr (.inr ⟨k, hk⟩), rfl, rfl⟩
  choose wire reads has using operand
  have gate (j : Fin size) : ∃ (op : ArithOp) (l r : ι ⊕ F ⊕ Fin j), op.eval (read j l) (read j r) = (v j).2 ∧
      RespectsGrades (OperandHasGrade ofVar (fun k => (v k).1) j) (v j).1 op l r := by
    have one := gates j
    generalize v j = y at one ⊢
    cases one with
    | zero t =>
      exact ⟨.add, .inr (.inl 0), .inr (.inl 0), by simp [read, ArithOp.eval], .inl ⟨.inl rfl, trivial, trivial⟩⟩
    | add hf hg =>
      exact ⟨.add, wire j _ hf, wire j _ hg, by rw [reads, reads]; rfl, .inl ⟨.inl rfl, has j _ hf, has j _ hg⟩⟩
    | smul c hf =>
      exact ⟨.mul, .inr (.inl c), wire j _ hf, by rw [reads]; exact (Algebra.smul_def _ _).symm,
        .inl ⟨.inr ⟨c, rfl⟩, trivial, has j _ hf⟩⟩
    | mul hf hg joins =>
      exact ⟨.mul, wire j _ hf, wire j _ hg, by rw [reads, reads]; rfl, .inr ⟨_, _, joins, has j _ hf, has j _ hg⟩⟩
  choose op l r computes respects using gate
  obtain ⟨o, ho⟩ : ∃ o : ι ⊕ F ⊕ Fin size, Sum.elim x (Sum.elim (algebraMap F A) fun k => (v k).2) o = f := by
    obtain hy | ⟨k, hk⟩ := out rfl
    · obtain ⟨i, hi⟩ | ⟨c, hc⟩ := leaves _ hy
      exacts [⟨.inl i, congrArg Prod.snd hi.symm⟩, ⟨.inr (.inl c), hc.symm⟩]
    · exact ⟨.inr (.inr k), congrArg Prod.snd hk⟩
  let C : ArithCircuit F ι Unit := ⟨size, op, l, r, fun _ => o⟩
  have value (j : ℕ) : ∀ hj : j < size, C.value x ⟨j, hj⟩ = (v ⟨j, hj⟩).2 := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [ArithCircuit.value, ← computes]
      simp only [fun k : Fin j => ih k k.2 (k.2.trans hj)]
      rfl
  have value : C.value x = fun j : Fin size => (v j).2 := funext fun j => value j j.2
  exact ⟨C, fun j => (v j).1, le, by rwa [ArithCircuit.eval, value], by rw [value]; exact each, respects⟩

/-! ## Homogeneous circuits -/

open MvPolynomial

variable {σ : Type} {p : MvPolynomial σ F} {size size' : ℝ}

/-- A linear form takes two gates for each variable. -/
theorem Derives.linear [Fintype σ] (h : IsHomogeneous p 1) :
    Derives F (Fintype.card σ * 2 + 1) (Set.range fun i => (1, X i)) {((1 : ℕ), p)} :=
  .span (s := 0) (g := X) (fun i => .of_mem ⟨i, rfl⟩) (homogeneousSubmodule_one_eq_span_X.le h)

/-- A derivation from the variables, graded by degree, is a homogeneous circuit. -/
theorem Derives.hasHomogeneousCircuit {d : ℕ} (h : Derives F s (Set.range fun i => (1, X i)) {(d, p)}) (le : s ≤ size) :
    HasHomogeneousCircuit size p := by
  obtain ⟨C, degree, small, output, gates, -⟩ := h.exists_circuit X (fun _ => 1) fun _ ⟨i, e⟩ => .inl ⟨i, e.symm⟩
  refine ⟨C, (Nat.cast_le.2 small).trans le, output, fun j => ⟨degree j, ?_⟩⟩
  exact (gates j).mem_grade (homogeneousSubmodule σ F) (Set.forall_mem_range.2 fun i => isHomogeneous_X F i)
    (fun _ _ _ (e : _ = _) _ hf _ hg => e ▸ IsHomogeneous.mul hf hg) _ rfl

theorem HasHomogeneousCircuit.mono (h : HasHomogeneousCircuit size p) (le : size ≤ size') :
    HasHomogeneousCircuit size' p :=
  h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem HasHomogeneousCircuit.hasCircuit (h : HasHomogeneousCircuit size p) : HasCircuit size p :=
  h.imp fun _ h => ⟨h.1, h.2.1⟩

theorem HasCircuit.mono (h : HasCircuit size p) (le : size ≤ size') : HasCircuit size' p :=
  h.imp fun _ h => ⟨h.1.trans le, h.2⟩

end RankBarrier
