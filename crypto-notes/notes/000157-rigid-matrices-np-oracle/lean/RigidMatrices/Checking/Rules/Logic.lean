import RigidMatrices.Checking.Rules.Tuples

/-! # Arithmetic, comparisons, connectives and case distinctions -/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ : Type} [Context Γ] {m : Slack} {T a b : Γ → ℕ} {D : Γ → Type} [∀ γ, Data (D γ)] {f g : ∀ γ, D γ}
  {P Q : Γ → Prop}

namespace Reads

/-- An arithmetic operation on two numbers. -/
theorem operation (op : ℕ → ℕ → ℕ) (hop : ∀ {F G}, Expression F → Expression G → Expression fun s => op (F s) (G s))
    (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => op (a γ) (b γ) := wordwise op hop ha hb fun _ _ => rfl

@[checkable] protected theorem logOrder : Reads m T fun γ : Γ => logOrder γ :=
  (Computes.of_expression (t := fun γ => logOrder γ) .logOrder).reads

@[checkable] theorem add (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => a γ + b γ :=
  operation (· + ·) Expression.add ha hb

@[checkable] theorem sub (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => a γ - b γ :=
  operation (· - ·) Expression.sub ha hb

@[checkable] theorem mul (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => a γ * b γ :=
  operation (· * ·) Expression.mul ha hb

@[checkable] theorem div (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => a γ / b γ :=
  operation (· / ·) Expression.div ha hb

@[checkable] theorem mod (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => a γ % b γ :=
  operation (· % ·) Expression.mod ha hb

@[checkable] theorem sqrt (ha : Reads m T a) : Reads m T fun γ => (a γ).sqrt :=
  operation (fun a _ => a.sqrt) (fun h _ => h.sqrt) ha ha

@[checkable] protected theorem pair (ha : Reads m T a) (hb : Reads m T b) : Reads m T fun γ => pair (a γ) (b γ) :=
  operation pair Expression.pair ha hb

@[checkable] protected theorem left (ha : Reads m T a) : Reads m T fun γ => left (a γ) :=
  operation (fun a _ => left a) (fun h _ => h.left) ha ha

@[checkable] protected theorem right (ha : Reads m T a) : Reads m T fun γ => right (a γ) :=
  operation (fun a _ => right a) (fun h _ => h.right) ha ha

@[checkable] theorem fin_val {i : ∀ γ, Fin (b γ)} (hi : Reads m T i) : Reads m T fun γ => (i γ).val :=
  hi.of_read fun _ => rfl

theorem of_val {i : ∀ γ, Fin (b γ)} (hi : Reads m T fun γ => (i γ).val) : Reads m T i := hi.of_read fun _ => rfl

@[checkable] theorem fin_mk {lt : ∀ γ, a γ < b γ} (ha : Reads m T a) : Reads m T fun γ => Fin.mk (a γ) (lt γ) :=
  of_val ha

@[checkable] theorem table_get {t : Γ → Table} (ht : Reads m T t) (ha : Reads m T a) :
    Reads m T fun γ => (t γ).get (a γ) :=
  ht.read ha

end Reads

namespace Checks

theorem const {p : Prop} : Checks m T fun _ : Γ => p := by
  classical exact of_expression (.const (if p then 0 else 1)) (by simp)

@[checkable] theorem le (ha : Reads m T a) (hb : Reads m T b) : Checks m T fun γ => a γ ≤ b γ :=
  ((ha.sub hb).computes.check (R := fun x => x.2 = 0) (.of_expression (Expression.const 0).input.right fun x _ _ => by
    simp only [read_prod x, right_pair, read_nat])).congr fun _ => Nat.sub_eq_zero_iff_le.symm

@[checkable] theorem lt (ha : Reads m T a) (hb : Reads m T b) : Checks m T fun γ => a γ < b γ :=
  le (ha.add (.const (a := 1))) hb

@[checkable] protected theorem and (hP : Checks m T P) (hQ : Checks m T Q) : Checks m T fun γ => P γ ∧ Q γ :=
  (hP.andThen (Q := fun γ _ => Q γ) (hQ.comp (fun x : Subtype P => x.1) (Reads.id (Γ := Subtype P)).val)).congr
    fun _ => exists_prop.symm

attribute [checkable] Checks.or andThen

@[checkable] theorem given {Q : ∀ γ, P γ → Prop} (yes : Checks m T P) (no : Checks m T fun γ => ¬ P γ)
    (hQ : Checks m (fun x : Subtype P => T x.1) fun x => Q x.1 x.2) : Checks m T fun γ => ∀ h : P γ, Q γ h :=
  (no.or (yes.andThen hQ)).congr fun γ => by by_cases h : P γ <;> simp [h]

@[checkable] protected theorem imp (no : Checks m T fun γ => ¬ P γ) (hQ : Checks m T Q) :
    Checks m T fun γ => P γ → Q γ :=
  (no.or hQ).congr fun _ => imp_iff_not_or

@[checkable] theorem eq [∀ γ, Word (D γ)] (hf : Reads m T f) (hg : Reads m T g) : Checks m T fun γ => f γ = g γ :=
  have hf := hf.read (.const (a := 0))
  have hg := hg.read (.const (a := 0))
  ((le hf hg).and (le hg hf)).congr fun _ => Word.key_injective.eq_iff.symm.trans le_antisymm_iff

@[checkable] theorem ne [∀ γ, Word (D γ)] (hf : Reads m T f) (hg : Reads m T g) : Checks m T fun γ => ¬ f γ = g γ :=
  have hf := hf.read (.const (a := 0))
  have hg := hg.read (.const (a := 0))
  ((lt hf hg).or (lt hg hf)).congr fun _ => Word.key_injective.eq_iff.symm.not.trans Nat.ne_iff_lt_or_gt

/-- A distinction between finitely many cases. -/
theorem cases {κ : Type} [Data κ] [Word κ] [Finite κ] (P : κ → Γ → Prop) (t : Γ → κ) (ht : Reads m T t)
    (h : ∀ k, Checks m T fun γ => P k γ) : Checks m T fun γ => P (t γ) γ := by
  classical
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Checks m T fun γ => ∃ k ∈ s, t γ = k ∧ P k γ from (this .univ).congr (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (const (p := False)).congr (by simp)
  | insert k s _ ih =>
    refine (((eq ht (.const (a := k))).and (h k)).or ih).congr fun _ => ?_
    simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]

end Checks

namespace Reads

/-- A value that is found in one of finitely many ways. -/
theorem cases {κ : Type} [Data κ] [Word κ] [Finite κ] (f : κ → ∀ γ, D γ) (t : Γ → κ) (ht : Reads m T t)
    (h : ∀ k, Reads m T fun γ => f k γ) : Reads m T fun γ => f (t γ) γ := by
  classical
  refine ⟨?_, .cases (fun k (x : (Γ × ℕ) × ℕ) => Data.read (f k x.1.1) x.1.2 = x.2) _
    (ht.comp _ (Reads.id (Γ := (Γ × ℕ) × ℕ)).fst.fst) fun k => (h k).graph⟩
  have := Fintype.ofFinite κ
  choose b tame le using fun k => (h k).short
  refine ⟨fun ν B => ∑ k, b k ν B, ?_, fun γ B fits => (le _ γ B fits).mono
    (Finset.single_le_sum (f := fun k => b k (logOrder γ) B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact .const 0
  | insert k s new ih => simpa only [Finset.sum_insert new] using (tame k).add ih

@[checkable] protected theorem dite {decide : ∀ γ, Decidable (P γ)} {f : ∀ γ, P γ → D γ} {g : ∀ γ, ¬ P γ → D γ}
    (yes : Checks m T P) (no : Checks m T fun γ => ¬ P γ) (hf : Reads m (fun x : Subtype P => T x.1) fun x => f x.1 x.2)
    (hg : Reads m (fun x : {γ // ¬ P γ} => T x.1) fun x => g x.1 x.2) :
    Reads m T fun γ => @dite _ (P γ) (decide γ) (f γ) (g γ) := by
  constructor
  · obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro hf.short hg.short
    refine ⟨_, ha.add hb, fun γ B fits => ?_⟩
    by_cases h : P γ
    · simp only [dite_eq_left h]; exact (le ⟨γ, h⟩ B fits).mono (Nat.le_add_right _ _)
    · simp only [dite_eq_right h]; exact (le' ⟨γ, h⟩ B fits).mono (Nat.le_add_left _ _)
  · refine Checks.congr (P := fun x : (Γ × ℕ) × ℕ => (∃ h : P x.1.1, Data.read (f x.1.1 h) x.1.2 = x.2) ∨
      ∃ h : ¬ P x.1.1, Data.read (g x.1.1 h) x.1.2 = x.2) ?_ fun x => by by_cases h : P x.1.1 <;> simp [h]
    have branch {P : Γ → Prop} {f : ∀ γ, P γ → D γ} (hP : Checks m T P)
        (hf : Reads m (fun x : Subtype P => T x.1) fun x => f x.1 x.2) :
        Checks m (fun x : (Γ × ℕ) × ℕ => T x.1.1) fun x => ∃ h : P x.1.1, Data.read (f x.1.1 h) x.1.2 = x.2 :=
      (hP.comp _ (Reads.id (Γ := (Γ × ℕ) × ℕ)).fst.fst).andThen (hf.graph.comp
        (fun x : {x : (Γ × ℕ) × ℕ // P x.1.1} => ((⟨x.1.1.1, x.2⟩, x.1.1.2), x.1.2))
        ((Reads.id (Γ := {x : (Γ × ℕ) × ℕ // P x.1.1})).of_read fun _ => rfl))
    exact (branch yes hf).or (branch no hg)

@[checkable] protected theorem ite {decide : ∀ γ, Decidable (P γ)} (yes : Checks m T P) (no : Checks m T fun γ => ¬ P γ)
    (hf : Reads m T f) (hg : Reads m T g) : Reads m T fun γ => @ite _ (P γ) (decide γ) (f γ) (g γ) :=
  .dite (f := fun γ _ => f γ) (g := fun γ _ => g γ) yes no (hf.comp _ (Reads.id (Γ := Subtype P)).val)
    (hg.comp _ (Reads.id (Γ := {γ // ¬ P γ})).val)

end Reads

/-! ## Formulas that are rewritten to the above -/

attribute [checkable] Classical.not_forall not_exists Classical.not_not not_and_or not_or Classical.not_imp
  iff_iff_implies_and_implies

namespace Rewrite

@[checkable] theorem decide' {p : Prop} {d : Decidable p} : @decide p d = @ite _ p d true false := by simp
@[checkable] theorem min' {a b : ℕ} : min a b = a - (a - b) := by omega

end Rewrite

attribute [checkable] Nat.not_le Nat.not_lt Fin.lt_def Fin.le_def Nat.succ_eq_add_one Prod.ext_iff
attribute [checkable] id Function.comp Function.const Function.uncurry Function.curry Prod.swap Prod.map
  Function.Injective Function.Surjective Function.Bijective
  Fin.cast Fin.castLE Fin.castLT Fin.castSucc Fin.castAdd Fin.natAdd Fin.succ Fin.last

end RigidMatrices
