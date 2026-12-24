import Choiceless.Model.Objects
/-! What terms can express: the usual operations on finite sets, conditionals, and first-order conditions.

A term is described by the function that it denotes, which takes an input `𝔄` and an assignment `α` to variables of some
type `V`. Under a binder the variables are `Option V`, and the new one is `none`. -/
namespace Choiceless.Tests
open Finset HF
noncomputable section

/-- The programs in these tests have three nullary dynamic symbols. -/
inductive Register : ℕ → Type
  | halt : Register 0
  | output : Register 0
  | memory : Register 0

abbrev registers : Vocabulary := ⟨Register, fun _ => Empty⟩

instance : Finite registers.Symbols := by
  refine .of_surjective ![.inl ⟨0, .halt⟩, .inl ⟨0, .output⟩, .inl ⟨0, .memory⟩] ?_
  rintro (⟨_, _ | _ | _⟩ | ⟨_, ⟨⟩⟩)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

variable {τ : Vocabulary} {V W : Type} {j : ℕ}

/-- Some term denotes `f`, however the variables are numbered. -/
def Expressible (f : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem) : Prop :=
  ∀ (n : ℕ) (ρ : V → Fin n), ∃ t : Term τ registers n, ∀ 𝔄 S α, t.value 𝔄 S α = f 𝔄 fun v => α (ρ v)

def ExpressibleSet (s : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)) : Prop :=
  Expressible fun 𝔄 α => set (s 𝔄 α)

def ExpressibleProp (P : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Prop) : Prop := Expressible fun 𝔄 α => truth (P 𝔄 α)

/-- The set of all atoms. -/
def atoms (𝔄 : FinStructure τ) : Finset (HF 𝔄.Elem) := univ.image atom

/-- The objects `x` are atoms that stand in the relation `R`. -/
def Related (𝔄 : FinStructure τ) (R : τ.Relations j) (x : Fin j → HF 𝔄.Elem) : Prop := ∃ a, x = atom ∘ a ∧ 𝔄.rel R a

theorem related_atom {𝔄 : FinStructure τ} {R : τ.Relations j} {a : Fin j → 𝔄.Elem} :
    Related 𝔄 R (atom ∘ a) ↔ 𝔄.rel R a :=
  ⟨fun ⟨_, e, h⟩ => atom_injective.comp_left e ▸ h, fun h => ⟨a, rfl, h⟩⟩

theorem related_pair {𝔄 : FinStructure τ} {R : τ.Relations 2} {a b : 𝔄.Elem} :
    Related 𝔄 R ![atom a, atom b] ↔ 𝔄.rel R ![a, b] := by
  rw [← related_atom, ← FinVec.map_eq]; rfl

variable {f g : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem}
  {s t : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)}
  {P Q : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Prop}
  {body : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem → HF 𝔄.Elem}
  {φ : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem → Prop}

theorem Expressible.congr (h : Expressible f) (e : ∀ 𝔄 α, f 𝔄 α = g 𝔄 α) : Expressible g := funext₂ e ▸ h
theorem ExpressibleSet.congr (h : ExpressibleSet s) (e : ∀ 𝔄 α, s 𝔄 α = t 𝔄 α) : ExpressibleSet t := funext₂ e ▸ h
theorem ExpressibleProp.congr (h : ExpressibleProp P) (e : ∀ 𝔄 α, P 𝔄 α ↔ Q 𝔄 α) : ExpressibleProp Q :=
  Expressible.congr h fun 𝔄 α => by rw [e]

/-! ## The forms of terms -/

theorem Expressible.var (v : V) : Expressible fun (_ : FinStructure τ) α => α v :=
  fun _ ρ => ⟨.var (ρ v), fun _ _ _ => rfl⟩

theorem Expressible.rename (h : Expressible f) (σ : V → W) : Expressible fun 𝔄 α => f 𝔄 fun v => α (σ v) :=
  fun n ρ => h n fun v => ρ (σ v)

theorem Expressible.static (F : Static τ j) {x : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Fin j → HF 𝔄.Elem}
    (h : ∀ i, Expressible fun 𝔄 α => x 𝔄 α i) : Expressible fun 𝔄 α => F.apply 𝔄 (x 𝔄 α) := fun n ρ => by
  choose t ht using fun i => h i n ρ
  exact ⟨.static F t, fun 𝔄 S α => by simp only [Term.value, ht]⟩

theorem Expressible.binary (F : Static τ 2) (hf : Expressible f) (hg : Expressible g) :
    Expressible fun 𝔄 α => F.apply 𝔄 ![f 𝔄 α, g 𝔄 α] := .static F (Fin.forall_fin_two.2 ⟨hf, hg⟩)

theorem ExpressibleSet.elems (h : Expressible f) : ExpressibleSet fun 𝔄 α => (f 𝔄 α).elems :=
  (Expressible.static .union fun _ => .binary .pair h h).congr fun 𝔄 α => by simp [Static.apply]

theorem ExpressibleSet.comprehension [∀ 𝔄 α x, Decidable (φ 𝔄 α x)] (hs : ExpressibleSet s)
    (hb : Expressible fun 𝔄 α => body 𝔄 (fun v => α (some v)) (α none))
    (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleSet fun 𝔄 α => ((s 𝔄 α).filter (φ 𝔄 α)).image (body 𝔄 α) := fun n ρ => by
  obtain ⟨range, hr⟩ := hs n ρ
  obtain ⟨b, hb⟩ := hb (n + 1) fun v => v.elim 0 fun v => (ρ v).succ
  obtain ⟨guard, hg⟩ := hφ (n + 1) fun v => v.elim 0 fun v => (ρ v).succ
  exact ⟨.comprehension b range guard, fun 𝔄 S α => by simp [Term.value, hr, hb, hg]⟩

/-! ## Sets -/

theorem Expressible.set (h : ExpressibleSet s) : Expressible fun 𝔄 α => set (s 𝔄 α) := h

theorem Expressible.zero : Expressible fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => 0 :=
  .static .zero (x := fun _ _ => Fin.elim0) fun i => i.elim0

namespace ExpressibleSet

theorem atoms : ExpressibleSet fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => atoms 𝔄 :=
  Expressible.static .atoms (x := fun _ _ => Fin.elim0) fun i => i.elim0

theorem pair (hf : Expressible f) (hg : Expressible g) : ExpressibleSet fun 𝔄 α => {f 𝔄 α, g 𝔄 α} :=
  Expressible.binary .pair hf hg

theorem filter {_ : ∀ 𝔄 α x, Decidable (φ 𝔄 α x)} (hs : ExpressibleSet s)
    (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleSet fun 𝔄 α => (s 𝔄 α).filter (φ 𝔄 α) :=
  (hs.comprehension (body := fun _ _ x => x) (.var none) hφ).congr fun _ _ => image_id

theorem image (hs : ExpressibleSet s) (hb : Expressible fun 𝔄 α => body 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleSet fun 𝔄 α => (s 𝔄 α).image (body 𝔄 α) :=
  (hs.comprehension (φ := fun _ _ x => x = x) hb (Expressible.binary .eq (.var none) (.var none))).congr (by simp)

theorem biUnion {t : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem → Finset (HF 𝔄.Elem)} (hs : ExpressibleSet s)
    (ht : ExpressibleSet fun 𝔄 α => t 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleSet fun 𝔄 α => (s 𝔄 α).biUnion (t 𝔄 α) :=
  (Expressible.static .union fun _ => hs.image (body := fun 𝔄 α x => .set (t 𝔄 α x)) ht).congr fun 𝔄 α =>
    congrArg HF.set (by ext; simp)

theorem insert (hf : Expressible f) (hs : ExpressibleSet s) : ExpressibleSet fun 𝔄 α => insert (f 𝔄 α) (s 𝔄 α) :=
  (Expressible.static .union fun _ => pair (pair hf hf) hs).congr fun 𝔄 α => congrArg HF.set (by ext; simp)

end ExpressibleSet

/-! ## Conditions -/

namespace ExpressibleProp

theorem eq (hf : Expressible f) (hg : Expressible g) : ExpressibleProp fun 𝔄 α => f 𝔄 α = g 𝔄 α :=
  Expressible.binary .eq hf hg

theorem mem (hf : Expressible f) (hs : ExpressibleSet s) : ExpressibleProp fun 𝔄 α => f 𝔄 α ∈ s 𝔄 α :=
  (Expressible.binary .mem hf hs).congr fun 𝔄 α => by simp [Static.apply]

theorem related {R : τ.Relations j} {x : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Fin j → HF 𝔄.Elem}
    (h : ∀ i, Expressible fun 𝔄 α => x 𝔄 α i) : ExpressibleProp fun 𝔄 α => Related 𝔄 R (x 𝔄 α) :=
  Expressible.static (.rel R) h

theorem related₂ {R : τ.Relations 2} (hf : Expressible f) (hg : Expressible g) :
    ExpressibleProp fun 𝔄 α => Related 𝔄 R ![f 𝔄 α, g 𝔄 α] :=
  Expressible.binary (.rel R) hf hg

theorem not (h : ExpressibleProp P) : ExpressibleProp fun 𝔄 α => ¬P 𝔄 α :=
  (Expressible.static .not fun _ => h).congr fun 𝔄 α => by simp [Static.apply]

theorem and (hP : ExpressibleProp P) (hQ : ExpressibleProp Q) : ExpressibleProp fun 𝔄 α => P 𝔄 α ∧ Q 𝔄 α :=
  (Expressible.binary .and hP hQ).congr fun 𝔄 α => by simp [Static.apply]

theorem imp (hP : ExpressibleProp P) (hQ : ExpressibleProp Q) : ExpressibleProp fun 𝔄 α => P 𝔄 α → Q 𝔄 α :=
  (hP.and hQ.not).not.congr (by simp)

theorem or (hP : ExpressibleProp P) (hQ : ExpressibleProp Q) : ExpressibleProp fun 𝔄 α => P 𝔄 α ∨ Q 𝔄 α :=
  (hP.not.imp hQ).congr fun _ _ => or_iff_not_imp_left.symm

theorem iff (hP : ExpressibleProp P) (hQ : ExpressibleProp Q) : ExpressibleProp fun 𝔄 α => P 𝔄 α ↔ Q 𝔄 α :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ => iff_def.symm

theorem const (P : Prop) : ExpressibleProp fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => P := by
  by_cases h : P
  · exact (eq .zero .zero).congr (by simp [h])
  · exact (eq .zero .zero).not.congr (by simp [h])

theorem forall_mem (hs : ExpressibleSet s) (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleProp fun 𝔄 α => ∀ x ∈ s 𝔄 α, φ 𝔄 α x := by
  classical
  have witnesses : ExpressibleSet fun 𝔄 α => (s 𝔄 α).filter (φ 𝔄 α) := hs.filter hφ
  exact (eq witnesses hs).congr fun _ _ => set_inj.trans filter_eq_self

theorem exists_mem (hs : ExpressibleSet s) (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleProp fun 𝔄 α => ∃ x ∈ s 𝔄 α, φ 𝔄 α x :=
  (forall_mem (φ := fun 𝔄 α x => ¬φ 𝔄 α x) hs hφ.not).not.congr (by simp)

/-- A quantifier over a fixed finite type is written out. -/
theorem exists_finite {ι : Type} [Finite ι] {P : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ι → Prop}
    (h : ∀ i, ExpressibleProp fun 𝔄 α => P 𝔄 α i) : ExpressibleProp fun 𝔄 α => ∃ i, P 𝔄 α i := by
  have some (l : List ι) : ExpressibleProp fun 𝔄 α => ∃ i ∈ l, P 𝔄 α i := by
    induction l with
    | nil => exact (const False).congr (by simp)
    | cons i l ih => exact ((h i).or ih).congr (by simp)
  have := Fintype.ofFinite ι
  exact (some univ.toList).congr (by simp)

theorem forall_finite {ι : Type} [Finite ι] {P : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ι → Prop}
    (h : ∀ i, ExpressibleProp fun 𝔄 α => P 𝔄 α i) : ExpressibleProp fun 𝔄 α => ∀ i, P 𝔄 α i :=
  (exists_finite fun i => (h i).not).not.congr (by simp)

/-- A quantifier over tuples of a fixed length is a block of quantifiers. -/
theorem exists_tuple {r : ℕ} {φ : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → (Fin r → HF 𝔄.Elem) → Prop}
    (hs : ExpressibleSet s)
    (hφ : ExpressibleProp (V := V ⊕ Fin r) fun 𝔄 α => φ 𝔄 (fun v => α (.inl v)) fun i => α (.inr i)) :
    ExpressibleProp fun 𝔄 α => ∃ x, (∀ i, x i ∈ s 𝔄 α) ∧ φ 𝔄 α x := by
  induction r generalizing V with
  | zero =>
    refine congr (Expressible.rename hφ (Sum.elim id Fin.elim0)) fun 𝔄 α => ?_
    exact ⟨fun h => ⟨_, fun i => i.elim0, h⟩, fun ⟨x, _, h⟩ => (congrArg (φ 𝔄 α) (Subsingleton.elim _ _)).mp h⟩
  | succ r ih =>
    let σ : Fin (r + 1) → Option V ⊕ Fin r := Fin.cons (.inl none) .inr
    have cons {X : Type} (α : Option V ⊕ Fin r → X) :
        (fun i => α (σ i)) = Fin.cons (α (.inl none)) fun i => α (.inr i) := by
      funext i; cases i using Fin.cases <;> rfl
    have rest := ih (V := Option V) (φ := fun 𝔄 α x => φ 𝔄 (fun v => α (some v)) (Fin.cons (α none) x))
      (Expressible.rename hs some) <|
      (Expressible.rename hφ (Sum.elim (fun v => .inl (some v)) σ)).congr fun 𝔄 α => by
        simp only [Sum.elim_inl, Sum.elim_inr, cons]
    refine (exists_mem (φ := fun 𝔄 α y => ∃ x, (∀ i, x i ∈ s 𝔄 α) ∧ φ 𝔄 α (Fin.cons y x)) hs rest).congr fun 𝔄 α => ?_
    simp [Fin.exists_fin_succ_pi, Fin.forall_fin_succ, and_assoc]

end ExpressibleProp

theorem Expressible.ite {_ : ∀ 𝔄 α, Decidable (P 𝔄 α)} (hP : ExpressibleProp P) (hf : Expressible f)
    (hg : Expressible g) : Expressible fun 𝔄 α => if P 𝔄 α then f 𝔄 α else g 𝔄 α := by
  have hP' : ExpressibleProp fun 𝔄 α => P 𝔄 fun v => α (some v) := Expressible.rename hP some
  have chosen : ExpressibleSet fun 𝔄 α =>
      ({f 𝔄 α, g 𝔄 α} : Finset _).filter fun x => P 𝔄 α ∧ x = f 𝔄 α ∨ ¬P 𝔄 α ∧ x = g 𝔄 α :=
    .filter (.pair hf hg) ((hP'.and (.eq (.var none) (hf.rename some))).or
      (hP'.not.and (.eq (.var none) (hg.rename some))))
  have singleton : ExpressibleSet fun 𝔄 α => {if P 𝔄 α then f 𝔄 α else g 𝔄 α} :=
    chosen.congr fun 𝔄 α => by ext x; by_cases h : P 𝔄 α <;> simp +contextual [h]
  exact (Expressible.static .theUnique fun _ => singleton).congr fun 𝔄 α => by simp [Static.apply]

end
end Choiceless.Tests
