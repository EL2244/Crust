import FourSphere.Semilinear.Defs
import FourSphere.Semilinear.Attribute

/-!
# Whatever is defined from semilinear sets by a first-order formula is semilinear

All rules are stated for families with a discrete parameter `a`, from which the inequalities are computed, and a
tuple `x` of real variables. The tactic `semilinear` applies them.
-/
noncomputable section

namespace FourSphere

open Complexity RealTuple

variable {α β ι X Y Z : Type} [Coded α] [Coded β] [RealTuple X] [RealTuple Y] [RealTuple Z] {n : ℕ}

/-- An algorithm finds, from `a`, linear inequalities that describe the property `P a`. -/
def Definable (P : α → X → Prop) : Prop := ∃ φ : α → Formula, TuringComputable φ ∧ ∀ a x, P a x ↔ (φ a).Holds (values x)

/-- The same, for the graph of a map. -/
def DefinableMap (f : α → X → Y) : Prop := Definable fun a (p : X × Y) => f a p.1 = p.2

/-- Each entry of `ρ x` is a fixed entry of `x`. -/
def IsRewiring (ρ : X → Y) : Prop := ∀ i, ∃ j, ∀ x, entries (ρ x) i = entries x j

namespace IsRewiring

theorem id : IsRewiring fun x : X => x := fun i => ⟨i, fun _ => rfl⟩

theorem fst {ρ : X → Y × Z} (h : IsRewiring ρ) : IsRewiring fun x => (ρ x).1 := fun i =>
  (h (Fin.castAdd _ i)).imp fun _ e x => (Fin.append_left _ _ i).symm.trans (e x)

theorem snd {ρ : X → Y × Z} (h : IsRewiring ρ) : IsRewiring fun x => (ρ x).2 := fun i =>
  (h (Fin.natAdd _ i)).imp fun _ e x => (Fin.append_right _ _ i).symm.trans (e x)

theorem pair {ρ : X → Y} {τ : X → Z} (h : IsRewiring ρ) (h' : IsRewiring τ) : IsRewiring fun x => (ρ x, τ x) :=
  Fin.addCases (fun i => (h i).imp fun _ e x => (Fin.append_left _ _ i).trans (e x))
    fun i => (h' i).imp fun _ e x => (Fin.append_right _ _ i).trans (e x)

end IsRewiring

variable {P Q : α → X → Prop}

namespace Definable

theorem congr (h : Definable P) (iff : ∀ a x, Q a x ↔ P a x) : Definable Q :=
  h.imp fun _ h => ⟨h.1, fun a x => (iff a x).trans (h.2 a x)⟩

theorem reindex (h : Definable P) {π : β → α} (hπ : TuringComputable π) : Definable fun b => P (π b) :=
  let ⟨_, hφ, h⟩ := h
  ⟨_, hφ.comp hπ, fun _ => h _⟩

theorem rewire (h : Definable P) {ρ : Y → X} (hρ : IsRewiring ρ) : Definable fun a y => P a (ρ y) := by
  obtain ⟨φ, hφ, h⟩ := h
  choose σ hσ using hρ
  obtain ⟨table, eq⟩ : ∃ table : List ℕ, ∀ y, values (ρ y) = fun i => values y (table[i]?.getD (dim Y)) :=
    ⟨List.ofFn fun i => σ i, fun y => funext fun i => by by_cases hi : i < dim X <;> simp [values, hi, hσ]⟩
  exact ⟨fun a => (φ a).rename fun i => table[i]?.getD (dim Y), by unfold Formula.rename; computable,
    fun a y => by rw [Formula.holds_rename, ← eq, ← h]⟩

/-! ## Connectives -/

theorem of_decidable {q : α → Prop} (h : IsDecidable {a | q a}) : Definable fun a (_ : X) => q a := by
  classical
  exact ⟨fun a => if q a then [[]] else [], by computable, fun a x => by by_cases h : q a <;> simp [h, Formula.Holds]⟩

theorem const (q : Prop) : Definable fun (_ : α) (_ : X) => q := of_decidable (by computable)

@[semilinear] theorem and (hP : Definable P) (hQ : Definable Q) : Definable fun a x => P a x ∧ Q a x := by
  obtain ⟨φ, hφ, h⟩ := hP
  obtain ⟨ψ, hψ, h'⟩ := hQ
  exact ⟨fun a => (φ a).and (ψ a), Formula.computable_and.comp (g := fun a => (φ a, ψ a)) (by computable),
    fun a x => by rw [Formula.holds_and, ← h, ← h']⟩

@[semilinear] theorem not (hP : Definable P) : Definable fun a x => ¬P a x :=
  let ⟨_, hφ, h⟩ := hP
  ⟨_, Formula.computable_not.comp hφ, fun a x => by rw [Formula.holds_not, ← h]⟩

@[semilinear] theorem or (hP : Definable P) (hQ : Definable Q) : Definable fun a x => P a x ∨ Q a x :=
  (hP.not.and hQ.not).not.congr (by tauto)

@[semilinear] theorem imp (hP : Definable P) (hQ : Definable Q) : Definable fun a x => P a x → Q a x :=
  (hP.not.or hQ).congr (by tauto)

@[semilinear] theorem iff (hP : Definable P) (hQ : Definable Q) : Definable fun a x => P a x ↔ Q a x :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ => iff_iff_implies_and_implies

/-! ## Quantifiers -/

theorem exists_real {P : α → X → ℝ → Prop} (h : Definable fun a (p : X × ℝ) => P a p.1 p.2) :
    Definable fun a x => ∃ y, P a x y := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨_, (Formula.computable_eliminate (dim X)).comp hφ, fun a x => ?_⟩
  have last (y : ℝ) : values (x, y) = values x + Pi.single (dim X) y := funext fun i => by
    rcases lt_trichotomy i (dim X) with hi | rfl | hi
    · exact (dite_eq_left (Nat.lt_succ_of_lt hi)).trans ((Fin.append_left _ _ ⟨i, hi⟩).trans (by simp [values, hi, hi.ne]))
    · exact (dite_eq_left (Nat.lt_succ_self _)).trans
        ((Fin.append_right (entries x) (fun _ : Fin 1 => y) 0).trans (by simp [values]))
    · exact (dite_eq_right (Nat.not_lt.2 hi)).trans (by simp [values, hi.ne', Nat.lt_asymm hi])
  rw [Formula.holds_eliminate]
  exact exists_congr fun y => last y ▸ h a (x, y)

theorem exists_vector {P : α → X → R n → Prop} (h : Definable fun a (p : X × R n) => P a p.1 p.2) :
    Definable fun a x => ∃ y, P a x y := by
  induction n with
  | zero =>
    exact (h.rewire (IsRewiring.id.pair (τ := fun _ => (0 : R 0)) fun i => Fin.elim0 i)).congr fun a x =>
      ⟨fun ⟨y, h⟩ => Subsingleton.elim y 0 ▸ h, fun h => ⟨0, h⟩⟩
  | succ n ih =>
    have cons : IsRewiring fun p : (X × R n) × ℝ => (Fin.cons p.2 p.1.2 : R (n + 1)) :=
      Fin.cases ((IsRewiring.id (X := (X × R n) × ℝ)).snd (0 : Fin 1)) (IsRewiring.id (X := (X × R n) × ℝ)).fst.snd
    refine (ih (P := fun a x y => ∃ t, P a x (Fin.cons t y))
      (exists_real (h.rewire (IsRewiring.id.fst.fst.pair cons)))).congr fun a x => ?_
    exact ⟨fun ⟨y, h⟩ => ⟨Fin.tail y, y 0, by rwa [Fin.cons_self_tail]⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

@[semilinear] theorem ex {P : α → X → Y → Prop} (h : Definable fun a (p : X × Y) => P a p.1 p.2) :
    Definable fun a x => ∃ y, P a x y := by
  have read : IsRewiring fun p : X × R (dim Y) => (entries.symm p.2 : Y) := fun i =>
    ((IsRewiring.id (X := X × R (dim Y))).snd i).imp fun _ e p => (congrFun (entries.apply_symm_apply _) i).trans (e p)
  exact (exists_vector (P := fun a x y => P a x (entries.symm y)) (h.rewire (IsRewiring.id.fst.pair read))).congr
    fun _ _ => entries.symm.surjective.exists

@[semilinear] theorem all {P : α → X → Y → Prop} (h : Definable fun a (p : X × Y) => P a p.1 p.2) :
    Definable fun a x => ∀ y, P a x y := (ex (P := fun a x y => ¬P a x y) h.not).not.congr (by simp)

@[semilinear] theorem all_finite [Finite ι] {P : α → X → ι → Prop} (h : ∀ i, Definable fun a x => P a x i) :
    Definable fun a x => ∀ i, P a x i := by
  have list (l : List ι) : Definable fun a x => ∀ i ∈ l, P a x i := by
    induction l with
    | nil => exact (const True).congr (by simp)
    | cons i l ih => exact ((h i).and ih).congr fun _ _ => List.forall_mem_cons
  have := Fintype.ofFinite ι
  exact (list Finset.univ.toList).congr (by simp)

@[semilinear] theorem ex_finite [Finite ι] {P : α → X → ι → Prop} (h : ∀ i, Definable fun a x => P a x i) :
    Definable fun a x => ∃ i, P a x i := (all_finite fun i => (h i).not).not.congr (by simp)

@[semilinear] theorem ex_list {l : α → List β} {P : α → X → β → Prop} (hl : TuringComputable l)
    (h : Definable fun (p : α × β) x => P p.1 x p.2) : Definable fun a x => ∃ b ∈ l a, P a x b := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).flatMap fun b => φ (a, b), by computable, fun a x => ?_⟩
  simp only [show ∀ b, P a x b ↔ _ from fun b => h (a, b) x, Formula.Holds, List.mem_flatMap]
  exact ⟨fun ⟨b, hb, c, hc, h⟩ => ⟨c, ⟨b, hb, hc⟩, h⟩, fun ⟨c, ⟨b, hb, hc⟩, h⟩ => ⟨b, hb, c, hc, h⟩⟩

@[semilinear] theorem all_list {l : α → List β} {P : α → X → β → Prop} (hl : TuringComputable l)
    (h : Definable fun (p : α × β) x => P p.1 x p.2) : Definable fun a x => ∀ b ∈ l a, P a x b :=
  (ex_list (P := fun a x b => ¬P a x b) hl h.not).not.congr (by simp)

/-- A sentence, which has no free real variables, can be decided. -/
theorem isDecidable {A : Set α} (h : Definable fun a (_ : ℝ) => a ∈ A) : IsDecidable A := by
  obtain ⟨φ, hφ, h⟩ := h
  have : values (0 : ℝ) = 0 := funext fun i => dite_eq_right_iff.2 fun _ => rfl
  exact Formula.isDecidable_holds.of_reduces ⟨φ, hφ, fun a => this ▸ h a 0⟩

/-! ## Equations and substitution -/

/-- Two fixed entries are equal. -/
theorem entry_eq (i j : Fin (dim X)) : Definable fun (_ : α) (x : X) => entries x i = entries x j :=
  ⟨fun _ => [[([(i, 1), (j, -1)], 0, false), ([(j, 1), (i, -1)], 0, false)]], by computable, fun _ x => by
    refine le_antisymm_iff.trans ?_
    simp only [Formula.Holds, List.mem_singleton, exists_eq_left, List.forall_mem_cons]
    simp [Inequality.Holds, Inequality.value, values, and_comm]⟩

theorem _root_.FourSphere.IsRewiring.definableMap {ρ : X → Y} (h : IsRewiring ρ) : DefinableMap fun _ : α => ρ := by
  refine (all_finite (P := fun _ (p : X × Y) i => entries (ρ p.1) i = entries p.2 i) fun i => ?_).congr
    fun _ _ => entries.injective.eq_iff.symm.trans funext_iff
  obtain ⟨j, hj⟩ := h i
  obtain ⟨k, hk⟩ := (IsRewiring.id (X := X × Y)).fst j
  obtain ⟨l, hl⟩ := (IsRewiring.id (X := X × Y)).snd i
  exact (entry_eq k l).congr fun _ p => by rw [hj, hk, hl]

theorem comp {P : α → Y → Prop} {f : α → X → Y} (hP : Definable P) (hf : DefinableMap f) :
    Definable fun a x => P a (f a x) :=
  (ex (P := fun a x y => f a x = y ∧ P a y) (and hf (hP.rewire IsRewiring.id.snd))).congr (by simp)

end Definable

namespace DefinableMap

variable {f f' : α → X → Y} {g : α → X → Z}

theorem congr (h : DefinableMap f) (eq : ∀ a x, f' a x = f a x) : DefinableMap f' := (funext₂ eq : f' = f) ▸ h

/-- A map may be given by a definable property of its value. -/
theorem of_graph {P : α → X → Y → Prop} (iff : ∀ a x y, f a x = y ↔ P a x y)
    (h : Definable fun a (p : X × Y) => P a p.1 p.2) : DefinableMap f := h.congr fun a p => iff a p.1 p.2

theorem comp {k : α → Y → Z} (hk : DefinableMap k) (hf : DefinableMap f) : DefinableMap fun a x => k a (f a x) :=
  (Definable.ex (P := fun a (p : X × Z) y => f a p.1 = y ∧ k a y = p.2)
    ((Definable.rewire hf (IsRewiring.id.fst.fst.pair IsRewiring.id.snd)).and
      (Definable.rewire hk (IsRewiring.id.snd.pair IsRewiring.id.fst.snd)))).congr (by simp)

theorem id : DefinableMap fun (_ : α) (x : X) => x := IsRewiring.id.definableMap

@[semilinear] theorem fst {f : α → X → Y × Z} (h : DefinableMap f) : DefinableMap fun a x => (f a x).1 :=
  IsRewiring.id.fst.definableMap.comp h

@[semilinear] theorem snd {f : α → X → Y × Z} (h : DefinableMap f) : DefinableMap fun a x => (f a x).2 :=
  IsRewiring.id.snd.definableMap.comp h

@[semilinear] theorem eq (hf : DefinableMap f) (hf' : DefinableMap f') : Definable fun a x => f a x = f' a x :=
  (Definable.ex (P := fun a x y => f' a x = y ∧ f a x = y) (Definable.and hf' hf)).congr (by simp)

/-- A further variable, on which the map does not depend. -/
theorem weaken (hf : DefinableMap f) : DefinableMap fun a (p : X × Z) => f a p.1 := hf.comp id.fst

@[semilinear] theorem pair (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => (f a x, g a x) :=
  ((hf.weaken.eq id.snd.fst).and (hg.weaken.eq id.snd.snd)).congr fun _ _ => Prod.ext_iff

theorem entry (hf : DefinableMap f) (i : Fin (dim Y)) : DefinableMap fun a x => entries (f a x) i :=
  (IsRewiring.definableMap (ρ := fun y : Y => entries y i) fun _ => ⟨i, fun _ => rfl⟩).comp hf

theorem of_entries (h : ∀ i, DefinableMap fun a x => entries (f a x) i) : DefinableMap f :=
  (Definable.all_finite fun i => (h i).weaken.eq (id.snd.entry i)).congr
    fun _ _ => entries.injective.eq_iff.symm.trans funext_iff

theorem apply {f : α → X → R n} (i : Fin n) (hf : DefinableMap f) : DefinableMap fun a x => f a x i := hf.entry i

theorem pi {f : α → X → R n} (h : ∀ i, DefinableMap fun a x => f a x i) : DefinableMap f := of_entries h

@[semilinear] theorem ite {_ : ∀ a x, Decidable (P a x)} (hP : Definable P) (hf : DefinableMap f)
    (hf' : DefinableMap f') : DefinableMap fun a x => if P a x then f a x else f' a x :=
  (((hP.comp id.fst).and hf).or ((hP.comp id.fst).not.and hf')).congr fun a p => by
    by_cases h : P a p.1 <;> simp [h]

end DefinableMap

/-! ## Passing to and from the public notions -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]

theorem IsSemilinear.effective {S : Set E} (h : IsSemilinear S) : Effective fun _ : α => S :=
  let ⟨φ, h⟩ := h
  ⟨fun _ => φ, by computable, fun _ => h⟩

theorem Effective.isSemilinear {S : α → Set E} (h : Effective S) (a : α) : IsSemilinear (S a) :=
  let ⟨φ, _, h⟩ := h
  ⟨φ a, h a⟩

theorem IsSemilinearMap.effective {f : E → F} (h : IsSemilinearMap f) : EffectiveMap fun _ : α => f :=
  IsSemilinear.effective h

theorem EffectiveMap.isSemilinear {f : α → E → F} (h : EffectiveMap f) (a : α) : IsSemilinearMap (f a) :=
  Effective.isSemilinear h a

theorem EffectivePoint.isRational {c : α → E} (h : EffectivePoint c) (a : α) : IsRational (c a) :=
  Effective.isSemilinear h a

theorem Effective.of_definable {S : α → Set E} (h : Definable fun a x => x ∈ S a) : Effective S := h

theorem EffectiveMap.of_definable {f : α → E → F} (h : DefinableMap fun a x => f a x) : EffectiveMap f := h

theorem EffectivePoint.of_definable {c : α → E} (h : DefinableMap fun a (_ : E) => c a) : EffectivePoint c := h.eq .id

theorem IsSemilinear.of_definable {S : Set E} (h : Definable fun (_ : Unit) x => x ∈ S) : IsSemilinear S :=
  Effective.isSemilinear (S := fun _ : Unit => S) h ()

theorem IsSemilinearMap.of_definable {f : E → F} (h : DefinableMap fun (_ : Unit) x => f x) : IsSemilinearMap f :=
  IsSemilinear.of_definable h

theorem IsRational.of_definable {c : E} (h : DefinableMap fun (_ : Unit) (_ : E) => c) : IsRational c :=
  IsSemilinear.of_definable (h.eq .id)

theorem Effective.use {S : β → Set E} (h : Effective S) (π : α → β) (u : α → X → E) (hπ : TuringComputable π)
    (hu : DefinableMap u) : Definable fun a x => u a x ∈ S (π a) :=
  (Definable.reindex (P := fun b y => y ∈ S b) h hπ).comp hu

theorem EffectiveMap.use {f : β → E → F} (h : EffectiveMap f) (π : α → β) (u : α → X → E) (hπ : TuringComputable π)
    (hu : DefinableMap u) : DefinableMap fun a x => f (π a) (u a x) :=
  DefinableMap.comp (k := fun a => f (π a)) (Definable.reindex (P := fun b (p : E × F) => f b p.1 = p.2) h hπ) hu

theorem EffectivePoint.use {c : β → E} (h : EffectivePoint c) (π : α → β) (hπ : TuringComputable π) :
    DefinableMap fun a (_ : X) => c (π a) :=
  Effective.use h π (fun _ (p : X × E) => p.2) hπ DefinableMap.id.snd

theorem IsSemilinear.use {S : Set E} (h : IsSemilinear S) (u : α → X → E) (hu : DefinableMap u) :
    Definable fun a x => u a x ∈ S := Definable.comp (P := fun _ y => y ∈ S) h.effective hu

theorem IsSemilinearMap.use {f : E → F} (h : IsSemilinearMap f) (u : α → X → E) (hu : DefinableMap u) :
    DefinableMap fun a x => f (u a x) := DefinableMap.comp (k := fun _ => f) h.effective hu

theorem IsRational.use {c : E} (h : IsRational c) : DefinableMap fun (_ : α) (_ : X) => c :=
  IsSemilinear.use h (fun _ (p : X × E) => p.2) DefinableMap.id.snd

end

end FourSphere
