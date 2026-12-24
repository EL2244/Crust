import Choiceless.Runs.Used
/-! The number of objects used in a step is polynomial in the number of active objects. -/
namespace Choiceless
open HF Finset

variable {τ δ : Vocabulary} {A : Type} {N d e n : ℕ} {X Y : Set (HF A)} {x y : HF A}

/-- The transitive closure of `X` has at most `N ^ d` elements. -/
def SmallClosure (N d : ℕ) (X : Set (HF A)) : Prop :=
  ∃ Z : Finset (HF A), IsTransitive (Z : Set (HF A)) ∧ X ⊆ Z ∧ Z.card ≤ N ^ d

namespace SmallClosure

theorem subset (h : SmallClosure N d Y) (sub : X ⊆ Y) : SmallClosure N d X :=
  h.imp fun _ h => ⟨h.1, sub.trans h.2.1, h.2.2⟩

theorem single (h : SmallClosure N d X) (hx : x ∈ X) : SmallClosure N d {x} := h.subset (Set.singleton_subset_iff.2 hx)

theorem empty : SmallClosure N 0 (∅ : Set (HF A)) := ⟨∅, by simp [IsTransitive]⟩

theorem of_mem (h : SmallClosure N d {x}) (hy : y ∈ x.elems) : SmallClosure N d {y} :=
  h.imp fun _ h => ⟨h.1, Set.singleton_subset_iff.2 (h.1 x (h.2.1 rfl) y hy), h.2.2⟩

theorem card_elems (h : SmallClosure N d {x}) : x.elems.card ≤ N ^ d :=
  let ⟨_, transitive, sub, size⟩ := h
  (card_le_card (transitive x (sub rfl))).trans size

theorem of_finite (h : (tc X).Finite) : SmallClosure (tc X).ncard 1 X :=
  ⟨h.toFinset, by simpa using isTransitive_tc X, by simpa using subset_tc X, by simp [Set.ncard_eq_toFinset_card _ h]⟩

theorem tc_finite (h : SmallClosure N d X) : (tc X).Finite :=
  let ⟨Z, transitive, sub, _⟩ := h
  Z.finite_toSet.subset (tc_subset transitive sub)

theorem ncard_tc (h : SmallClosure N d X) : (tc X).ncard ≤ N ^ d :=
  let ⟨Z, transitive, sub, size⟩ := h
  (Set.ncard_le_ncard (tc_subset transitive sub) Z.finite_toSet).trans (by simpa using size)

theorem biUnion {ι : Type} {s : Finset ι} {f : ι → Set (HF A)} (hs : s.card ≤ N ^ e)
    (h : ∀ i ∈ s, SmallClosure N d (f i)) : SmallClosure N (e + d) (⋃ i ∈ s, f i) := by
  choose Z transitive sub size using fun i : s => h i i.2
  refine ⟨s.attach.biUnion Z, fun y hy x hx => ?_, fun x hx => ?_, ?_⟩
  · exact mem_biUnion.2 ((mem_biUnion.1 hy).imp fun i hi => ⟨hi.1, transitive i y hi.2 x hx⟩)
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    exact mem_biUnion.2 ⟨⟨i, hi⟩, mem_attach _ _, sub ⟨i, hi⟩ hx⟩
  · rw [pow_add]
    exact (card_biUnion_le_card_mul _ _ _ fun i _ => size i).trans (Nat.mul_le_mul_right _ (by simpa using hs))

variable [big : Fact (1 < N)]

theorem mono (h : SmallClosure N d X) (le : d ≤ e) : SmallClosure N e X :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans (Nat.pow_le_pow_right big.out.le le)⟩

theorem iUnion {d : Fin n → ℕ} {f : Fin n → Set (HF A)} (h : ∀ i, SmallClosure N (d i) (f i)) :
    SmallClosure N (n + ∑ i, d i) (⋃ i, f i) := by
  simpa using biUnion (s := univ) (e := n) (by simpa using (Nat.lt_pow_self big.out).le)
    fun i hi => (h i).mono (single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem union (hX : SmallClosure N d X) (hY : SmallClosure N e Y) : SmallClosure N (2 + (d + e)) (X ∪ Y) :=
  ((iUnion (d := ![d, e]) (f := ![X, Y]) (Fin.forall_fin_two.2 ⟨hX, hY⟩)).mono (by simp)).subset
    fun _ h => h.elim (fun h => Set.mem_iUnion.2 ⟨0, h⟩) fun h => Set.mem_iUnion.2 ⟨1, h⟩

/-- A set whose elements are already there adds only itself. -/
theorem insert_set (h : SmallClosure N d X) (elements : ∀ y ∈ x.elems, y ∈ tc X) :
    SmallClosure N (d + 1) (insert x X) := by
  obtain ⟨Z, transitive, sub, size⟩ := h
  refine ⟨insert x Z, fun y hy w hw => mem_insert_of_mem ?_, by simpa using Set.insert_subset_insert sub, ?_⟩
  · rcases mem_insert.1 hy with rfl | hy
    exacts [tc_subset transitive sub (elements w hw), transitive y hy w hw]
  · exact (card_insert_le _ _).trans (size.trans_lt (Nat.pow_lt_pow_succ big.out))

theorem num (h : n ≤ N ^ d) : SmallClosure N (d + 1) {(num n : HF A)} := by
  have elements : SmallClosure N d ((HF.num n : HF A).elems : Set (HF A)) := by
    refine ⟨_, fun y hy x hx => ?_, subset_rfl, by simpa using h⟩
    obtain ⟨i, hi, rfl⟩ := mem_num.1 hy
    exact mem_num.2 ((mem_num.1 hx).imp fun j hj => ⟨hj.1.trans hi, hj.2⟩)
  exact (elements.insert_set fun _ h => subset_tc _ h).single (.inl rfl)

/-- The value of a static function is a set of objects that are already there, or the number of elements of one. -/
theorem static {𝔄 : FinStructure τ} {S : State δ 𝔄.Elem} {X : Set (HF 𝔄.Elem)} (h : SmallClosure N d X)
    (hS : critical S ⊆ X) (F : Static τ n) {x : Fin n → HF 𝔄.Elem} (hx : ∀ i, x i ∈ X) :
    SmallClosure N (d + 1) {F.apply 𝔄 x} := by
  have old {y} (hy : y ∈ critical S) := (h.single (hS hy)).mono d.le_succ
  have new {s : Finset _} (hs : ∀ y ∈ s, y ∈ tc X) : SmallClosure N (d + 1) {HF.set s} :=
    (h.insert_set (by simpa using hs)).single (.inl rfl)
  cases F with rw [Static.apply]
  | zero => exact old zero_mem_critical
  | one => exact old one_mem_critical
  | atoms => exact new (by simpa using fun a => subset_tc _ (hS (atom_mem_critical a)))
  | pair => exact new (by simpa using ⟨subset_tc _ (hx 0), subset_tc _ (hx 1)⟩)
  | union =>
    refine new fun w hw => ?_
    obtain ⟨y, hy, hw⟩ := mem_biUnion.1 hw
    exact isTransitive_tc _ y (isTransitive_tc _ _ (subset_tc _ (hx 0)) y hy) w hw
  | theUnique =>
    split
    · next e => exact ((h.single (hx 0)).of_mem (e.choose_spec.ge (mem_singleton_self _))).mono d.le_succ
    · exact old zero_mem_critical
  | card => exact num (h.single (hx 0)).card_elems
  | _ => exact old (truth_mem_critical _)

end SmallClosure

/-- The set `X` of objects, which depends on an input, a state and an assignment, has a transitive closure of polynomial
size whenever the critical objects and the values of the variables do. -/
def PolySize (X : (𝔄 : FinStructure τ) → State δ 𝔄.Elem → (Fin n → HF 𝔄.Elem) → Set (HF 𝔄.Elem)) : Prop :=
  ∀ e, ∃ d, ∀ N [Fact (1 < N)] 𝔄 S α,
    SmallClosure N e (critical S) → (∀ i, SmallClosure N e {α i}) → SmallClosure N d (X 𝔄 S α)

namespace PolySize

variable {X Y : (𝔄 : FinStructure τ) → State δ 𝔄.Elem → (Fin n → HF 𝔄.Elem) → Set (HF 𝔄.Elem)}

theorem critical : PolySize (τ := τ) (δ := δ) (n := n) fun _ S _ => critical S := fun e => ⟨e, fun _ _ _ _ _ hS _ => hS⟩

theorem union (hX : PolySize X) (hY : PolySize Y) : PolySize fun 𝔄 S α => X 𝔄 S α ∪ Y 𝔄 S α := fun e =>
  let ⟨_, hX⟩ := hX e
  let ⟨_, hY⟩ := hY e
  ⟨_, fun N _ 𝔄 S α hS hα => (hX N 𝔄 S α hS hα).union (hY N 𝔄 S α hS hα)⟩

theorem grow (hX : PolySize X)
    (h : ∀ {N d 𝔄 S α} [Fact (1 < N)], SmallClosure N d (X 𝔄 S α) → SmallClosure N (d + 1) (Y 𝔄 S α)) : PolySize Y :=
  fun e => let ⟨_, hX⟩ := hX e; ⟨_, fun N _ 𝔄 S α hS hα => h (hX N 𝔄 S α hS hα)⟩

theorem args {j : ℕ} {t : Fin j → Term τ δ n} (h : ∀ i, PolySize fun 𝔄 S => (t i).values 𝔄 S) :
    PolySize fun 𝔄 S α => ⋃ i, (t i).values 𝔄 S α := fun e => by
  choose d h using fun i => h i e
  exact ⟨_, fun N _ 𝔄 S α hS hα => .iUnion fun i => h i N 𝔄 S α hS hα⟩

/-- A bound variable takes polynomially many values, each with a small transitive closure. -/
theorem binder {range : Term τ δ n} (hr : PolySize fun 𝔄 S => range.values 𝔄 S)
    {X : (𝔄 : FinStructure τ) → State δ 𝔄.Elem → (Fin (n + 1) → HF 𝔄.Elem) → Set (HF 𝔄.Elem)} (hX : PolySize X) :
    PolySize fun 𝔄 S α => ⋃ x ∈ (range.value 𝔄 S α).elems, X 𝔄 S (Fin.cons x α) := fun e => by
  obtain ⟨d, hr⟩ := hr e
  obtain ⟨d', hX⟩ := hX (d + e)
  refine ⟨d + d', fun N _ 𝔄 S α hS hα => ?_⟩
  have small := (hr N 𝔄 S α hS hα).single range.value_mem_values
  exact .biUnion small.card_elems fun x hx => hX N 𝔄 S _ (hS.mono (by omega))
    (Fin.forall_fin_succ.2 ⟨(small.of_mem hx).mono (by omega), fun i => (hα i).mono (by omega)⟩)

end PolySize

theorem Term.polySize (t : Term τ δ n) : PolySize fun 𝔄 S => t.values 𝔄 S := by
  induction t with
  | var v => exact fun e => ⟨e, fun _ _ _ _ _ _ hα => hα v⟩
  | static F args ih =>
    have value : PolySize fun 𝔄 S α => {(static F args).value 𝔄 S α} :=
      (PolySize.critical.union (.args ih)).grow fun h =>
        h.static Set.subset_union_left F fun i => .inr (Set.mem_iUnion.2 ⟨i, (args i).value_mem_values⟩)
    exact value.union (.args ih)
  | dynamic F args ih =>
    have value : PolySize fun 𝔄 S α => {(dynamic F args).value 𝔄 S α} :=
      fun e => ⟨e, fun _ _ _ _ _ hS _ => hS.single (apply_mem_critical _)⟩
    exact value.union (.args ih)
  | comprehension body range guard ihb ihr ihg =>
    refine (ihr.union (ihr.binder (ihb.union ihg))).grow fun h => h.insert_set fun y hy => subset_tc _ (.inr ?_)
    rw [value, elems_set] at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact Set.mem_iUnion₂.2 ⟨x, (mem_filter.1 hx).1, .inl body.value_mem_values⟩

theorem Rule.polySize (R : Rule τ δ n) : PolySize fun 𝔄 S => R.values 𝔄 S := by
  induction R with
  | skip => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ => .empty⟩
  | assign F args t => exact (PolySize.args fun i => (args i).polySize).union t.polySize
  | ifThenElse guard yes no ihy ihn => exact guard.polySize.union (ihy.union ihn)
  | forAll range body ih => exact range.polySize.union (range.polySize.binder ih)

end Choiceless
